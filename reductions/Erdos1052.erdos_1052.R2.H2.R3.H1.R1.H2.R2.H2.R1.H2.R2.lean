import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# Resource-bearing side arms in nested fork chains

At every mark the chain continues down its smaller child. A larger sibling
belongs to a disjoint side cone, even for different levels of the same chain.
A path escaping the simple support must first spend an odd core factor.
Low vertices and large prime factors of both signed layers at every eligible divisor of the odd part of a supply
further bounded labels. Disjointness bounds the entire subchain with any
such larger arm. On the remaining levels every larger arm is fully supported,
high, and avoids those large factors. H1 asks about levels admitting a unary
larger arm; H2 asks about levels all of whose larger arms branch. Filtering
to either type retains the original nesting and square drop. Both hypotheses
follow from the original statement.

The merged depth protocol is from PR 67241. A precision h covers all divisors of the odd part when their count is at most h, and always covers the odd part itself. Arbitrary positive and negative layers cost at most 2h per divisor. The source valuations and clean
child lemma follow the merged OMA.E1052.SeedTree development in R2.H2.R3.H1.R3.H1.R1.
The layer bound uses the product of distinct prime divisors.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R2
open Finset Relation
open scoped Classical

/-- All nested levels having a larger arm which leaves the support, meets a
small prime, or meets a sufficiently large prime factor at a signed odd divisor layer
are paid for by a quantity depending only on c. -/
theorem paid_side_levels {a c K h : ℕ} {S : Finset ℕ} {l : List (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hK : K≠0) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) :
    let edge := fun x y : ℕ => x∈S ∧ y∈S ∧ y∣1+x
    let walk := ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y∣1+x)
    let m := ordCompl[2] a
    let layer := fun (z : ℕ) => 0<z ∧ ∃ i∈m.divisors, (i=m ∨ m.divisors.card≤h) ∧ ((z∣mersenne i ∧ mersenne i≤z^h) ∨ (z∣2^i+1 ∧ 2^i+1≤z^h))
    let spent := fun (e : ℕ×ℕ) => ∃ s x, edge e.1 s ∧ e.2<s ∧ walk s x ∧ (x∉S ∨ x ≤ max c 3 ∨ layer x)
    (∀ e∈l, edge e.1 e.2) →
    l.IsChain (fun e f => ReflTransGen edge e.2 f.1 ∧ f.2^2≤e.2) →
    (∀ e∈l, spent e) →
    l.length ≤ (max c 3+1)+(h+1)*(2*h)+∑ q∈c.primeFactors,
      (c.factorization q-K.factorization q-(2^a+1).factorization q) := by
  classical
  intro edge walk m layer spent marks chain pay
  let Edge (S : Finset ℕ) (x y : ℕ) := x∈S ∧ y∈S ∧ y∣1+x
  let CoreHit (c x : ℕ) := ∃ q ∈ c.primeFactors, q ∣ 1+x
  let Descent (r s : ℕ) := ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y∣1+x) r s
  have source_budget {a c s K : ℕ} {S : Finset ℕ}
      (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
      (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
      (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
      (2^a+1).factorization s + K.factorization s + (∑ p ∈ S,(1+p).factorization s) = 1 := by
    have h2 : ¬ s ∣ 2 := fun h => (hpr s hs).2
      (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
    have hbase : ¬ s ∣ 2*(2^a*c) := fun h => ((hpr s hs).1.dvd_mul.mp h).elim h2 (hpr s hs).2
    have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
    have hsucc : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
    have one : (∏ p ∈ S,p).factorization s = 1 := by
      rw [Nat.factorization_prod (fun p hp => (hpr p hp).1.ne_zero), Finsupp.finsetSum_apply]
      rw [sum_congr rfl (fun p hp => by rw [(hpr p hp).1.factorization, Finsupp.single_apply])]
      simp [hs]
    have v := congrArg (fun n : ℕ => n.factorization s) bal
    change ((2^a+1)*K*(∏ p ∈ S, (1+p))).factorization s =
      (2*(2^a*c)*(∏ p ∈ S,p)).factorization s at v
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) hK) hsucc,
      Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
      Nat.factorization_mul (by positivity : (2^a+1:ℕ)≠0) hK] at v
    simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hbase, one, zero_add,
      Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] using v
  have clean_child {a c K p q : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : c≠0) (hK : K≠0)
      (hpr : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
      (bal : (2^a+1)*K*(∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t))
      (hp : p ∈ S) (hq : q.Prime) (h2 : q≠2) (hd : q ∣ 1+p) (hqc : ¬ q ∣ c) :
      q ∈ S ∧ q < p ∧ (1+p).factorization q = 1 := by
    have q2 : ¬ q ∣ 2 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e)
    have qbase : ¬ q ∣ 2*(2^a*c) := by
      simp only [hq.dvd_mul, not_or]
      exact ⟨q2,fun e => q2 (hq.dvd_of_dvd_pow e),hqc⟩
    have rhs : q ∣ 2*(2^a*c)*(∏ t ∈ S,t) := by
      rw [← bal]
      exact dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun t : ℕ => 1+t) hp)) _
    obtain ⟨t,ht,hqt⟩ := (hq.prime.dvd_finsetProd_iff _).mp ((hq.dvd_mul.mp rhs).resolve_left qbase)
    have hqS : q ∈ S := (Nat.prime_dvd_prime_iff_eq hq (hpr t ht).1).mp hqt ▸ ht
    have hval := source_budget ha hc hK hqS hpr bal
    have upper := single_le_sum (f:=fun t : ℕ => (1+t).factorization q) (fun _ _ => Nat.zero_le _) hp
    have lower := hq.factorization_pos_of_dvd (by omega : 1+p ≠ 0) hd
    refine ⟨hqS,?_,by omega⟩
    have hodd := (hpr p hp).1.odd_of_ne_two (fun e => (hpr p hp).2
      (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c))
    have qodd := hq.odd_of_ne_two h2
    have hle := Nat.le_of_dvd (by omega : 0<1+p) hd
    have ne : p ≠ q := fun e => hq.not_dvd_one (by
      subst p
      exact (Nat.dvd_add_left (dvd_refl q)).mp hd)
    obtain ⟨u,hu⟩ := hodd
    obtain ⟨v,hv⟩ := qodd
    omega
  have edge_unique {S : Finset ℕ} {a c K : ℕ} (ha : 0<a) (hc : Odd c)
      (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
      (bal : (2^a+1)*K*(∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p)) :
      ∀ {x y z}, Edge S x z → Edge S y z → x=y := by
    intro x y z aEdge bEdge
    apply OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.unique_parent
      (mul_ne_zero (by positivity : 2^a ≠ 0) hc.pos.ne') _ pr bal aEdge.2.1 aEdge.1 bEdge.1 aEdge.2.2 bEdge.2.2
    intro t ht
    have n2 : t ≠ 2 := fun h => (pr t ht).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
    exact lt_of_le_of_ne (pr t ht).1.two_le n2.symm
  have edge_decreases {a c K : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c) (hK : K≠0)
      (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
      (bal : (2^a+1)*K*(∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p))
      {x y : ℕ} (link : Edge S x y) : y<x := by
    have n2 : y ≠ 2 := fun h => (pr y link.2.1).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
    exact (clean_child ha hc.pos.ne' hK pr bal link.1 (pr y link.2.1).1 n2 link.2.2
      (fun d => (pr y link.2.1).2 (dvd_mul_of_dvd_right d _))).2.1
  have residual_core_valuation {a c K q : ℕ} {S : Finset ℕ} (hc : Odd c) (hK : K≠0)
      (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
      (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) (hq : q∈c.primeFactors) :
      (∑ p∈S,(1+p).factorization q) + (2^a+1).factorization q + K.factorization q =
        c.factorization q := by
    obtain ⟨prime,dv,nc⟩ := Nat.mem_primeFactors.mp hq
    have noTwo : ¬q∣2 := by
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d
      exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (eq ▸ dv))
    have hprod : (∏ p∈S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).1.ne_zero
    have hshift : (∏ p∈S,(1+p))≠0 := prod_ne_zero_iff.mpr fun p _ => by omega
    have simple : (∏ p∈S,p).factorization q=0 := by
      rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p) (fun p hp => (pr p hp).1.ne_zero)]
      apply sum_eq_zero
      intro p hp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro d
      obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (pr p hp).1).mp d
      exact (pr q hp).2 (dvd_mul_of_dvd_right dv _)
    have eq := congrArg (fun n : ℕ => n.factorization q) bal
    rw [Nat.factorization_mul (mul_ne_zero (Nat.succ_ne_zero _) hK) hshift,
      Nat.factorization_mul (Nat.succ_ne_zero _) hK,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega),
      Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
      Nat.factorization_mul (by decide : (2:ℕ)≠0) (by positivity : 2^a*c≠0),
      Nat.factorization_mul (by positivity : 2^a≠0) nc] at eq
    simp only [Finsupp.add_apply,simple,Nat.factorization_eq_zero_of_not_dvd noTwo,
      Nat.factorization_eq_zero_of_not_dvd (fun h => noTwo (prime.dvd_of_dvd_pow h)),zero_add,add_zero] at eq
    change (2^a+1).factorization q + K.factorization q + (∑ p∈S,(1+p).factorization q) = c.factorization q at eq
    omega
  have residual_hit_count {a c K : ℕ} {S : Finset ℕ} (hc : Odd c) (hK : K≠0)
      (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
      (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) :
      (S.filter (CoreHit c)).card ≤ ∑ q∈c.primeFactors,
        (c.factorization q - K.factorization q - (2^a+1).factorization q) := by
    let H := S.filter (CoreHit c)
    calc
      H.card = ∑ _∈H,1 := by simp
      _ ≤ ∑ p∈H,∑ q∈c.primeFactors,(1+p).factorization q := by
        apply sum_le_sum
        intro p hp
        obtain ⟨q,hq,dv⟩ := (Finset.mem_filter.mp hp).2
        exact ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (by omega) dv).trans_le
          (single_le_sum (f:=fun q => (1+p).factorization q) (fun _ _ => Nat.zero_le _) hq)
      _ ≤ ∑ p∈S, ∑ q∈c.primeFactors,(1+p).factorization q :=
        sum_le_sum_of_subset (Finset.filter_subset ..)
      _ = ∑ q∈c.primeFactors,∑ p∈S,(1+p).factorization q := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro q hq
        have h := residual_core_valuation hc hK pr bal hq
        omega
  have comparable {R : ℕ → ℕ → Prop}
      (unique : ∀ {x y z}, R x z → R y z → x=y)
      {x y z : ℕ} (px : ReflTransGen R x z) (py : ReflTransGen R y z) :
      ReflTransGen R x y ∨ ReflTransGen R y x := by
    induction px generalizing y with
    | refl => exact Or.inr py
    | @tail p q trail last ih =>
      cases py with
      | refl => exact Or.inl (trail.tail last)
      | @tail t _ other endEdge =>
        cases unique last endEdge
        exact ih other
  have monotone_path {S : Finset ℕ}
      (down : ∀ {p q}, Edge S p q → q<p) {p q : ℕ} (w : ReflTransGen (Edge S) p q) : q≤p := by
    induction w with
    | refl => rfl
    | tail _ last ih => exact (down last).le.trans ih
  have siblings_apart {S : Finset ℕ} (unique : ∀ {p q t}, Edge S p t → Edge S q t → p=q)
      (down : ∀ {p q}, Edge S p q → q<p) {p x y z : ℕ}
      (left : Edge S p x) (right : Edge S p y) (ne : x≠y)
      (u : ReflTransGen (Edge S) x z) (v : ReflTransGen (Edge S) y z) : False := by
    have no {t b : ℕ} (pt : Edge S p t) (pb : Edge S p b) (diff : t≠b)
        (reaches : ReflTransGen (Edge S) t b) : False := by
      rcases reaches.cases_tail with eq|⟨k,trail,link⟩
      · exact diff eq.symm
      · obtain rfl := unique link pb
        exact (down pt).not_ge (monotone_path down trail)
    exact (comparable (R:=Edge S) (fun l r => unique l r) u v).elim (no left right ne) (no right left ne.symm)
  have spine_pairwise {S : Finset ℕ} {l : List (ℕ×ℕ)}
      (marks : ∀ e∈l, Edge S e.1 e.2)
      (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2 ≤ e.2)) :
      l.Pairwise (fun e f => ReflTransGen (Edge S) e.2 f.1) := by
    induction l with
    | nil => exact .nil
    | cons e v ih =>
      cases v with
      | nil => simp
      | cons f t =>
        obtain ⟨ef,ft⟩ := List.isChain_cons_cons.mp chain
        have pm := ih (fun g hg => marks g (List.mem_cons_of_mem _ hg)) ft
        apply List.pairwise_cons.mpr ⟨?_,pm⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl|ht
        · exact ef.1
        · exact (ef.1.tail (marks f (by simp))).trans ((List.pairwise_cons.mp pm).1 g ht)
  have resource_card {R : (ℕ×ℕ) → (ℕ×ℕ) → Prop} {l : List (ℕ×ℕ)}
      (spine : l.Pairwise R) {F : Finset ℕ} {P : (ℕ×ℕ) → ℕ → Prop}
      (hits : ∀ e∈l, ∃ z∈F, P e z)
      (apart : ∀ e∈l, ∀ f∈l, R e f → ∀ z, P e z → P f z → False) : l.length ≤ F.card := by
    induction l generalizing F with
    | nil => simp
    | cons e t ih =>
      obtain ⟨sz,rest⟩ := List.pairwise_cons.mp spine
      obtain ⟨x,xF,ex⟩ := hits e (by simp)
      have short := ih rest (F:=F.erase x) (fun f hf => by
        have fl := List.mem_cons_of_mem e hf
        obtain ⟨z,zF,fz⟩ := hits f fl
        refine ⟨z,Finset.mem_erase.mpr ⟨?_,zF⟩,fz⟩
        rintro rfl
        exact apart e (by simp) f fl (sz f hf) z ex fz)
        (fun f hf g hg => apart f (List.mem_cons_of_mem _ hf) g (List.mem_cons_of_mem _ hg))
      rw [Finset.card_erase_of_mem xF] at short
      have pos := Finset.card_pos.mpr ⟨x,xF⟩
      simp only [List.length_cons]
      omega
  have nested_side_hits {a c K : ℕ} {S F : Finset ℕ} {l : List (ℕ×ℕ)}
      (ha : 0<a) (hc : Odd c) (hK : K≠0) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
      (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
      (marks : ∀ e∈l, Edge S e.1 e.2)
      (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2≤e.2))
      (hits : ∀ e∈l, ∃ s, Edge S e.1 s ∧ e.2<s ∧ ∃ z∈F, ReflTransGen (Edge S) s z) :
      l.length ≤ F.card := by
    let P := fun (e : ℕ×ℕ) (z : ℕ) => ∃ s, Edge S e.1 s ∧ e.2<s ∧ ReflTransGen (Edge S) s z
    apply resource_card (P:=P) (spine_pairwise marks chain)
    · intro e he
      obtain ⟨s,es,gt,z,zF,w⟩ := hits e he
      exact ⟨z,zF,s,es,gt,w⟩
    · intro e he f _ pf z ez fz
      obtain ⟨u,eu,lt,uz⟩ := ez
      obtain ⟨v,fv,_,vz⟩ := fz
      exact siblings_apart (edge_unique ha hc pr bal) (edge_decreases ha hc hK pr bal)
        (marks e he) eu lt.ne ((pf.tail fv).trans vz) uz
  have supported_or_exit {a c K : ℕ} {S : Finset ℕ}
      (ha : 0<a) (hc : Odd c) (hK : K≠0) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
      (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
      {s y : ℕ} (hs : s∈S) (w : Descent s y) :
      (y∈S ∧ ReflTransGen (Edge S) s y) ∨ ∃ h∈S.filter (CoreHit c), ReflTransGen (Edge S) s h := by
    induction w with
    | refl => exact Or.inl ⟨hs,.refl⟩
    | @tail u v _ step ih =>
      rcases ih with ⟨us,path⟩|hit
      · by_cases d : v∣c
        · exact Or.inr ⟨u,Finset.mem_filter.mpr ⟨us,v,Nat.mem_primeFactors.mpr ⟨step.1,d,hc.pos.ne'⟩,step.2.2⟩,path⟩
        · have first := clean_child ha hc.pos.ne' hK pr bal us step.1 step.2.1.ne' step.2.2 d
          exact Or.inl ⟨first.1,path.tail ⟨us,first.1,step.2.2⟩⟩
      · exact Or.inr hit
  have large_factors {F k : ℕ} (hF : 0<F) (T : Finset ℕ)
      (props : ∀ q∈T, q.Prime ∧ q∣F ∧ F≤q^k) : T.card≤k := by
    by_cases little : F=1
    · have empty : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h =>
        (props q h).1.not_dvd_one (little ▸ (props q h).2.1))
      simp [empty]
    have div : (∏ q∈T,q)∣F := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp q hq ne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (props p hp).1 (props q hq).1).mpr ne)
      · exact fun q h => (props q h).2.1
    have mass : F^T.card ≤ F^k := calc
      F^T.card = ∏ _∈T,F := by simp
      _ ≤ ∏ q∈T,q^k := Finset.prod_le_prod' (fun q h => (props q h).2.2)
      _ = (∏ q∈T,q)^k := Finset.prod_pow ..
      _ ≤ F^k := Nat.pow_le_pow_left (Nat.le_of_dvd hF div) _
    exact (Nat.pow_le_pow_iff_right (by omega : 1<F)).mp mass

  let Q := S.filter layer
  let H := S.filter (CoreHit c)
  let D := insert m (m.divisors.filter (fun _ => m.divisors.card ≤ h))
  have mPos : 0 < m := Nat.ordCompl_pos 2 ha.ne'
  have divs : D.card ≤ h+1 := by
    by_cases few : m.divisors.card≤h
    · simpa [D,few,mPos.ne'] using (show m.divisors.card≤h+1 by omega)
    · simp [D,few]
  let M := fun i : ℕ => S.filter (fun z => z∣mersenne i ∧ mersenne i≤z^h)
  let P := fun i : ℕ => S.filter (fun z => z∣2^i+1 ∧ 2^i+1≤z^h)
  have sub : Q ⊆ D.biUnion (fun i => M i ∪ P i) := by
    intro z hz
    obtain ⟨zs,_,i,di,whereI,minusOrPlus⟩ := mem_filter.mp hz
    have ii : i∈D := whereI.elim (fun eq => eq ▸ mem_insert_self ..)
      (fun size => mem_insert_of_mem (mem_filter.mpr ⟨di,size⟩))
    apply mem_biUnion.mpr ⟨i,ii,?_⟩
    exact minusOrPlus.elim (fun f => mem_union_left _ (mem_filter.mpr ⟨zs,f⟩))
      (fun f => mem_union_right _ (mem_filter.mpr ⟨zs,f⟩))
  have smallQ : Q.card ≤ (h+1)*(2*h) := by
    have each (i : ℕ) (hi : i∈D) : (M i∪P i).card≤2*h := by
      have ip : 0 < i := (mem_insert.mp hi).elim (fun e => e ▸ mPos)
        (fun d => Nat.pos_of_mem_divisors (mem_filter.mp d).1)
      have minus := large_factors (mersenne_pos.mpr ip) (M i)
        (fun z hz => ⟨(pr z (Finset.mem_filter.mp hz).1).1,(Finset.mem_filter.mp hz).2⟩)
      have plus := large_factors (Nat.succ_pos (2^i)) (P i)
        (fun z hz => ⟨(pr z (Finset.mem_filter.mp hz).1).1,(Finset.mem_filter.mp hz).2⟩)
      have both := Finset.card_union_le (M i) (P i)
      omega
    calc Q.card ≤ (D.biUnion (fun i => M i∪P i)).card := card_le_card sub
         _ ≤ ∑ i∈D,(M i∪P i).card := card_biUnion_le
         _ ≤ ∑ _i∈D, 2*h := sum_le_sum each
         _ = D.card*(2*h) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ divs
  have cover : l.length ≤ ((range (max c 3+1) ∪ Q)∪H).card := by
    apply nested_side_hits ha hc hK pr bal marks chain
    intro e he
    obtain ⟨s,x,es,lt,path,bad⟩ := pay e he
    refine ⟨s,es,lt,?_⟩
    rcases supported_or_exit ha hc hK pr bal es.2.1 path with ⟨xs,trail⟩|⟨h,hH,trail⟩
    · rcases bad with impossible|low|large
      · exact (impossible xs).elim
      · exact ⟨x,mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))),trail⟩
      · exact ⟨x,mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨xs,large⟩)),trail⟩
    · exact ⟨h,mem_union_right _ hH,trail⟩
  have a₁ := Finset.card_union_le (range (max c 3+1)) Q
  have a₂ := Finset.card_union_le (range (max c 3+1) ∪ Q) H
  have a₃ := residual_hit_count hc hK pr bal
  change H.card ≤ _ at a₃
  rw [Finset.card_range] at a₁
  omega

/-- The square drop survives passage to an arbitrary subsequence of this
spine. Every later parent lies below the earlier selected child. -/
theorem depth_sublist {S : Finset ℕ} {l v : List (ℕ×ℕ)}
    (prop : ∀ x∈S,x.Prime) (lo : ∀x∈S,2<x)
    (marks : ∀ e∈l, e.1∈S ∧ e.2∈S ∧ e.2∣1+e.1)
    (square : ∀ e∈l, e.2^2≤e.1) (sub : v.Sublist l)
    (h : l.IsChain (fun e f => ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣1+x) e.2 f.1 ∧ f.2^2≤e.2)) :
    v.IsChain (fun e f => ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣1+x) e.2 f.1 ∧ f.2^2≤e.2) := by
  let Edge (S : Finset ℕ) (x y : ℕ) := x∈S ∧ y∈S ∧ y∣1+x
  have spine_pairwise {S : Finset ℕ} {l : List (ℕ×ℕ)}
      (marks : ∀ e∈l, Edge S e.1 e.2)
      (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2 ≤ e.2)) :
      l.Pairwise (fun e f => ReflTransGen (Edge S) e.2 f.1) := by
    induction l with
    | nil => exact .nil
    | cons e v ih =>
      cases v with
      | nil => simp
      | cons f t =>
        obtain ⟨ef,ft⟩ := List.isChain_cons_cons.mp chain
        have pm := ih (fun g hg => marks g (List.mem_cons_of_mem _ hg)) ft
        apply List.pairwise_cons.mpr ⟨?_,pm⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl|ht
        · exact ef.1
        · exact (ef.1.tail (marks f (by simp))).trans ((List.pairwise_cons.mp pm).1 g ht)

  have allPair := spine_pairwise marks h
  apply List.Pairwise.isChain
  apply List.Pairwise.sublist sub
  apply List.Pairwise.imp_of_mem _ allPair
  intro e f _ hf route
  exact ⟨route,(square f hf).trans (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.path_le lo prop route)⟩

theorem split_length {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.filter (fun x => decide (P x))).length + (l.filter (fun x => decide (¬P x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [decide_not] at ih ⊢
    by_cases h : P x <;> simp [h] <;> omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ h B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1 + q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
      let walk := ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y∣1+x)
      let m := ordCompl[2] a
      let layer := fun (z : ℕ) => 0<z ∧ ∃ i∈m.divisors, (i=m ∨ m.divisors.card≤h) ∧ ((z∣mersenne i ∧ mersenne i≤z^h) ∨ (z∣2^i+1 ∧ 2^i+1≤z^h))
      let spent := fun (e : ℕ×ℕ) => ∃ s x, edge e.1 s ∧ e.2<s ∧ walk s x ∧ (x∉S ∨ x ≤ max c 3 ∨ layer x)
      let unary := fun (e : ℕ×ℕ) => ∃ s, edge e.1 s ∧ e.2<s ∧ ¬∃ t u v, walk s t ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧ u<v ∧ u∣1+t ∧ v∣1+t
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ l : List (ℕ × ℕ),
        (∀ e ∈ l, e ∈ high ∧ Odd ((1 + e.1).factorization 2) ∧ e.1 % 3 = 1 ∧
          (∀ w ∈ insert 3 (c.primeFactors.erase 2), ¬ w ∣ 1 + e.1) ∧
          2 * e.2 * (e.2 + 2) ≤ 1 + e.1) →
        l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2 ^ 2 ≤ e.2) →
        (∀ e∈l, ¬spent e ∧ unary e) → l.length ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ h B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1 + q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
      let walk := ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y∣1+x)
      let m := ordCompl[2] a
      let layer := fun (z : ℕ) => 0<z ∧ ∃ i∈m.divisors, (i=m ∨ m.divisors.card≤h) ∧ ((z∣mersenne i ∧ mersenne i≤z^h) ∨ (z∣2^i+1 ∧ 2^i+1≤z^h))
      let spent := fun (e : ℕ×ℕ) => ∃ s x, edge e.1 s ∧ e.2<s ∧ walk s x ∧ (x∉S ∨ x ≤ max c 3 ∨ layer x)
      let unary := fun (e : ℕ×ℕ) => ∃ s, edge e.1 s ∧ e.2<s ∧ ¬∃ t u v, walk s t ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧ u<v ∧ u∣1+t ∧ v∣1+t
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ l : List (ℕ × ℕ),
        (∀ e ∈ l, e ∈ high ∧ Odd ((1 + e.1).factorization 2) ∧ e.1 % 3 = 1 ∧
          (∀ w ∈ insert 3 (c.primeFactors.erase 2), ¬ w ∣ 1 + e.1) ∧
          2 * e.2 * (e.2 + 2) ≤ 1 + e.1) →
        l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2 ^ 2 ≤ e.2) →
        (∀ e∈l, ¬spent e ∧ ¬unary e) → l.length ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1.H2 := by
  classical
  intro one two c hc pc
  obtain ⟨h₁,U,hU⟩ := one c hc pc
  obtain ⟨h₂,V,hV⟩ := two c hc pc
  let h := max h₁ h₂
  refine ⟨(max c 3+1)+(h+1)*(2*h)+(∑ q∈c.primeFactors,c.factorization q)+U+V,?_⟩
  intro a S b u children smaller marked high edge ha hs hI pr bal l params chain
  let walk := ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y∣1+x)
  let m := ordCompl[2] a
  let layer := fun (z : ℕ) => 0<z ∧ ∃ i∈m.divisors, (i=m ∨ m.divisors.card≤h) ∧ ((z∣mersenne i ∧ mersenne i≤z^h) ∨ (z∣2^i+1 ∧ 2^i+1≤z^h))
  let spent := fun (e : ℕ×ℕ) => ∃ s x, edge e.1 s ∧ e.2<s ∧ walk s x ∧ (x∉S ∨ x ≤ max c 3 ∨ layer x)
  let unary := fun (e : ℕ×ℕ) => ∃ s, edge e.1 s ∧ e.2<s ∧ ¬∃ t u v, walk s t ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧ u<v ∧ u∣1+t ∧ v∣1+t
  let debt := l.filter (fun e => decide (spent e))
  let good := l.filter (fun e => decide (¬spent e))
  let line := good.filter (fun e => decide (unary e))
  let fork := good.filter (fun e => decide (¬unary e))
  have raw {e : ℕ×ℕ} (he : e∈l) : e.1∈S ∧ e.2∈S ∧ e.2∣1+e.1 := by
    have eh := (Finset.mem_filter.mp (params e he).1).1
    obtain ⟨p,ps,ins⟩ := Finset.mem_biUnion.mp eh
    obtain ⟨q,qs,eq⟩ := Finset.mem_image.mp ins
    obtain rfl := eq
    exact ⟨ps,Finset.mem_filter.mp (Finset.mem_filter.mp qs).1⟩
  have square (e : ℕ×ℕ) (he : e∈l) : e.2^2≤e.1 := by
    have hh := (params e he).2.2.2.2
    nlinarith
  have ch {v : List (ℕ×ℕ)} (sv : v.Sublist l) := depth_sublist
    (fun p hp => (pr p hp).1) (fun p hp => (Finset.mem_Icc.mp (hI hp)).1) (fun _ he => raw he) square sv chain
  have dsub : debt.Sublist l := List.filter_sublist
  have gsub : good.Sublist l := List.filter_sublist
  have usub : line.Sublist l := List.filter_sublist.trans gsub
  have vsub : fork.Sublist l := List.filter_sublist.trans gsub
  let K := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  have k0 : K≠0 := Finset.prod_ne_zero_iff.mpr (fun q hq => by omega)
  have eq : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p) := by
    change (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏ p∈S,(1+p)) =
      2*(2^a*c)*(∏ p∈S,p) at bal
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0<a) hc] at bal
    exact bal
  have dsize := paid_side_levels (h:=h) (l:=debt) (by omega : 0<a) hc k0 pr eq
    (fun e he => raw (dsub.subset he)) (ch dsub)
    (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
  have keep (k : ℕ) (kh : k≤h) {e : ℕ×ℕ} (free : ¬spent e) :
      ¬∃ s x, edge e.1 s ∧ e.2<s ∧ walk s x ∧ (x∉S ∨ x ≤ max c 3 ∨
        (0<x ∧ ∃ i∈m.divisors, (i=m ∨ m.divisors.card≤k) ∧
          ((x∣mersenne i ∧ mersenne i≤x^k) ∨ (x∣2^i+1 ∧ 2^i+1≤x^k)))) := by
    rintro ⟨s,x,es,lt,path,bad⟩
    apply free
    refine ⟨s,x,es,lt,path,?_⟩
    rcases bad with a|a|⟨xp,i,di,cond,fac⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · refine Or.inr (Or.inr ⟨xp,i,di,cond.imp_right (fun hh=>hh.trans kh),?_⟩)
      have power := Nat.pow_le_pow_right xp kh
      exact fac.imp (fun v => ⟨v.1,v.2.trans power⟩) (fun v => ⟨v.1,v.2.trans power⟩)
  have a₁ := hU a S ha hs hI pr bal line (fun e he => params e (usub.subset he)) (ch usub) (fun e he => by
    obtain ⟨eg,el⟩ := List.mem_filter.mp he
    exact ⟨keep _ (le_max_left ..) (of_decide_eq_true (List.mem_filter.mp eg).2),of_decide_eq_true el⟩)
  have a₂ := hV a S ha hs hI pr bal fork (fun e he => params e (vsub.subset he)) (ch vsub) (fun e he => by
    obtain ⟨eg,el⟩ := List.mem_filter.mp he
    exact ⟨keep _ (le_max_right ..) (of_decide_eq_true (List.mem_filter.mp eg).2),of_decide_eq_true el⟩)
  have bd := Finset.sum_le_sum (s:=c.primeFactors)
    (fun q _ => Nat.sub_le (c.factorization q-K.factorization q) ((2^a+1).factorization q) |>.trans (Nat.sub_le _ _))
  have eq₁ : debt.length+good.length=l.length := split_length l spent
  have eq₂ : line.length+fork.length=good.length := split_length good unary
  omega

theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro c hc pc <;> obtain ⟨B,bnd⟩ := h c hc pc <;> refine ⟨1,B,?_⟩ <;>
    intro a S b u children smaller marked high edge walk m layer spent unary ha hs hI pr bal l params chain kept <;>
    exact bnd a S ha hs hI pr bal l params chain

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R2

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2
import Mathlib

/-!
# Prime factors congruent to 13 modulo 24 in the upper Aurifeuillian factor

For an odd divisor d greater than one, the exponent s and d determine the
only possible support of a balanced factor U = 2^(2s+1) + 2^(s+1) + 1.
For each prime p dividing U we can likewise reconstruct the unique support
of any allocation of p to a power of two. The three remaining uniform
bounds concern the first successors of those local supports.

The proof partitions the source with multiplicity. Allocations using an odd
output factor cost at most the number of prime factors of d. Disjoint pure
allocations meeting a prime at most max(d,13) cost at most the number of such
primes. In all other allocations each vertex lies in one of three residue
classes and contributes an odd binary valuation. A first successor of p
is 7 modulo 24. The children distinguish a Mersenne successor, a different
prime successor, and a composite squarefree successor with two distinct
prime factors. The converse embeds each odd d into an admissible powerful
core and bounds a finite initial interval of s.

The division and source-partition lemmas in event PRs 49716 and 69654
are due to their contributor drdedge. M. V. Subbarao and L. J. Warren
studied the underlying unitary-perfect-number problem. The event's Lean
contributions are distributed under the Apache License 2.0.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H2_R1

namespace UpperFlow
open Finset

theorem root_mem {p k : ℕ} {T : Finset ℕ} (pp : p.Prime) (po : p ≠ 2)
    (pr : ∀ q ∈ T, q.Prime ∧ 2 < q)
    (eq : p * (∏ q ∈ T, (q+1)) = 2^k * (∏ q ∈ T, q)) : p ∈ T := by
  have d : p ∣ 2^k * (∏ q ∈ T, q) := eq ▸ dvd_mul_right _ _
  rcases pp.dvd_mul.mp d with h | h
  · exact (po ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))).elim
  · obtain ⟨q,hq,pq⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq pp (pr q hq).1).mp pq) ▸ hq

/-- Allocate the individual factors of a source to disjoint sets of successor
primes. Each eligible factor is paid for by a prime in B or by an odd prime
factor of M. The latter count includes multiplicities. -/
theorem allocate (xs : List ℕ) (B : Finset ℕ) (M : ℕ) (P : Finset ℕ)
    (mp : 0 < M) (pr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (prime : ∀ p ∈ xs, p.Prime)
    (eq : xs.prod * (∏ p ∈ P, (p+1)) = M * (∏ p ∈ P, p))
    (good : ∀ p ∈ xs, p % 24 = 13 → ∀ L ⊆ P, ∀ k : ℕ,
      p * (∏ q ∈ L, (q+1)) = 2^k * (∏ q ∈ L, q) → ∃ u ∈ L, u ∈ B) :
    xs.countP (fun p => decide (p%24=13)) ≤
      M.primeFactorsList.countP (fun p => decide (p≠2)) + (P ∩ B).card := by
  classical
  induction xs generalizing P M with
  | nil => simp
  | cons p xs ih =>
    rw [List.prod_cons] at eq
    obtain ⟨L,R,dis,un,C,D,cd,leq,req⟩ :=
      LeafArithmetic.partition_source P p xs.prod M pr eq
    have ls : L ⊆ P := un ▸ subset_union_left
    have rs : R ⊆ P := un ▸ subset_union_right
    have pos : 0 < C * D := cd ▸ mp
    have cp : 0 < C := Nat.pos_of_mul_pos_right pos
    have dp : 0 < D := Nat.pos_of_mul_pos_left pos
    have le := ih D R dp (fun q h => pr q (rs h))
      (fun q h => prime q (List.mem_cons_of_mem _ h)) req
      (fun q h hq T hT i hi => good q (List.mem_cons_of_mem _ h) hq T (hT.trans rs) i hi)
    let w := fun q : ℕ => decide (q≠2)
    have add : M.primeFactorsList.countP w =
        C.primeFactorsList.countP w + D.primeFactorsList.countP w := by
      rw [←cd,LeafArithmetic.weight_mul w cp.ne' dp.ne']
    have sub : R ∩ B ⊆ P ∩ B := inter_subset_inter_right rs
    have cr := card_le_card sub
    change xs.countP _ ≤ D.primeFactorsList.countP w + _ at le
    change (p :: xs).countP _ ≤ M.primeFactorsList.countP w + _
    by_cases pick : p%24=13
    · have inc : (p :: xs).countP (fun q : ℕ => decide (q%24=13)) =
            xs.countP (fun q : ℕ => decide (q%24=13)) + 1 := by simp [pick]
      rw [inc]
      by_cases h : ∃ k, C=2^k
      · obtain ⟨k,h⟩ := h
        rw [h] at leq
        obtain ⟨u,ul,ub⟩ := good p (by simp) pick L ls k leq
        have fresh : u ∉ R := fun h => Finset.disjoint_left.mp dis ul h
        have pc : u ∈ P ∩ B := mem_inter.mpr ⟨ls ul,ub⟩
        have zz : u ∉ R ∩ B := fun h => fresh (mem_inter.mp h).1
        have jump := card_le_card (insert_subset pc sub)
        rw [card_insert_of_notMem zz] at jump
        omega
      · have pay : 0 < C.primeFactorsList.countP w := by
          by_contra! zero
          have unique {q} (qp : q.Prime) (qd : q∣C) : q=2 := by
            by_contra ne
            have one := LeafArithmetic.weight_positive w qp cp.ne' qd (by simp [w,ne])
            omega
          exact h ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd cp.ne' unique⟩
        omega
    · have inc : (p :: xs).countP (fun q : ℕ => decide (q%24=13)) =
            xs.countP (fun q : ℕ => decide (q%24=13)) := by simp [pick]
      rw [inc]
      omega

theorem allocate_seed {F d j : ℕ} {P B : Finset ℕ} (fp : 0 < F) (dp : 0 < d)
    (pr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (eq : F * (∏ p ∈ P, (p+1)) = (2^j*d) * (∏ p ∈ P, p))
    (good : ∀ p ∈ F.primeFactors, p%24=13 → ∀ L ⊆ P, ∀ k : ℕ,
      p * (∏ q ∈ L, (q+1)) = 2^k * (∏ q ∈ L, q) → ∃ u ∈ L, u ∈ B) :
    F.primeFactorsList.countP (fun q => decide (q%24=13)) ≤
      d.primeFactorsList.countP (fun q => decide (q≠2)) + B.card := by
  let w := fun q : ℕ => decide (q≠2)
  have h := allocate F.primeFactorsList B (2^j*d) P (by positivity) pr
    (fun q h => Nat.prime_of_mem_primeFactorsList h)
    (by rwa [Nat.prod_primeFactorsList fp.ne'])
    (fun q h => good q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList h,
      Nat.dvd_of_mem_primeFactorsList h,fp.ne'⟩))
  have v : (2:ℕ).primeFactorsList.countP w = 0 := by simp [w,Nat.primeFactorsList_prime Nat.prime_two]
  change _ ≤ (2^j*d).primeFactorsList.countP w + _ at h
  rw [LeafArithmetic.weight_mul w (by positivity) dp.ne',
    LeafArithmetic.weight_pow w (by decide) j,v,mul_zero,zero_add] at h
  exact h.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)

end UpperFlow

namespace UpperFlow
open Finset

theorem no_successor_from_below {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pl : 2<p) (ql : 2<q) (le : p≤q) : ¬q∣p+1 := by
  intro dv
  have lt := Nat.le_of_dvd (Nat.succ_pos p) dv
  by_cases e:p=q
  · subst p
    exact qp.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp dv)
  · obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
    obtain ⟨l,hl⟩ := qp.odd_of_ne_two (by omega)
    omega

theorem support_bound {F d j : ℕ} {P : Finset ℕ} (fp : 0<F)
    (pr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (eq : F * (∏ p ∈ P, (p+1)) = (2^j*d) * (∏ p ∈ P, p)) :
    ∀ p ∈ P, p≤F := by
  intro p hp
  let q := P.max' ⟨p,hp⟩
  have qm : q∈P := P.max'_mem _
  have hit : q∣F * (∏ u∈P,(u+1)) := eq ▸
    (dvd_prod_of_mem (fun u : ℕ => u) qm).trans (dvd_mul_left _ _)
  rcases (pr q qm).1.dvd_mul.mp hit with h|h
  · exact (P.le_max' p hp).trans (Nat.le_of_dvd fp h)
  · obtain ⟨u,hu,dv⟩ := ((pr q qm).1.prime.dvd_finsetProd_iff _).mp h
    exact (no_successor_from_below (pr u hu).1 (pr q qm).1 (pr u hu).2 (pr q qm).2
      (P.le_max' u hu) dv).elim

theorem descending_valuation {F d j q : ℕ} {P : Finset ℕ} (fp : 0<F) (dp : 0<d)
    (qp : q.Prime) (ql : 2<q) (pr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (eq : F * (∏ p ∈ P, (p+1)) = (2^j*d) * (∏ p ∈ P, p)) :
    (F * (∏ p ∈ P.filter (q < ·), (p+1))).factorization q =
      d.factorization q + if q∈P then 1 else 0 := by
  classical
  have s (T : Finset ℕ) : (∏ p∈T,(p+1)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have v := congrArg (fun x : ℕ => x.factorization q) eq
  change (F * (∏ p∈P,(p+1))).factorization q = ((2^j*d) * (∏ p∈P,p)).factorization q at v
  have t : (2^j : ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by omega : q≠2) ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      (qp.dvd_of_dvd_pow h)))
  have vn : (∏ p∈P,p).factorization q = if q∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p h => (pr p h).1.ne_zero)]
    trans ∑ p∈P, if p=q then 1 else 0
    · apply sum_congr rfl
      intro p hp
      by_cases e:p=q
      · subst p; simp [qp.factorization_self]
      · simp [e,Nat.factorization_eq_zero_of_not_dvd (fun dv =>
          e (((Nat.prime_dvd_prime_iff_eq qp (pr p hp).1).mp dv).symm))]
    · classical
      simp
  have vs : (∏ p∈P.filter (q < ·),(p+1)).factorization q =
      (∏ p∈P,(p+1)).factorization q := by
    rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),sum_filter]
    apply sum_congr rfl
    intro p hp
    split_ifs with gt
    · rfl
    · exact (Nat.factorization_eq_zero_of_not_dvd
        (no_successor_from_below (pr p hp).1 qp (pr p hp).2 ql (by omega))).symm
  rw [Nat.factorization_mul fp.ne' (s P),Nat.factorization_mul (by positivity : 2^j*d≠0)
    (prod_ne_zero_iff.mpr (fun p h => (pr p h).1.ne_zero)),Nat.factorization_mul (by positivity) dp.ne',
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,t,zero_add,vn] at v
  rw [Nat.factorization_mul fp.ne' (s _),Finsupp.add_apply,vs]
  exact v

theorem recover_support {F d j : ℕ} {P : Finset ℕ} (fp : 0<F) (dp : 0<d)
    (pr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (eq : F * (∏ p ∈ P, (p+1)) = (2^j*d) * (∏ p ∈ P, p)) :
    (Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T => let q := F-i; if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ p∈T,(p+1))).factorization q then insert q T else T)) F = P := by
  classical
  let sweep := (Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T => let q := F-i; if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ p∈T,(p+1))).factorization q then insert q T else T))
  have at_cut (i : ℕ) (le : i≤F) : sweep i = P.filter (F-i < ·) := by
    induction i with
    | zero =>
      change ∅ = P.filter (F-0 < ·)
      ext q
      simp only [Nat.sub_zero,notMem_empty,mem_filter,false_iff,not_and]
      intro qm
      exact not_lt.mpr (support_bound fp pr eq q qm)
    | succ i ih =>
      let q := F-i
      have pq : 0<q := by dsimp [q]; omega
      have step : sweep (i+1) =
        (if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ p∈sweep i,(p+1))).factorization q
          then insert q (sweep i) else sweep i) := rfl
      rw [step,ih (by omega)]
      change (if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ p∈P.filter (q < ·),(p+1))).factorization q
          then insert q (P.filter (q < ·)) else P.filter (q < ·)) = _
      have condition : (q.Prime ∧ 2<q ∧ d.factorization q <
          (F*(∏ p∈P.filter (q < ·),(p+1))).factorization q) ↔ q∈P := by
        constructor
        · rintro ⟨prime,large,gt⟩
          by_contra! no
          rw [descending_valuation fp dp prime large pr eq,if_neg no] at gt
          omega
        · intro qm
          refine ⟨(pr _ qm).1,(pr _ qm).2,?_⟩
          rw [descending_valuation fp dp (pr _ qm).1 (pr _ qm).2 pr eq,if_pos qm]
          omega
      rw [if_congr condition rfl rfl]
      have cut : F-(i+1)+1=q := by dsimp [q]; omega
      by_cases qm : q∈P
      · rw [if_pos qm]
        ext y
        simp only [mem_insert,mem_filter]
        constructor
        · rintro (rfl | ⟨hy,hgt⟩)
          · exact ⟨qm,by omega⟩
          · exact ⟨hy,by omega⟩
        · rintro ⟨hy,hgt⟩
          by_cases e : y=q
          · exact Or.inl e
          · exact Or.inr ⟨hy,by omega⟩
      · rw [if_neg qm]
        ext y
        simp only [mem_filter]
        constructor
        · rintro ⟨hy,hgt⟩; exact ⟨hy,by omega⟩
        · rintro ⟨hy,hgt⟩
          have e : y ≠ q := fun e => qm (e ▸ hy)
          exact ⟨hy,by omega⟩
  change sweep F=P
  rw [at_cut F (le_refl _)]
  ext q
  simp only [Nat.sub_self,mem_filter,and_iff_left_iff_imp]
  intro h
  exact (pr q h).1.pos
end UpperFlow

namespace UpperFlow
open Finset

theorem odd_part {z : ℕ} (hz : Odd z) : ordCompl[2] z=z :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd z Nat.prime_two).mpr
    (Or.inr (by obtain ⟨k,hk⟩ := hz; omega))

theorem odd_prod {T : Finset ℕ} (pr : ∀ q∈T,q.Prime ∧ 2<q) : Odd (∏q∈T,q) := by
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
  intro h
  obtain ⟨q,hq,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
  exact (by have := (pr q hq).2; omega : 2≠q)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr q hq).1).mp dv)

theorem squarefree_set {T : Finset ℕ} (pr : ∀ q∈T,q.Prime) : Squarefree (∏q∈T,q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp
      ((pr p hp).coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq (pr p hp) (pr q hq)).mp h)))
  · exact fun p hp => (pr p hp).squarefree

theorem pure_odd_test {p k : ℕ} {L : Finset ℕ} (pr : ∀ q∈L,q.Prime ∧ 2<q)
    (eq : p*(∏q∈L,(q+1))=2^k*(∏q∈L,q)) :
    ordCompl[2] (p*(∏q∈L,(q+1)))=(∏q∈L,q) := by
  rw [eq,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,odd_part (odd_prod pr)]

theorem converse_odd_test {p : ℕ} {L : Finset ℕ}
    (eq : ordCompl[2] (p*(∏q∈L,(q+1)))=(∏q∈L,q)) :
    ∃ k:ℕ, p*(∏q∈L,(q+1))=2^k*(∏q∈L,q) := by
  refine ⟨(p*(∏q∈L,(q+1))).factorization 2,?_⟩
  rw [←eq]
  exact (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm

theorem pure_children {p k : ℕ} {L : Finset ℕ} (pp : p.Prime) (res : p%24=13)
    (pr : ∀ q∈L,q.Prime ∧ 2<q) (eq : p*(∏q∈L,(q+1))=2^k*(∏q∈L,q)) :
    let m:=(p+1)/2
    Squarefree m ∧ m%12=7 ∧ m.primeFactors ⊆ L.erase p ∧
    (m.Prime →
      (∃ e, e.Prime ∧ m+1=2^e) ∨
      (∃ r ∈ (L.erase p).erase m, r.Prime ∧ 2<r ∧ r∣m+1)) ∧
    (¬m.Prime → 2 ≤ m.primeFactors.card) := by
  classical
  let m:=(p+1)/2
  change Squarefree m ∧ _ ∧ _ ∧ _ ∧ _
  have key : 2*m=p+1 := by dsimp [m]; omega
  have mres : m%12=7 := by dsimp [m]; omega
  have mo:Odd m:=Nat.odd_iff.mpr (by omega)
  have mg : 1 < m :=by omega
  have pl:=root_mem pp (by omega) pr eq
  let R:=L.erase p
  have rs:R⊆L:=erase_subset _ _
  have subpr := fun q (hq:q∈R) => pr q (rs hq)
  have peeled : (p+1)*(∏q∈R,(q+1))=2^k*(∏q∈R,q) := by
    rw [←mul_prod_erase _ (fun q:ℕ => q+1) pl,←mul_prod_erase _ (fun q:ℕ => q) pl] at eq
    apply Nat.eq_of_mul_eq_mul_left pp.pos
    dsimp [R]
    linear_combination eq
  have dv : m∣2^k*(∏q∈R,q) := by rw [←peeled,←key]; exact (dvd_mul_left m 2).trans (dvd_mul_right _ _)
  have md : m∣∏q∈R,q := ((Nat.coprime_two_right.mpr mo).pow_right k).dvd_of_dvd_mul_left dv
  have ms:= (squarefree_set (fun q (h:q∈R) => (subpr q h).1)).squarefree_of_dvd md
  have factors : m.primeFactors ⊆ R := by
    intro q hq
    obtain ⟨r,hr,d⟩:=((Nat.prime_of_mem_primeFactors hq).prime.dvd_finsetProd_iff _).mp
      ((Nat.dvd_of_mem_primeFactors hq).trans md)
    exact ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (subpr r hr).1).mp d) ▸ hr
  refine ⟨ms,mres,factors,?_,?_⟩
  · intro mp
    have mm := factors (Nat.mem_primeFactors.mpr ⟨mp,dvd_rfl,by omega⟩)
    by_cases pure: ∃ e:ℕ,m+1=2^e
    · obtain ⟨e,he⟩:=pure
      have eprime : e.Prime := Nat.Prime.of_mersenne (show (mersenne e).Prime from by
        change (2^e-1).Prime
        simpa only [←he,Nat.add_sub_cancel] using mp)
      exact Or.inl ⟨e,eprime,he⟩
    · right
      have oddq : ∃q, q.Prime ∧ q∣m+1 ∧ q≠2 := by
        by_contra! no
        exact pure ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero _)
          (fun {q} qp qd => no q qp qd)⟩
      obtain ⟨r,rp,rd,rne⟩:=oddq
      have d : r∣2^k*(∏q∈R,q) := peeled ▸
        (rd.trans (dvd_prod_of_mem (fun q:ℕ => q+1) mm)).trans (dvd_mul_left _ _)
      rcases rp.dvd_mul.mp d with h|h
      · exact (rne ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))).elim
      · obtain ⟨q,hq,t⟩:=(rp.prime.dvd_finsetProd_iff _).mp h
        have rm : r∈R := ((Nat.prime_dvd_prime_iff_eq rp (subpr q hq).1).mp t) ▸ hq
        have diff : r≠m := fun he => rp.not_dvd_one ((Nat.dvd_add_right (he ▸ dvd_refl r : r ∣ m)).mp rd)
        exact ⟨r,Finset.mem_erase.mpr ⟨diff,rm⟩,rp,by have:=rp.two_le; omega,rd⟩
  · change ¬m.Prime → 2 ≤ m.primeFactors.card
    intro np
    by_contra! small
    have nemp := (Nat.nonempty_primeFactors.mpr mg)
    have one:m.primeFactors.card=1:=by have:=nemp.card_pos; omega
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
    have qprime:=Nat.prime_of_mem_primeFactors (show q∈m.primeFactors by simp [hq])
    have same:=Nat.prod_primeFactors_of_squarefree ms
    rw [hq,prod_singleton] at same
    exact np (same ▸ qprime : m.Prime)

end UpperFlow

namespace DyadicBounds
open Finset

theorem upper_phase {s d j : ℕ} {P : Finset ℕ} (gd : 4*(d+1)≤2^s)
    (d1 : 1<d) (od : Odd d) (pr : ∀p∈P,p.Prime ∧ 2<p)
    (cap : (∏p∈P,(p+1))<2*(∏p∈P,p))
    (eq : (2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    j+d.log2=2*s+1 := by
  let H := 2^(2*s+1)
  let F := 2*(2^s)*(2^s)+2*(2^s)+1
  have hz := SeedHalves.total_eq s
  have fl : H<F := by dsimp [H,F]; omega
  have lower : F≤2^j*d := SeedHalves.source_le (fun p hp=>(pr p hp).1.pos) eq
  have upper : 2^j*d<2*F := SeedHalves.amount_lt (fun p hp=>(pr p hp).1.pos)
    (show 0<F by dsimp [F];positivity) eq cap
  have strict : 2^j*d<2*H := by
    by_contra! large
    have jpos : 0<j := by
      by_contra! bad
      have j0 : j=0 := by omega
      rw [j0,pow_zero,one_mul] at lower
      dsimp [F] at lower
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos.ne'
    rw [pow_succ] at upper large
    have middle : H≤2^k*d ∧ 2^k*d≤F := by
      rw [mul_right_comm (2^k) 2 d] at upper large
      omega
    apply SeedHalves.band_excludes_odd (s:=s) (k:=k) gd d1 od _ middle.2
    have e := SeedHalves.lower_sum s
    change _+2*2^s=H+1 at e
    have pos := Nat.two_pow_pos s
    omega
  have same : (2^j*d).log2=2*s+1 := by
    apply (Nat.log2_eq_iff (Nat.mul_ne_zero (Nat.two_pow_pos j).ne' (by omega))).mpr
    refine ⟨fl.le.trans lower,?_⟩
    rw [pow_succ]
    change 2^j*d<H*2
    omega
  have scale : (2^j*d).log2=j+d.log2 := by
    apply (Nat.log2_eq_iff (Nat.mul_ne_zero (Nat.two_pow_pos j).ne' (by omega))).mpr
    constructor
    · rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
    · rw [Nat.add_assoc,pow_add]
      exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos j)
  exact scale.symm.trans same

theorem normalized {s d j : ℕ} {P : Finset ℕ} (gd : 4*(d+1)≤2^s)
    (d1 : 1<d) (od : Odd d) (pr : ∀p∈P,p.Prime ∧ 2<p)
    (cap : (∏p∈P,(p+1))<2*(∏p∈P,p))
    (eq : (2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    2^d.log2*(2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=
      2^(2*s+1)*d*(∏p∈P,p) := by
  have phase := upper_phase gd d1 od pr cap eq
  rw [←phase,pow_add]
  linear_combination (2^d.log2)*eq

end DyadicBounds

namespace UpperOrder
open Finset

theorem full_factor (s:ℕ) :
    (4:ℕ)^(2*s+1)+1=(2*((2^s)*(2^s-1))+1)*(2*(2^s)*(2^s)+2*(2^s)+1) := by
  rw [←SeedHalves.seed_split,show (4:ℕ)=2^2 by decide,←pow_mul]
  congr 2
  omega

theorem separate {r s:ℕ} (rp:r.Prime) (hit:r∣2*(2^s)*(2^s)+2*(2^s)+1) :
    r≠2 ∧ ¬r∣2*((2^s)*(2^s-1))+1 := by
  let z:=(2:ℕ)^s
  have zp : 0<z := Nat.two_pow_pos _
  change r∣2*z*z+2*z+1 at hit
  have r2 : r≠2 := by
    rintro rfl
    have ev : 2∣2*z*z+2*z := (dvd_mul_of_dvd_left (dvd_mul_right 2 z) z).add (dvd_mul_right 2 z)
    omega
  refine ⟨r2,?_⟩
  intro lower
  change r∣2*(z*(z-1))+1 at lower
  have d : (2*(z*(z-1))+1)+4*z=2*z*z+2*z+1 := by
    have sd := congrArg (fun t:ℕ=>z*t) (Nat.sub_add_cancel (show 1≤z by omega))
    nlinarith only [sd]
  rw [←d] at hit
  have rest: r∣4*z := (Nat.dvd_add_right lower).mp hit
  have pw : 4*z=2^(2+s) := by rw [pow_add];rfl
  rw [pw] at rest
  exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow rest))

theorem upper_lift {s r:ℕ} (rp:r.Prime) (hit:r∣2*(2^s)*(2^s)+2*(2^s)+1) :
    (2*s+1).factorization r+1 ≤ (2*(2^s)*(2^s)+2*(2^s)+1).factorization r := by
  letI : Fact r.Prime := ⟨rp⟩
  let t:=2*s+1
  let e:=t.factorization r
  let v:=ordCompl[r] t
  let x:=4^v
  have shape : t=v*r^e := (Nat.mul_comm v (r^e)).trans (Nat.ordProj_mul_ordCompl_eq_self t r) |>.symm
  have pair := separate rp hit
  have full : r∣4^t+1 := by rw [full_factor];exact dvd_mul_of_dvd_right hit _
  have xn: (4:ℕ)^t=x^(r^e) := by dsimp only [x];rw [←pow_mul,shape]
  have div : r∣x+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr full
    rw [xn] at z
    push_cast at z
    have fr : (x:ZMod r)^(r^e)=(x:ZMod r) := by
      simpa only [ZMod.card] using FiniteField.pow_card_pow e (x:ZMod r)
    rw [fr] at z
    exact (ZMod.natCast_eq_zero_iff _ r).mp (by push_cast; exact z)
  have free : ¬r∣x := by
    intro dx
    have one := (Nat.dvd_add_right dx).mp div
    exact rp.not_dvd_one one
  have lift:=padicValNat.pow_add_pow (rp.odd_of_ne_two pair.1) div free ((rp.odd_of_ne_two pair.1).pow (n:=e))
  rw [one_pow,←xn,padicValNat.prime_pow] at lift
  have hpos : 0<padicValNat r (x+1) := by
    rw [←Nat.factorization_def _ rp]
    exact rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) div
  have valu : (4^t+1).factorization r=(2*(2^s)*(2^s)+2*(2^s)+1).factorization r := by
    rw [full_factor,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd pair.2,zero_add]
  rw [←valu,Nat.factorization_def (4^t+1) rp,lift]
  change e+1≤padicValNat r (x+1)+e
  omega

theorem ordinary_count (P:Finset ℕ) (pr:∀p∈P,p.Prime) (r:ℕ) :
    (∏p∈P,p).factorization r=if r∈P then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q h=>(pr q h).ne_zero)]
  have each (q:ℕ) (h:q∈P) : q.factorization r=if q=r then 1 else 0 := by
    rw [(pr q h).factorization,Finsupp.single_apply]
  rw [sum_congr rfl each]
  simp

theorem supply_cap {U j d r:ℕ} {P:Finset ℕ} (up:0<U) (dp:0<d)
    (prime:r.Prime) (r2:r≠2) (pr:∀p∈P,p.Prime)
    (eq:U*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    U.factorization r≤d.factorization r+(if r∈P then 1 else 0) := by
  have xp : 0<∏p∈P,p := prod_pos (fun p hp=>(pr p hp).pos)
  have div : U∣(2^j*d)*(∏p∈P,p) := eq ▸ dvd_mul_right U _
  have vv := (Nat.factorization_le_iff_dvd up.ne' (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos j) dp) xp).ne').2 div r
  have no : ¬r∣2^j := fun h=>r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul (Nat.mul_pos (Nat.two_pow_pos _) dp).ne' xp.ne',Finsupp.add_apply,
    Nat.factorization_mul (Nat.two_pow_pos _).ne' dp.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add,ordinary_count P pr] at vv
  exact vv

theorem index_gcd {s j d:ℕ} {P:Finset ℕ} (dp:0<d) (pr:∀p∈P,p.Prime)
    (eq:(2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    Nat.gcd (2*(2^s)*(2^s)+2*(2^s)+1) (2*s+1) ∣ d := by
  let U:=2*(2^s)*(2^s)+2*(2^s)+1
  let t:=2*s+1
  let G:=Nat.gcd U t
  have up : 0<U := Nat.succ_pos _
  have tp : 0<t := Nat.succ_pos _
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ up
  apply (Nat.factorization_le_iff_dvd gp.ne' dp.ne').1
  intro r
  by_cases rp:r.Prime
  · by_cases hit:r∣U
    · have v1:=upper_lift rp hit
      have v2:=supply_cap up dp rp (separate rp hit).1 pr eq
      have v3: G.factorization r≤t.factorization r :=
        (Nat.factorization_le_iff_dvd gp.ne' tp.ne').2 (Nat.gcd_dvd_right U t) r
      change t.factorization r+1≤U.factorization r at v1
      split at v2 <;> omega
    · have miss : ¬r∣G := fun h=>hit (h.trans (Nat.gcd_dvd_left _ _))
      rw [Nat.factorization_eq_zero_of_not_dvd miss]
      exact Nat.zero_le _
  · simp only [Nat.factorization_eq_zero_of_not_prime _ rp];rfl

end UpperOrder

namespace UpperOrder

theorem fermat_dvd {r:ℕ} (rp:r.Prime) (r2:r≠2) : r∣2^(r-1)-1 := by
  letI : Fact r.Prime := ⟨rp⟩
  have f : (2:ZMod r)≠0 := by
    intro h
    have c : ((2:ℕ):ZMod r)=0 := by simpa only [Nat.cast_ofNat] using h
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ r).mp c))
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  rw [Nat.cast_sub (Nat.one_le_two_pow (n:=r-1)),Nat.cast_pow,Nat.cast_two,Nat.cast_one,
    ZMod.pow_card_sub_one_eq_one f,sub_self]

theorem valuation_exact {s r:ℕ} (rp:r.Prime) (hit:r∣2*(2^s)*(2^s)+2*(2^s)+1) :
    (2*(2^s)*(2^s)+2*(2^s)+1).factorization r =
      (2^(r-1)-1).factorization r+(2*s+1).factorization r := by
  letI : Fact r.Prime := ⟨rp⟩
  let t:=2*s+1
  let w:=2^(2*t)
  let D:=2^(r-1)
  let U:=2*(2^s)*(2^s)+2*(2^s)+1
  let L:=2*((2^s)*(2^s-1))+1
  have xy := separate rp hit
  have r2:=xy.1
  have nd:=fun (d:r∣2)=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
  have od:=rp.odd_of_ne_two r2
  have rge:=rp.two_le
  have t1 : 0<t := Nat.succ_pos _
  have w1 : 1<w := Nat.one_lt_two_pow (by positivity)
  have d1 : 1<D := Nat.one_lt_two_pow (by omega : r-1≠0)
  have full : w+1=L*U := by
    dsimp only [w,L,U,t]
    rw [pow_mul,show (2:ℕ)^2=4 by decide,full_factor]
  have pl : r∣w+1 := full ▸ dvd_mul_of_dvd_right hit _
  have nr : ¬r∣w-1 := by
    intro bad
    have de : (w-1)+2=w+1 := by omega
    exact nd ((Nat.dvd_add_right bad).mp (de ▸ pl))
  have ws : 2^(4*t)-1=(w-1)*(w+1) := by
    have pow : 2^(4*t)=w^2 := by dsimp only [w]; rw [←pow_mul];congr 1;ring
    rw [pow]
    have wm : (w-1)+1=w := by omega
    have sum : w^2=(w-1)*(w+1)+1 := by nlinarith only [wm,congrArg (fun t:ℕ=>t*w) wm]
    omega
  have square := pl.trans (dvd_mul_left (w+1) (w-1))
  rw [←ws] at square
  have rD := fermat_dvd rp r2
  have big1 : 1<2^(4*t) := Nat.one_lt_two_pow (by positivity)
  have left:=padicValNat.pow_sub_pow od (x:=2^(4*t)) (y:=1) big1 square
    (fun bad=>nd (rp.dvd_of_dvd_pow bad)) (n:=r-1) (by have:=rp.two_le;omega)
  have right:=padicValNat.pow_sub_pow od (x:=D) (y:=1) d1 rD
    (fun bad=>nd (rp.dvd_of_dvd_pow bad)) (n:=4*t) (by positivity)
  have ww : (2^(4*t))^(r-1)=D^(4*t) := by dsimp only [D]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have nr1 : ¬r∣r-1 := fun d=>by have:=Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le;omega) d; omega
  have no4 : ¬r∣4 := fun d=>nd (rp.dvd_of_dvd_pow (n:=2) (show r∣2^2 from d))
  rw [one_pow,ww,padicValNat.eq_zero_of_not_dvd nr1,add_zero,ws,
    padicValNat.mul (by omega : w-1≠0) (Nat.succ_ne_zero _),
    padicValNat.eq_zero_of_not_dvd nr,zero_add] at left
  change padicValNat r (D^(4*t)-1)=padicValNat r (w+1) at left
  rw [full,
    padicValNat.mul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _),
    padicValNat.eq_zero_of_not_dvd xy.2,zero_add] at left
  rw [one_pow,padicValNat.mul (by decide : (4:ℕ)≠0) t1.ne',padicValNat.eq_zero_of_not_dvd no4,zero_add] at right
  simpa only [Nat.factorization_def _ rp] using left.symm.trans right

theorem local_allowance {s j d r:ℕ} {P:Finset ℕ} (dp:0<d) (pr:∀p∈P,p.Prime)
    (rp:r.Prime) (hit:r∣2*(2^s)*(2^s)+2*(2^s)+1)
    (eq:(2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    (2^(r-1)-1).factorization r+(2*s+1).factorization r ≤
      d.factorization r+(if r∈P then 1 else 0) := by
  rw [←valuation_exact rp hit]
  exact supply_cap (Nat.succ_pos _) dp rp (separate rp hit).1 pr eq

end UpperOrder

namespace UpperOrder
open Finset

theorem regular_root {s j d r : ℕ} {P : Finset ℕ} (dp : 0 < d) (pr : ∀ p ∈ P, p.Prime)
    (rp : r.Prime) (hit : r ∣ 2*(2^s)*(2^s)+2*(2^s)+1) (clear : ¬ r ∣ d)
    (eq : (2*(2^s)*(2^s)+2*(2^s)+1)*(∏ p ∈ P,(p+1))=(2^j*d)*(∏ p ∈ P,p)) :
    ¬ r^2 ∣ 2^(r-1)-1 := by
  have cap := local_allowance dp pr rp hit eq
  rw [Nat.factorization_eq_zero_of_not_dvd clear,zero_add] at cap
  have exp : 0 < r-1 := by have := rp.two_le; omega
  have big : 1 < (2:ℕ)^(r-1) := one_lt_pow₀ (by decide) exp.ne'
  intro dv
  have bound := (rp.pow_dvd_iff_le_factorization (by omega : 2^(r-1)-1≠0)).mp dv
  split_ifs at cap <;> omega

end UpperOrder

namespace UpperOrder

theorem rank_factor {s r:ℕ} (rp:r.Prime) (hit:r∣2*(2^s)*(2^s)+2*(2^s)+1) :
    ∃u v:ℕ, 2*s+1=(2*u+1)*(2*v+1) ∧ orderOf (2:ZMod r)=4*(2*u+1) ∧
      (2:ZMod r)^(2*(2*u+1))= -1 := by
  letI : Fact r.Prime := ⟨rp⟩
  let T:=2*s+1
  have r2 := (separate rp hit).1
  have full : r∣4^T+1 := by rw [full_factor]; exact dvd_mul_of_dvd_right hit _
  have minus : (2:ZMod r)^(2*T)= -1 := by
    have zz := (ZMod.natCast_eq_zero_iff _ r).mpr full
    push_cast at zz
    rw [pow_mul,show (2:ZMod r)^2=4 by norm_num]
    linear_combination zz
  have div4 : orderOf (2:ZMod r)∣4*T := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*T=2*T*2 by ring,pow_mul,minus,neg_one_sq]
  have div2 : ¬orderOf (2:ZMod r)∣2*T := by
    intro h
    have neg := minus.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)
    have zr : ((2:ℕ):ZMod r)=0 := by push_cast;linear_combination -neg
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ r).mp zr))
  obtain ⟨a,h,a4,ht,eq⟩:=exists_dvd_and_dvd_of_dvd_mul div4
  have af : a=4 := by
    by_contra! no
    have h1:=Nat.mem_divisors.mpr ⟨a4,(by decide : (4:ℕ)≠0)⟩
    rw [show (4:ℕ).divisors={1,2,4} by decide] at h1
    have d : a∣2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at h1
      rcases h1 with rfl|rfl|rfl <;> simp_all
    exact div2 (eq ▸ Nat.mul_dvd_mul d ht)
  rw [af] at eq
  obtain ⟨k,tk⟩:=ht
  have ok : Odd (h*k) := tk ▸ (show Odd T from ⟨s,rfl⟩)
  have oh:=(Nat.odd_mul.mp ok).1
  have hpos:=oh.pos
  have atneg : (2:ZMod r)^(2*h) = -1 := by
    have sq : ((2:ZMod r)^(2*h))^2=1 := by
      rw [←pow_mul,show 2*h*2=4*h by ring,←eq,pow_orderOf_eq_one]
    rcases sq_eq_one_iff.mp sq with yes|yes
    · have bad := orderOf_dvd_of_pow_eq_one yes
      rw [eq] at bad
      have zz := Nat.le_of_dvd (show 0<2*h by omega) bad
      omega
    · exact yes
  obtain ⟨u,hu⟩:=oh
  obtain ⟨v,hv⟩:=(Nat.odd_mul.mp ok).2
  exact ⟨u,v,by simpa only [←hu,←hv] using tk,by simpa only [←hu] using eq,by simpa only [←hu] using atneg⟩

theorem gauss_sign {r:ℕ} (x y:ZMod r) (sq:x^2= -1) (v:ℕ) :
    (1+x^(2*v+1)+y*x^v=0) ↔
      ((v%4=0 ∨ v%4=3) ∧ 1+x+y=0) ∨ ((v%4=1 ∨ v%4=2) ∧ 1+x-y=0) := by
  have pw : x^4=1 := by calc
    _=(x^2)^2 := by ring
    _=_ := by rw [sq,neg_one_sq]
  have cut : x^v=x^(v%4) := by
    conv_lhs => rw [←Nat.mod_add_div v 4,pow_add,pow_mul,pw,one_pow,mul_one]
  have base : x^(2*v+1)=x*(x^(v%4))^2 := by
    rw [show 2*v+1=v*2+1 by omega,pow_succ,pow_mul,cut,mul_comm]
  have transform (z:ZMod r) : (1-x+z*x=0) ↔ (1+x-z=0) := by
    constructor
    · intro h
      linear_combination x*h-(z-1)*sq
    · intro h
      linear_combination (-x)*h+sq
  obtain h|h|h|h : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
  · simp [base,cut,h]
  · simp only [base,cut,h,pow_one,sq, mul_neg,mul_one,or_true,true_or,
      false_or,or_false,true_and,false_and]
    norm_num
    simpa only [sub_eq_add_neg] using transform y
  · simp [base,cut,h,sq]
    ring_nf
  · have cube : x^3 = -x := by linear_combination x*sq
    simp only [base,cut,h,cube,neg_sq,sq,mul_neg,mul_one,or_true,true_or,
      false_or,or_false,true_and,false_and]
    norm_num
    simpa only [sub_eq_add_neg,neg_neg,neg_mul] using transform (-y)

theorem upper_mod {r s:ℕ} :
    r∣2*(2^s)*(2^s)+2*(2^s)+1 ↔ (1+(2:ZMod r)^(2*s+1)+2^(s+1)=0) := by
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  have pw : (2:ZMod r)^(2*s+1)=2*(2^s)*(2^s) := by rw [show 2*s+1=s+s+1 by omega,pow_succ,pow_add];ring
  rw [pw,pow_succ]
  constructor <;> intro hh <;> linear_combination hh

theorem lower_mod {r s:ℕ} :
    r∣2*((2^s)*(2^s-1))+1 ↔ (1+(2:ZMod r)^(2*s+1)-2^(s+1)=0) := by
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub (show 1≤(2:ℕ)^s from Nat.one_le_two_pow)]
  have pw : (2:ZMod r)^(2*s+1)=2*(2^s)*(2^s) := by rw [show 2*s+1=s+s+1 by omega,pow_succ,pow_add];ring
  rw [pw,pow_succ]
  constructor <;> intro hh <;> linear_combination hh

theorem upper_signature {r s:ℕ} (rp:r.Prime) (hit:r∣2*(2^s)*(2^s)+2*(2^s)+1) :
    ∃u v:ℕ, 2*s+1=(2*u+1)*(2*v+1) ∧ orderOf (2:ZMod r)=4*(2*u+1) ∧
      ((((2*v+1)%8=1 ∨ (2*v+1)%8=7) ∧ r∣2*(2^u)*(2^u)+2*(2^u)+1) ∨
       (((2*v+1)%8=3 ∨ (2*v+1)%8=5) ∧ r∣2*((2^u)*(2^u-1))+1)) := by
  obtain ⟨u,v,shape,ord,sq⟩:=rank_factor rp hit
  have mid : s+1=(u+1)+(2*u+1)*v := by nlinarith only [shape]
  let x:ZMod r:=2^(2*u+1)
  let y:ZMod r:=2^(u+1)
  have xx : x^2= -1 := by dsimp [x]; rw [←pow_mul,Nat.mul_comm];exact sq
  have rel:= upper_mod.mp hit
  have aa : (2:ZMod r)^(2*s+1)=x^(2*v+1) := by rw [shape,pow_mul]
  have bb : (2:ZMod r)^(s+1)=y*x^v := by rw [mid,pow_add,pow_mul]
  rw [aa,bb] at rel
  have alt := (gauss_sign x y xx v).mp rel
  refine ⟨u,v,shape,ord,?_⟩
  rcases alt with ⟨vv,yes⟩|⟨vv,yes⟩
  · exact Or.inl ⟨by omega,upper_mod.mpr yes⟩
  · exact Or.inr ⟨by omega,lower_mod.mpr yes⟩

end UpperOrder

namespace UpperOrder

theorem mersenne_successor {s r e:ℕ} (rp:r.Prime) (hit:r∣2*(2^s)*(2^s)+2*(2^s)+1)
    (ep:Odd e) (large:5≤e) (form:r+3=2^(e+1)) :
    e+2 ≤ Nat.gcd (2*s+1) (2^(e-1)-1) := by
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨u,v,shape,ord,roots⟩:=upper_signature rp hit
  let h:=2*u+1
  have hp : 0<h := Nat.succ_pos _
  have hx : h∣2*s+1 := ⟨2*v+1,shape⟩
  have dn : (2:ZMod r) ≠ 0 := by
    intro no
    have dd : r∣2 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact no)
    exact (separate rp hit).1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dd)
  have dord:=orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one dn)
  have epos : 1≤(2:ℕ)^(e-1) := Nat.one_le_two_pow
  have e0 : (2:ℕ)^(e+1)=4*2^(e-1) := calc
    _=2^(2+(e-1)) := congrArg (fun t=>(2:ℕ)^t) (by omega)
    _=_ := by rw [pow_add];rfl
  have fr : r-1=4*(2^(e-1)-1) := by omega
  rw [ord,fr] at dord
  have hy : h∣2^(e-1)-1 := (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp dord
  have pp : r ≤ 2^h+2^(u+1)+1 := by
    have pow : (2:ℕ)^h=2*(2^u)*(2^u) := by
      dsimp only [h];rw [show 2*u+1=u+u+1 by omega,pow_succ,pow_add];ring
    rw [pow,pow_succ]
    rcases roots with ⟨_,du⟩|⟨_,dl⟩
    · have bound:=Nat.le_of_dvd (Nat.succ_pos _) du
      omega
    · have bound:=Nat.le_of_dvd (Nat.succ_pos _) dl
      have mon:=Nat.mul_le_mul_left (2^u) (Nat.sub_le (2^u) 1)
      nlinarith only [bound,mon]
  have bigger : e<h := by
    by_contra! small
    have up : u+1≤e-1 := by dsimp only [h] at small;omega
    have xu:=Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) up
    have xh:=Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) small
    have pe : (2:ℕ)^e=2^(e-1)*2 := by
      calc _=2^((e-1)+1) := congrArg (fun k=>(2:ℕ)^k) (by omega)
           _=_ := pow_succ ..
    have limit := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 4≤e-1 by omega)
    omega
  have jump : e+2≤h := by obtain ⟨k,hk⟩:=ep;dsimp only [h] at bigger ⊢;omega
  exact jump.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)) (Nat.dvd_gcd hx hy))

end UpperOrder

namespace UpperOrder

theorem upper_signature_iff {r s:ℕ} (rp:r.Prime) :
    r∣2*(2^s)*(2^s)+2*(2^s)+1 ↔
    ∃u v:ℕ, 2*s+1=(2*u+1)*(2*v+1) ∧ orderOf (2:ZMod r)=4*(2*u+1) ∧
      ((((2*v+1)%8=1 ∨ (2*v+1)%8=7) ∧ r∣2*(2^u)*(2^u)+2*(2^u)+1) ∨
       (((2*v+1)%8=3 ∨ (2*v+1)%8=5) ∧ r∣2*((2^u)*(2^u-1))+1)) := by
  refine ⟨upper_signature rp,?_⟩
  rintro ⟨u,v,shape,ord,alt⟩
  let : Fact r.Prime := ⟨rp⟩
  let h:=2*u+1
  let x:ZMod r:=2^h
  let y:ZMod r:=2^(u+1)
  have hp : 0<h := Nat.succ_pos _
  have xx : x^2= -1 := by
    have sq : (x^2)^2=1 := by
      dsimp only [x]
      rw [←pow_mul,←pow_mul,show h*(2*2)=4*h by ring,←ord,pow_orderOf_eq_one]
    rcases sq_eq_one_iff.mp sq with yes|yes
    · dsimp only [x] at yes
      rw [←pow_mul] at yes
      have dd := orderOf_dvd_of_pow_eq_one yes
      rw [ord] at dd
      change 4*h∣h*2 at dd
      have bad:=Nat.le_of_dvd (show 0<h*2 by omega) dd
      omega
    · exact yes
  have sig : 1+x^(2*v+1)+y*x^v=0 := by
    apply (gauss_sign x y xx v).2
    rcases alt with ⟨mod,hit⟩|⟨mod,hit⟩
    · exact Or.inl ⟨by omega, upper_mod.mp hit⟩
    · exact Or.inr ⟨by omega, lower_mod.mp hit⟩
  have mid : s+1=(u+1)+(2*u+1)*v := by nlinarith only [shape]
  apply upper_mod.mpr
  have aa : (2:ZMod r)^(2*s+1)=x^(2*v+1) := by rw [shape,pow_mul]
  have bb : (2:ZMod r)^(s+1)=y*x^v := by rw [mid,pow_add,pow_mul]
  rwa [aa,bb]

end UpperOrder

namespace UpperFlow
open Finset

theorem recovered_primes (F d : ℕ) : ∀p∈(fun (F d : ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
      let q := F-i
      if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ v∈T,(v+1))).factorization q
      then insert q T else T) F) F d, p.Prime ∧ 2<p := by
  classical
  let sweep (i : ℕ) := Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
    let q := F-i
    if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ v∈T,(v+1))).factorization q
    then insert q T else T) i
  have ok (i:ℕ) : ∀p∈sweep i, p.Prime ∧ 2<p := by
    induction i with
    | zero => simp [sweep]
    | succ i ih =>
      intro p hp
      change p∈(if (F-i).Prime ∧ 2<F-i ∧ d.factorization (F-i) <
        (F*(∏ v∈sweep i,(v+1))).factorization (F-i)
        then insert (F-i) (sweep i) else sweep i) at hp
      split_ifs at hp with h
      · rcases mem_insert.mp hp with rfl|h0
        · exact ⟨h.1,h.2.1⟩
        · exact ih p h0
      · exact ih p hp
  exact ok F

theorem finite_test {s d : ℕ} (gd : 4*(d+1)≤2^s) (hd : 1<d) (od : Odd d) :
    let U:=2*(2^s)*(2^s)+2*(2^s)+1
    let P:=(fun (F d : ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
      let q := F-i
      if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ v∈T,(v+1))).factorization q
      then insert q T else T) F) U d
    (∃ j, ∃ T : Finset ℕ, (∀q∈T,q.Prime ∧ 2<q) ∧
      (∏q∈T,(q+1))<2*(∏q∈T,q) ∧ U*(∏q∈T,(q+1))=(2^j*d)*(∏q∈T,q)) ↔
    Nat.gcd U (2*s+1)∣d ∧
      U*(∏q∈P,(q+1))=(2^(2*s+1-d.log2)*d)*(∏q∈P,q) := by
  classical
  let U:=2*(2^s)*(2^s)+2*(2^s)+1
  let P:=(fun (F d : ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
      let q := F-i
      if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ v∈T,(v+1))).factorization q
      then insert q T else T) F) U d
  change (∃ j, ∃ T : Finset ℕ, _ ∧ _ ∧ U*_=_*_) ↔
    Nat.gcd U (2*s+1)∣d ∧ U*(∏q∈P,(q+1))=(_*d)*(∏q∈P,q)
  have dp:0<d:=by omega
  have up:0<U:=Nat.succ_pos _
  constructor
  · rintro ⟨j,T,pr,cap,eq⟩
    have ident : P=T := recover_support up dp pr eq
    have dy := DyadicBounds.upper_phase gd hd od pr cap eq
    have e : 2*s+1-d.log2=j := by omega
    exact ⟨UpperOrder.index_gcd dp (fun q h => (pr q h).1) eq,by rwa [ident,e]⟩
  · rintro ⟨_,eq⟩
    have dl : d.log2 ≤ s := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      exact (Nat.log2_self_le dp.ne').trans (by omega)
    have scale : (2:ℕ)^(2*s+1-d.log2)*d < 2*U := by
      have bd:=Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=d))
        (Nat.two_pow_pos (2*s+1-d.log2))
      rw [←pow_add,show 2*s+1-d.log2+(d.log2+1)=2*s+1+1 by omega,pow_succ,SeedHalves.total_eq] at bd
      dsimp [U]
      omega
    have positive : 0<∏q∈P,q := Finset.prod_pos (fun q h => (recovered_primes U d q h).1.pos)
    refine ⟨_,P,recovered_primes U d,?_,eq⟩
    have h:=Nat.mul_lt_mul_of_pos_right scale positive
    rw [←eq] at h
    exact Nat.lt_of_mul_lt_mul_left (by convert h using 1 <;> ring : U*(∏q∈P,(q+1)) < U*(2*(∏q∈P,q)))

theorem distinct_count {F : ℕ} (B : Finset ℕ)
    (ad : ∀ p∈B, p∈F.primeFactors ∧ p%24=13) :
    B.card ≤ F.primeFactorsList.countP (fun q=>decide (q%24=13)) := by
  classical
  let xs := F.primeFactorsList.filter (fun q=>decide (q%24=13))
  have sub : B ⊆ xs.toFinset := by
    intro p hp
    obtain ⟨pf,res⟩ := ad p hp
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨(Nat.mem_primeFactorsList_iff_dvd ((Nat.mem_primeFactors.mp pf).2.2)
      (Nat.prime_of_mem_primeFactors pf)).mpr (Nat.dvd_of_mem_primeFactors pf),by simpa using res⟩
  calc
    B.card ≤ xs.toFinset.card := Finset.card_le_card sub
    _ ≤ xs.length := xs.toFinset_card_le
    _ = _ := List.countP_eq_length_filter.symm

end UpperFlow

namespace ResidueFlow
open Finset LeafArithmetic
open scoped Classical

/-- Propagate a Boolean weight independently through the squarefree shift product. -/
theorem transfer {F j d : ℕ} {P : Finset ℕ} (fp : 0<F) (dp : 0<d)
    (pr : ∀p∈P, p.Prime ∧ 2<p)
    (eq : F*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) (w : ℕ→Bool) (w2 : w 2=false)
    (loss : ℕ→ℕ) (each : ∀p∈P, (if w p then 1 else 0) ≤
      (p+1).primeFactorsList.countP w + loss p) :
    F.primeFactorsList.countP w ≤ d.primeFactorsList.countP w + ∑p∈P,loss p := by
  have all := congrArg (fun x : ℕ=>x.primeFactorsList.countP w) eq
  have yp : (∏p∈P,(p+1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _=>Nat.succ_ne_zero p
  have xp : (∏p∈P,p) ≠ 0 := prod_ne_zero_iff.mpr fun p h=>(pr p h).1.ne_zero
  have single (p : ℕ) (pm : p∈P) : p.primeFactorsList.countP w=(if w p then 1 else 0) := by
    simp [Nat.primeFactorsList_prime (pr p pm).1,List.countP_cons]
  have zeroTwo : (2:ℕ).primeFactorsList.countP w=0 := by
    simp [Nat.primeFactorsList_prime Nat.prime_two,w2,List.countP_cons]
  change (F*(∏p∈P,(p+1))).primeFactorsList.countP w =
    ((2^j*d)*(∏p∈P,p)).primeFactorsList.countP w at all
  rw [weight_mul w fp.ne' yp,weight_prod w P _ (fun p _=>Nat.succ_ne_zero p),
      weight_mul w (Nat.mul_pos (Nat.two_pow_pos j) dp).ne' xp,
      weight_mul w (Nat.two_pow_pos j).ne' dp.ne',weight_pow w (by decide : (2:ℕ)≠0) j,
      zeroTwo,Nat.mul_zero,zero_add,weight_prod w P _ (fun p h=>(pr p h).1.ne_zero),
      sum_congr rfl single] at all
  have bound := sum_le_sum each
  rw [sum_add_distrib] at bound
  simp only [Nat.succ_eq_add_one] at all
  omega

/-- The odd half of the shift of any 13 mod 24 integer has a prime divisor 3 mod 4. -/
theorem thirteen_child {p : ℕ} (h : p%24=13) :
    ∃r∈((p+1)/2).primeFactors, r∣p+1 ∧ r≠2 ∧ r%4=3 ∧
      (r%24=7 ∨ r=3 ∨ r%3=2 ∨ r%8=3) := by
  let z := (p+1)/2
  have zp : 0<z := by dsimp [z]; omega
  have parity : z%4=3 := by dsimp [z]; omega
  obtain ⟨r,rp,rz,rm⟩ := factor_not_one (n:=z) (m:=4) zp.ne' (by decide) (by omega)
  have n2 : r≠2 := by
    rintro rfl
    obtain ⟨i,hi⟩:=rz
    omega
  have odd := rp.mod_two_eq_one_iff_ne_two.mpr n2
  have r4 : r%4=3 := by omega
  have zd : z∣p+1 := ⟨2,by dsimp [z];omega⟩
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rz,zp.ne'⟩,rz.trans zd,n2,r4,?_⟩
  by_cases rd : 3∣r
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp rd).symm)
  · have nz : r%3≠0 := fun h=>rd (Nat.dvd_of_mod_eq_zero h)
    omega

/-- Every 13 mod 24 occurrence having no 7 mod 24 divisor of its odd half,
together with the previously expended residue classes, is paid by the fixed output. -/
theorem missing_seven_with_old {F j d : ℕ} {P : Finset ℕ} (fp : 0<F) (dp : 0<d)
    (pr : ∀p∈P, p.Prime ∧ 2<p)
    (eq : F*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    let old := fun p : ℕ=>decide (p≠2 ∧ (p=3 ∨ p%3=2 ∨ p%8=3))
    let w := fun p : ℕ=>decide (old p=true ∨
      (p%24=13 ∧ ∀r∈((p+1)/2).primeFactors,r%24≠7))
    F.primeFactorsList.countP w ≤ d.primeFactorsList.countP w+1 := by
  intro old w
  have inc {x : ℕ} (v : old x=true) : w x=true := by
    simp only [w,decide_eq_true_eq]
    exact Or.inl v
  have extend (n : ℕ) : n.primeFactorsList.countP old ≤ n.primeFactorsList.countP w :=
    List.countP_mono_left fun q _ h=>inc h
  have bound := transfer fp dp pr eq w (by norm_num [w,old]) (fun p:ℕ=>if p=3 then 1 else 0) (by
    intro p hp
    have oldpay := successor_cost p (pr p hp).1 (by have := (pr p hp).2; omega)
    change (if old p then 1 else 0) ≤ (p+1).primeFactorsList.countP old + (if p=3 then 1 else 0) at oldpay
    by_cases active : w p=true
    · rw [if_pos active]
      simp only [w,decide_eq_true_eq] at active
      rcases active with op|⟨r13,n7⟩
      · rw [if_pos op] at oldpay
        have := extend (p+1)
        omega
      · obtain ⟨r,rm,rd,r2,_,seven|other⟩:=thirteen_child r13
        · exact (n7 r rm seven).elim
        · have hit : w r=true := inc (decide_eq_true ⟨r2,other⟩)
          have prime := Nat.prime_of_mem_primeFactors rm
          have paid := weight_positive w prime (Nat.succ_ne_zero p) rd hit
          change 0 < (p+1).primeFactorsList.countP w at paid
          omega
    · rw [if_neg active]
      exact Nat.zero_le _)
  have sum : (∑p∈P,if p=3 then 1 else 0)≤1 := by simp; split <;> omega
  omega

theorem missing_seven {F j d : ℕ} {P : Finset ℕ} (fp : 0<F) (dp : 0<d)
    (pr : ∀p∈P, p.Prime ∧ 2<p)
    (eq : F*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    F.primeFactorsList.countP (fun p=>decide (p%24=13 ∧
      ∀ r∈((p+1)/2).primeFactors,r%24≠7)) ≤ d.primeFactorsList.length+1 := by
  apply le_trans _ ((missing_seven_with_old fp dp pr eq).trans
    (Nat.add_le_add_right List.countP_le_length 1))
  apply List.countP_mono_left
  intro p _ h
  simp only [decide_eq_true_eq] at h ⊢
  exact Or.inr h

/-- The only additional uncovered vertices for the weight of every nonneutral
odd prime are 7 mod 24 and have completely neutral odd successors. -/
theorem terminal_bound {F j d : ℕ} {P : Finset ℕ} (fp : 0<F) (dp : 0<d)
    (pr : ∀p∈P, p.Prime ∧ 2<p)
    (eq : F*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    let w := fun q : ℕ=>decide (q≠2 ∧ q%24≠1)
    let T := P.filter (fun p=>p%24=7 ∧ ∀r∈(p+1).primeFactors,r=2 ∨ r%24=1)
    F.primeFactorsList.countP w ≤ d.primeFactorsList.countP w+1+T.card := by
  classical
  intro w T
  let old := fun p : ℕ=>decide (p≠2 ∧ (p=3 ∨ p%3=2 ∨ p%8=3))
  have inc {q : ℕ} (oh : old q=true) : w q=true := by
    obtain ⟨h2,h⟩:=of_decide_eq_true oh
    exact decide_eq_true ⟨h2,by rcases h with h|h|h <;> omega⟩
  have more (m : ℕ) : m.primeFactorsList.countP old ≤ m.primeFactorsList.countP w :=
    List.countP_mono_left fun q _ h=>inc h
  have d3 : (∑p∈P,if p=3 then 1 else 0)≤1 := by simp; split <;> omega
  have bound := transfer fp dp pr eq w (by decide)
    (fun p:ℕ=>(if p=3 then 1 else 0)+(if p∈T then 1 else 0)) (by
      intro p hp
      by_cases active : w p=true
      · rw [if_pos active]
        by_cases oh : old p=true
        · have op := successor_cost p (pr p hp).1 (by have := (pr p hp).2; omega)
          change (if old p then 1 else 0) ≤ (p+1).primeFactorsList.countP old + (if p=3 then 1 else 0) at op
          rw [if_pos oh] at op
          have := more (p+1)
          omega
        · obtain ⟨n2,n1⟩:=of_decide_eq_true active
          have pm := (pr p hp).1.mod_two_eq_one_iff_ne_two.mpr n2
          have not3 : ¬3∣p := by
            intro dv
            have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp dv
            exact oh (decide_eq_true ⟨n2,Or.inl same.symm⟩)
          have notOld : ¬(p≠2 ∧ (p=3 ∨ p%3=2 ∨ p%8=3)) := fun hh=>oh (decide_eq_true hh)
          have cases : p%24=7 ∨ p%24=13 := by omega
          rcases cases with sv|th
          · by_cases term : p∈T
            · rw [if_pos term]; omega
            · have ex : ∃r∈(p+1).primeFactors, ¬(r=2 ∨ r%24=1) := by
                by_contra! miss
                exact term (mem_filter.mpr ⟨hp,sv,miss⟩)
              obtain ⟨r,rm,rr⟩:=ex
              obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp rm
              have hit : w r=true := decide_eq_true ⟨fun h=>rr (Or.inl h),fun h=>rr (Or.inr h)⟩
              have paid := weight_positive w rp (Nat.succ_ne_zero p) rd hit
              change 0 < (p+1).primeFactorsList.countP w at paid
              omega
          · obtain ⟨r,rm,rd,n2,r4,_⟩:=thirteen_child th
            have hit : w r=true := decide_eq_true ⟨n2,by omega⟩
            have paid := weight_positive w (Nat.prime_of_mem_primeFactors rm) (Nat.succ_ne_zero p) rd hit
            change 0 < (p+1).primeFactorsList.countP w at paid
            omega
      · rw [if_neg active]; omega)
  have sub : T⊆P := filter_subset ..
  have filt : P.filter (fun p=>p∈T) = T := by rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  have counted : (∑p∈P,if p∈T then (1:ℕ) else 0)=T.card := by
    rw [←card_filter,filt]
  rw [sum_add_distrib,counted] at bound
  omega

end ResidueFlow

namespace ResidueFlow
open Finset LeafArithmetic
open scoped Classical

theorem pure_member {F k r : ℕ} {L : Finset ℕ}
    (pr : ∀q∈L,q.Prime ∧ 2<q)
    (bal : F*(∏q∈L,(q+1))=2^k*(∏q∈L,q))
    (rp : r.Prime) (r2 : r≠2) (dv : r∣F*(∏q∈L,(q+1))) : r∈L := by
  rw [bal] at dv
  have no : ¬r∣2^k := fun h=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  obtain ⟨q,hq,h⟩ := (rp.prime.dvd_finsetProd_iff _).mp ((rp.dvd_mul.mp dv).resolve_left no)
  exact ((Nat.prime_dvd_prime_iff_eq rp (pr q hq).1).mp h).symm ▸ hq

theorem clean_residues {F k : ℕ} {L : Finset ℕ}
    (pr : ∀q∈L,q.Prime ∧ 2<q) (no3 : 3∉L)
    (bal : F*(∏q∈L,(q+1))=2^k*(∏q∈L,q)) :
    ∀q∈L, q%24=1 ∨ q%24=7 ∨ q%24=13 := by
  let w := fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  have none : ∀q:ℕ,q∈L → w q=false := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro qm
      by_contra! active
      have value : w q=true := by cases v : w q <;> simp_all
      have qp := (pr q qm).1
      have q2 := (pr q qm).2
      have q3 : q≠3 := fun e=>no3 (e ▸ qm)
      have c := successor_cost q qp (by omega)
      change (if w q then 1 else 0)≤(q+1).primeFactorsList.countP w+(if q=3 then 1 else 0) at c
      rw [if_pos value,if_neg q3,add_zero] at c
      obtain ⟨r,rl,rw'⟩ := List.countP_pos_iff.mp (show 0<(q+1).primeFactorsList.countP w from c)
      have rp := Nat.prime_of_mem_primeFactorsList rl
      have rd := Nat.dvd_of_mem_primeFactorsList rl
      have r2 := (of_decide_eq_true rw').1
      have rm := pure_member pr bal rp r2
        (dvd_mul_of_dvd_right (rd.trans (dvd_prod_of_mem (fun q:ℕ=>q+1) qm)) _)
      have less : r<q := by
        obtain ⟨n,hn⟩ := rd
        have ro := rp.mod_two_eq_one_iff_ne_two.mpr r2
        have qo := qp.mod_two_eq_one_iff_ne_two.mpr (by omega)
        have n2 : 2≤n := by
          by_contra! sm
          interval_cases n <;> simp only [mul_zero,mul_one] at hn <;> omega
        have := Nat.mul_le_mul_left r n2
        omega
      exact Bool.noConfusion ((ih r less rm).symm.trans rw')
  intro q qm
  have clear := none q qm
  have q2 := (pr q qm).2
  have q3 : ¬3∣q := fun h=>no3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q qm).1).mp h) ▸ qm)
  have qo := (pr q qm).1.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have nw : ¬(q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)) := fun v=>Bool.noConfusion (clear.symm.trans (decide_eq_true v))
  omega

end ResidueFlow

namespace ResidueFlow
open Finset LeafArithmetic
open scoped Classical

theorem clean_child_mem {F k p : ℕ} {L : Finset ℕ}
    (pr : ∀q∈L,q.Prime ∧ 2<q) (no3 : 3∉L)
    (bal : F*(∏q∈L,(q+1))=2^k*(∏q∈L,q)) (pm : p∈L) (r13 : p%24=13) :
    ∃r∈((p+1)/2).primeFactors,r∈L ∧ r%24=7 := by
  obtain ⟨r,mem,dv,n2,rg,_⟩:=thirteen_child r13
  have rm := pure_member pr bal (Nat.prime_of_mem_primeFactors mem) n2
    (dvd_mul_of_dvd_right (dv.trans (dvd_prod_of_mem (fun q:ℕ=>q+1) pm)) _)
  have one := clean_residues pr no3 bal r rm
  exact ⟨r,mem,rm,by omega⟩

theorem clean_child {k p : ℕ} {L : Finset ℕ} (pp : p.Prime) (r13 : p%24=13)
    (pr : ∀q∈L,q.Prime ∧ 2<q) (no3 : 3∉L)
    (bal : p*(∏q∈L,(q+1))=2^k*(∏q∈L,q)) :
    ∃r∈((p+1)/2).primeFactors,r∈L ∧ r%24=7 := by
  have pm := pure_member pr bal pp (by omega) (dvd_mul_right p _)
  exact clean_child_mem pr no3 bal pm r13

theorem clean_binary_odd {F k : ℕ} {L : Finset ℕ}
    (pr : ∀q∈L,q.Prime ∧ 2<q) (no3 : 3∉L)
    (bal : F*(∏q∈L,(q+1))=2^k*(∏q∈L,q)) :
    ∀q∈L, Odd ((q+1).factorization 2) := by
  intro q qm
  have clean := clean_residues pr no3 bal
  have qmod := clean q qm
  let h := (q+1).factorization 2
  let y := ordCompl[2] (q+1)
  have yp : 0<y := Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)
  have yd : y∣q+1 := Nat.ordCompl_dvd _ _
  have yt : ¬2∣y := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
  have dec : 2^h*y=q+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have mody : y % 3=1 := by
    by_contra n
    obtain ⟨r,rp,rd,rr⟩ := factor_not_one yp.ne' (by decide : 1<3) n
    have rmember := pure_member pr bal rp (fun e=>yt (e ▸ rd))
      (dvd_mul_of_dvd_right ((rd.trans yd).trans (dvd_prod_of_mem (fun x:ℕ=>x+1) qm)) _)
    have := clean r rmember
    omega
  change Odd h
  rcases Nat.even_or_odd h with even|odd
  · obtain ⟨a,hh⟩ := even
    have power : 2^h ≡ 1 [MOD 3] := by
      rw [show h=2*a by omega,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow a
    have val : 2^h*y ≡ 1 [MOD 3] := by simpa only [one_mul] using power.mul (show y≡1 [MOD 3] from mody)
    rw [dec] at val
    change (q+1)%3=1%3 at val
    omega
  · exact odd

end ResidueFlow

namespace DyadicBounds
open Finset

theorem prime_index_sum (E : Finset ℕ) (prime : ∀r∈E,r.Prime) (nonempty : E.Nonempty) :
    E.card^2+1 ≤ ∑r∈E,r := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    let m := E.max' nonempty
    have mem : m∈E := E.max'_mem nonempty
    have pm := prime m mem
    have ct : E.card≤(m+1)/2 := by
      have inj : E.card ≤ (range ((m+1)/2)).card := by
        apply card_le_card_of_injOn (fun q=> (q-1)/2)
        · intro q hq
          have qq := prime q hq
          have up : q ≤ m := E.le_max' q hq
          have q2 := qq.two_le
          have m2 := pm.two_le
          apply mem_range.mpr
          dsimp
          by_cases mt : m=2
          · omega
          · have modm := Nat.odd_iff.mp (pm.odd_of_ne_two mt)
            omega
        · intro q hq r hr same
          have qp := prime q hq
          have rp := prime r hr
          have q2:=qp.two_le
          have r2:=rp.two_le
          have oq : q=2 ∨ q%2=1 := em' (q=2) |>.elim (fun h=>Or.inr (Nat.odd_iff.mp (qp.odd_of_ne_two h))) Or.inl
          have orr : r=2 ∨ r%2=1 := em' (r=2) |>.elim (fun h=>Or.inr (Nat.odd_iff.mp (rp.odd_of_ne_two h))) Or.inl
          dsimp at same
          omega
      simpa only [card_range] using inj
    have sum := Finset.sum_erase_add E (fun r:ℕ=>r) mem
    have card := card_erase_add_one mem
    by_cases ne : (E.erase m).Nonempty
    · have lower := ih (E.erase m) (erase_ssubset mem) (fun r h=>prime r (mem_of_mem_erase h)) ne
      have mx : 2*(E.erase m).card+1≤ m := by omega
      rw [←card,←sum]
      nlinarith only [lower,mx]
    · have emp := Finset.not_nonempty_iff_eq_empty.mp ne
      rw [emp,card_empty] at card
      rw [emp,sum_empty] at sum
      have := pm.two_le
      have single : E.card=1 := by omega
      rw [single]
      norm_num
      omega

theorem endpoint_budget {s j d : ℕ} {P E : Finset ℕ} (od : Odd d)
    (pr : ∀p∈P,p.Prime ∧ 2<p)
    (eq : (2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p))
    (marked : ∀k∈E,k.Prime ∧ 2^k-1∈P) (ne : E.Nonempty) :
    E.card^2+1+(P.filter (fun p=>p%24=13)).card≤j := by
  classical
  let F:= 2*(2^s)*(2^s)+2*(2^s)+1
  let bits := fun p:ℕ=>(p+1).factorization 2
  let M := E.image (fun k : ℕ=>2^k-1)
  let R := P.filter (fun p=>p%24=13)
  have subM : M⊆P := by
    intro z hz
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hz
    exact (marked k hk).2
  have subR : R⊆P := filter_subset ..
  have valE : ∀ k∈E,bits (2^k-1)=k := by
    intro k _
    have pw:=Nat.two_pow_pos k
    have rew : 2^k-1+1=2^k := by omega
    simp only [bits,rew,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  have dis : Disjoint M R := by
    apply disjoint_left.mpr
    intro z hz hR
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hz
    have k2:2≤k := (marked k hk).1.two_le
    have dv : 4∣2^k := (show 2^2∣2^k from pow_dvd_pow 2 k2)
    have res := (mem_filter.mp hR).2
    have pw := Nat.two_pow_pos k
    omega
  have imageSum : (∑z∈M,bits z)=∑k∈E,k := by
    rw [show M=E.image (fun k : ℕ=>2^k-1) from rfl,sum_image]
    · exact sum_congr rfl valE
    · intro k _ l _ h
      dsimp at h
      have p1:=Nat.two_pow_pos k
      have p2:=Nat.two_pow_pos l
      exact Nat.pow_right_injective (by decide : 2≤2) (show 2^k=2^l by omega)
  have valR : R.card≤∑p∈R,bits p := by
    calc
      R.card = ∑_∈R, (1:ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        have res := (mem_filter.mp hq).2
        have two : 2∣q+1 := by omega
        exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) two
  have total : (∑p∈P,bits p)=j := by
    have h := congrArg (fun u:ℕ=>u.factorization 2) eq
    have yp : 0<∏p∈P,(p+1):=prod_pos (by intros;omega)
    have xp : 0<∏p∈P,p:=prod_pos (fun p hp=>(pr p hp).1.pos)
    have dp := od.pos
    have d2 : ¬2∣d := by obtain ⟨u,hu⟩:=od;omega
    have noF : ¬2∣F := by
      have hf : F=2*(2^s*2^s+2^s)+1 := by dsimp [F];ring
      rw [hf];omega
    have xzero : (∏p∈P,p).factorization 2=0 := by
      rw [Nat.factorization_prod_apply (fun p h=>(pr p h).1.ne_zero)]
      apply sum_eq_zero
      intro p hp
      have two : ¬ 2∣p := by
        intro td
        have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p hp).1).mp td
        have := (pr p hp).2
        omega
      exact Nat.factorization_eq_zero_of_not_dvd two
    change (F*(∏p∈P,(p+1))).factorization 2=((2^j*d)*(∏p∈P,p)).factorization 2 at h
    rw [Nat.factorization_mul (by dsimp [F];positivity) yp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd noF,zero_add,
      Nat.factorization_mul (Nat.mul_pos (Nat.two_pow_pos j) dp).ne' xp.ne',Finsupp.add_apply,xzero,add_zero,
      Nat.factorization_mul (Nat.two_pow_pos j).ne' dp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd d2,add_zero,Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_prod_apply (fun p _=>Nat.succ_ne_zero p)] at h
    exact h
  have count := prime_index_sum E (fun k hk=>(marked k hk).1) ne
  have bound : (∑p∈M∪R,bits p)≤∑p∈P,bits p :=
    sum_le_sum_of_subset_of_nonneg (union_subset subM subR) (fun _ _ _=>Nat.zero_le _)
  rw [sum_union dis,imageSum,total] at bound
  change E.card^2+1+R.card≤j
  omega

end DyadicBounds

namespace DyadicBounds
open Finset

theorem dyadic_endpoint {p k : ℕ} {L : Finset ℕ} (pp:p.Prime) (p2:p≠2)
    (pr : ∀q∈L,q.Prime ∧ 2<q)
    (eq : p*(∏q∈L,(q+1))=2^k*(∏q∈L,q)) :
    ∃e:ℕ, e.Prime ∧ 2^e-1∈L := by
  have pm := UpperFlow.root_mem pp p2 pr eq
  let q := L.min' ⟨p,pm⟩
  have qm : q∈L := L.min'_mem _
  obtain ⟨qp,q2⟩ := pr q qm
  have clean {r : ℕ} (rp:r.Prime) (dv:r∣q+1) : r=2 := by
    by_contra nr
    have d : r∣2^k*(∏z∈L,z) :=
      eq ▸ dvd_mul_of_dvd_right (dv.trans (dvd_prod_of_mem (fun z:ℕ=>z+1) qm)) _
    have dr : r∣∏z∈L,z := (rp.dvd_mul.mp d).resolve_left (fun w=>
      nr ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow w)))
    obtain ⟨z,zm,rz⟩:= (rp.prime.dvd_finsetProd_iff _).mp dr
    have rm : r∈L := (Nat.prime_dvd_prime_iff_eq rp (pr z zm).1).mp rz ▸ zm
    have low : q≤r := L.min'_le r rm
    have r2 := rp.two_le
    obtain ⟨m,hm⟩:=dv
    have m2 : 2≤ m := by
      obtain ⟨u,hu⟩:=qp.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩:=rp.odd_of_ne_two nr
      by_contra! small
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp only [mul_zero,mul_one] at hm <;> omega
    have sz := Nat.mul_le_mul_left r m2
    omega
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) clean
  obtain ⟨e,he⟩ : ∃e:ℕ,q+1=2^e := ⟨_,pure⟩
  have hit : 2^e-1=q := by omega
  exact ⟨e,Nat.Prime.of_mersenne (show (mersenne e).Prime by simpa only [mersenne,hit] using qp),by simpa only [hit] using qm⟩

theorem count_rank {s d j : ℕ} {P : Finset ℕ} (gd : 4*(d+1)≤2^s) (d1:1<d) (od:Odd d)
    (pr : ∀p∈P,p.Prime ∧ 2<p)
    (cap : (∏p∈P,(p+1))<2*(∏p∈P,p))
    (eq : (2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p)) :
    let h := (2*(2^s)*(2^s)+2*(2^s)+1).primeFactorsList.countP (fun p=>decide (p%24=13))
      -d.primeFactorsList.length
    0<h → h*(h+1)+d.log2≤2*s := by
  classical
  let F := 2*(2^s)*(2^s)+2*(2^s)+1
  let f := fun p : ℕ => (p+1).factorization 2
  let E := (P.image f).filter (fun k : ℕ=>k.Prime ∧ 2^k-1∈P)
  let B := E.image (fun k:ℕ=>2^k-1)
  let R := P.filter (fun p=>p%24=13)
  let w := fun p : ℕ => decide (p%24=13)
  let c:=F.primeFactorsList.countP w
  let a:=d.primeFactorsList.length
  change 0<c-a → (c-a)*(c-a+1)+d.log2≤2*s
  intro pos
  have fp : 0<F := by dsimp [F];positivity
  have cost : d.primeFactorsList.countP (fun p=>decide (p≠2))≤a := List.countP_le_length
  have mR : c≤a+R.card := by
    apply (UpperFlow.allocate_seed (B:=R) fp od.pos pr eq _).trans (Nat.add_le_add_right cost _)
    intro p pm h13 L sub k leq
    have marked :=  UpperFlow.root_mem (Nat.prime_of_mem_primeFactors pm) (by omega) (fun q h=>pr q (sub h)) leq
    exact ⟨p,marked,mem_filter.mpr ⟨sub marked,h13⟩⟩
  have mE : c≤a+E.card := by
    have build : ∀p∈F.primeFactors,p%24=13 → ∀ L⊆P,∀ k : ℕ,
        p*(∏q∈L,(q+1))=2^k*(∏q∈L,q) → ∃u∈L,u∈B := by
      intro p pm h13 L sub k leq
      obtain ⟨e,ep,em⟩ := dyadic_endpoint (Nat.prime_of_mem_primeFactors pm) (by omega) (fun q h=>pr q (sub h)) leq
      have e2:=Nat.two_pow_pos e
      have key : f (2^e-1)=e := by
        simp only [f,show 2^e-1+1=2^e by omega,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
      have index : e∈E := mem_filter.mpr ⟨mem_image.mpr ⟨_,sub em,key⟩,ep,sub em⟩
      exact ⟨_,em,mem_image_of_mem _ index⟩
    have lower:=UpperFlow.allocate_seed fp od.pos pr eq build
    exact lower.trans (Nat.add_le_add cost (card_image_le : B.card≤E.card))
  have ne : E.Nonempty := Finset.card_pos.mp (by omega)
  have budget := endpoint_budget od pr eq (fun k (h:k∈E)=>(mem_filter.mp h).2) ne
  change E.card^2+1+R.card≤j at budget
  have sizes : (c-a)^2≤E.card^2 := Nat.pow_le_pow_left (by omega) 2
  have eform := upper_phase gd d1 od pr cap eq
  nlinarith only [budget,eform,sizes,show c-a≤R.card by omega]

end DyadicBounds

namespace DyadicBounds
open Finset

private theorem price_floor (w:ℕ→Bool) (l:List ℕ)
    (good:∀p∈l, 0<p ∧ (w p=true → 5≤p)) : 5^(l.countP w)≤l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have pt := good p (by simp)
    have tail := ih (fun q h=>good q (List.mem_cons_of_mem _ h))
    by_cases paid : w p=true
    · simpa only [List.countP_cons,paid,if_true,pow_succ,List.prod_cons,mul_comm] using Nat.mul_le_mul (pt.2 paid) tail
    · simp only [List.countP_cons,paid,List.prod_cons]
      exact tail.trans (Nat.le_mul_of_pos_left _ pt.1)

private theorem three_charge (k:ℕ) (kp:0<k) (w:ℕ→Bool) (w2:w 2=false) :
    (1+3^(4*k)).primeFactorsList.countP w≤3*k := by
  let n:ℕ:=1+3^(4*k)
  have nz : n≠0 := by change 1+3^(4*k)≠0; positivity
  have d3 : 3∣3^(4*k) := dvd_pow_self _ (by omega : 4*k≠0)
  have no3 : ¬3∣n := by dsimp [n];omega
  have lo:= price_floor w n.primeFactorsList (fun p h=>by
    have pp:=Nat.prime_of_mem_primeFactorsList h
    have dp:=Nat.dvd_of_mem_primeFactorsList h
    refine ⟨pp.pos,?_⟩
    intro yes
    by_contra! tiny
    have p2:=pp.two_le
    interval_cases p <;> norm_num at pp <;> simp_all)
  rw [Nat.prod_primeFactorsList nz] at lo
  have sz := Nat.pow_lt_pow_left (by decide : 3^4<5^3) kp.ne'
  rw [←pow_mul,←pow_mul] at sz
  have hi : n ≤ 5^(3*k) := by dsimp [n];omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<5)).mp (lo.trans hi)

private theorem core_split {u k:ℕ} (up:0<u) (kp:0<k) (avoid:¬3∣u) :
    (∏p∈(3^(4*k)*u^2).primeFactors, (1+p^(3^(4*k)*u^2).factorization p)) =
      (1+3^(4*k))*(∏p∈(u^2).primeFactors,(1+p^(u^2).factorization p)) := by
  have pn : ∀p∈(u^2).primeFactors, p≠3 := by
    intro p h eq
    subst p
    exact avoid (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h))
  have fac : ∀p, (3^(4*k)*u^2).factorization p =
      (if p=3 then 4*k else 0)+(u^2).factorization p := by
    intro p
    rw [Nat.factorization_mul (by positivity : (3:ℕ)^(4*k)≠0) (by positivity : u^2≠0),Finsupp.add_apply,
      Nat.prime_three.factorization_pow,Finsupp.single_apply]
    by_cases h : p=3
    · subst p; rfl
    · simp only [if_neg h,if_neg (Ne.symm h)]
  have three : (u^2).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d=>avoid (Nat.prime_three.dvd_of_dvd_pow d))
  rw [Nat.primeFactors_mul (by positivity) (by positivity),Nat.primeFactors_prime_pow (by omega) Nat.prime_three,
    singleton_union,prod_insert (fun h=>pn _ h rfl)]
  congr 1
  · rw [fac,if_pos rfl,three,add_zero]
  · apply prod_congr rfl
    intro p h
    rw [fac,if_neg (pn p h),zero_add]

theorem embed (d:ℕ) (odd:Odd d) (_d1:1<d) :
    ∃c:ℕ, Odd c ∧ (∀p∈c.primeFactors,2≤c.factorization p) ∧
      ((∏p∈c.primeFactors,(1+p^c.factorization p))).primeFactorsList.countP
        (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) ≤
      c.primeFactorsList.countP (fun q=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) ∧
      (∀p:ℕ,p.Prime → p≠5 → c≠p^2) ∧ d<c ∧ d∣c := by
  classical
  let u:=ordCompl[3] d
  let v:=d.factorization 3
  let W:=∏p∈(u^2).primeFactors,(1+p^(u^2).factorization p)
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  let k:=v+W.primeFactorsList.length+1
  let c:=3^(4*k)*u^2
  have kp : 0<k := by dsimp [k];omega
  have dec : 3^v*u=d := Nat.ordProj_mul_ordCompl_eq_self d 3
  have up : 0<u := Nat.ordCompl_pos 3 odd.pos.ne'
  have clean : ¬3∣u := Nat.not_dvd_ordCompl Nat.prime_three odd.pos.ne'
  have uodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    exact fun ev=>Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp ev).trans (Nat.ordCompl_dvd _ _)))
  have sq : c=(3^(2*k)*u)^2 := by
    dsimp only [c]
    rw [mul_pow,←pow_mul,show 2*k*2=4*k by omega]
  have powerful (p:ℕ) (h:p∈c.primeFactors) : 2≤c.factorization p := by
    have pos:0<c.factorization p := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd
      (by dsimp [c];positivity) (Nat.dvd_of_mem_primeFactors h)
    rw [sq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at pos ⊢
    omega
  have at3 : c.factorization 3=4*k := by
    have nc : ¬3∣u^2 := fun h=>clean (Nat.prime_three.dvd_of_dvd_pow h)
    change (3^(4*k)*u^2).factorization 3=4*k
    rw [Nat.factorization_mul (by positivity : (3:ℕ)^(4*k)≠0) (by positivity : u^2≠0),Finsupp.add_apply,
      Nat.prime_three.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd nc,add_zero]
  refine ⟨c,(show Odd (3:ℕ) by decide).pow.mul uodd.pow,powerful,?_,?_,?_,?_⟩
  · change ((∏p∈c.primeFactors,(1+p^c.factorization p))).primeFactorsList.countP w≤c.primeFactorsList.countP w
    have small := three_charge k kp w (by decide)
    have wp : 0<W := prod_pos (fun p _=>by omega)
    have count : W.primeFactorsList.countP w≤W.primeFactorsList.length := List.countP_le_length
    have eq:=core_split up kp clean
    change (∏p∈c.primeFactors,(1+p^c.factorization p))=(1+3^(4*k))*W at eq
    rw [eq,LeafArithmetic.weight_mul w (by positivity) wp.ne']
    change _≤(3^(4*k)*u^2).primeFactorsList.countP w
    rw [LeafArithmetic.weight_mul w (by positivity) (by positivity),LeafArithmetic.weight_pow w (by decide : (3:ℕ)≠0)]
    have w3 : (3:ℕ).primeFactorsList.countP w=1 := by
      rw [Nat.primeFactorsList_prime Nat.prime_three]; decide
    rw [w3,mul_one]
    have enough : W.primeFactorsList.length≤k := by dsimp [k];omega
    omega
  · intro p pp _ e
    have force : 3∣c := (dvd_pow_self 3 (by omega : 4*k≠0)).trans (dvd_mul_right ..)
    rw [e] at force
    have p3:3=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow force)
    subst p
    rw [e,Nat.prime_three.factorization_pow,Finsupp.single_eq_same] at at3
    omega
  · have vlt : v<4*k := by dsimp [k];omega
    have h:=(Nat.pow_lt_pow_iff_right (by decide : 1<3)).mpr vlt
    have ucap : u≤u^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right u up
    rw [←dec]
    exact (Nat.mul_lt_mul_of_pos_right h up).trans_le (Nat.mul_le_mul_left _ ucap)
  · rw [←dec]
    exact Nat.mul_dvd_mul (pow_dvd_pow 3 (by dsimp [k];omega : v≤4*k)) (dvd_pow_self _ (by decide : 2≠0))

end DyadicBounds

namespace DyadicBounds
open Finset

theorem drop_core (orig : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H2)
    (d:ℕ) (od:Odd d) (d1:1<d) :
    ∃K:ℕ,∀s j:ℕ,∀P:Finset ℕ, (∀p∈P,p.Prime ∧ 2<p) →
      (∏p∈P,(p+1))<2*(∏p∈P,p) →
      (2*(2^s)*(2^s)+2*(2^s)+1)*(∏p∈P,(p+1))=(2^j*d)*(∏p∈P,p) →
      (2*(2^s)*(2^s)+2*(2^s)+1).primeFactorsList.countP (fun p=>decide (p%24=13)) ≤ K := by
  obtain ⟨c,oc,pow,charge,avoid,dc,div⟩:=embed d od d1
  obtain ⟨K, bound⟩:=orig c oc pow charge avoid
  let N:=max 28 (4*(c+1))
  let cost:=fun s:ℕ=>(2*(2^s)*(2^s)+2*(2^s)+1).primeFactorsList.length
  refine ⟨K+∑s∈range N,cost s,?_⟩
  intro s j P pr cap eq
  by_cases small : s<N
  · have cl : (2*(2^s)*(2^s)+2*(2^s)+1).primeFactorsList.countP
        (fun p=>decide (p%24=13))≤cost s := List.countP_le_length
    have tall := Finset.single_le_sum (f:=cost) (fun t _=>Nat.zero_le _) (Finset.mem_range.mpr small)
    omega
  · have ns : N ≤ s := Nat.le_of_not_gt small
    have si : 28 ≤ s := (le_max_left ..).trans ns
    have cb : 4*(c+1)≤2^s := ((le_max_right ..).trans ns).trans (Nat.lt_two_pow_self.le)
    exact (bound s j d P si cb od d1 dc div pr cap eq).trans (Nat.le_add_right ..)


end DyadicBounds

open Finset
open scoped Classical
noncomputable section

/-- Mersenne successors. -/
def H1 : Prop := ∀ d:ℕ, Odd d → 1 < d → ∃ K:ℕ, ∀ s:ℕ, 4*(d+1) ≤ 2^s →
    let U := 2*(2^s)*(2^s)+2*(2^s)+1
    let support := (fun (F d : ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
          let q := F-i
          if q.Prime ∧ 2 < q ∧ d.factorization q < (F*(∏ v ∈ T,(v+1))).factorization q
          then insert q T else T) F)
    let P := support U d
    Nat.gcd U (2*s+1) ∣ d →
      U*(∏ q ∈ P,(q+1)) = (2^(2*s+1-d.log2)*d)*(∏ q ∈ P,q) →
      let eligible := fun p : ℕ =>
        let m := (p+1)/2
        let L := support p 1
        p%24 = 13 ∧ p ∈ L ∧ (∀ q ∈ L, max d 13 < q ∧ (q%24 = 1 ∨ q%24 = 7 ∨ q%24 = 13) ∧ Odd ((q+1).factorization 2)) ∧
          ordCompl[2] (p*(∏ q ∈ L,(q+1))) = (∏ q ∈ L,q) ∧ Squarefree m ∧
          m%12 = 7 ∧ m.primeFactors ⊆ L.erase p ∧ (∃ r ∈ m.primeFactors, r ∈ L ∧ r%24 = 7) ∧
          ¬p ∣ 2*s+1 ∧ ¬p^2 ∣ 2^(p-1)-1
      (U.primeFactors.filter (fun p : ℕ =>
          let m := (p+1)/2
          eligible p ∧ (m.Prime ∧ (m+1).log2.Prime ∧ m+1 = 2^(m+1).log2 ∧ 5 ≤ (m+1).log2 ∧ (m+1).log2+2 ≤ Nat.gcd (2*s+1) (2^((m+1).log2-1)-1)))).card ≤ K

/-- Prime successors with an odd successor of their own. -/
def H2 : Prop := ∀ d:ℕ, Odd d → 1 < d → ∃ K:ℕ, ∀ s:ℕ, 4*(d+1) ≤ 2^s →
    let U := 2*(2^s)*(2^s)+2*(2^s)+1
    let support := (fun (F d : ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
          let q := F-i
          if q.Prime ∧ 2 < q ∧ d.factorization q < (F*(∏ v ∈ T,(v+1))).factorization q
          then insert q T else T) F)
    let P := support U d
    Nat.gcd U (2*s+1) ∣ d →
      U*(∏ q ∈ P,(q+1)) = (2^(2*s+1-d.log2)*d)*(∏ q ∈ P,q) →
      let eligible := fun p : ℕ =>
        let m := (p+1)/2
        let L := support p 1
        p%24 = 13 ∧ p ∈ L ∧ (∀ q ∈ L, max d 13 < q ∧ (q%24 = 1 ∨ q%24 = 7 ∨ q%24 = 13) ∧ Odd ((q+1).factorization 2)) ∧
          ordCompl[2] (p*(∏ q ∈ L,(q+1))) = (∏ q ∈ L,q) ∧ Squarefree m ∧
          m%12 = 7 ∧ m.primeFactors ⊆ L.erase p ∧ (∃ r ∈ m.primeFactors, r ∈ L ∧ r%24 = 7) ∧
          ¬p ∣ 2*s+1 ∧ ¬p^2 ∣ 2^(p-1)-1
      (U.primeFactors.filter (fun p : ℕ =>
          let m := (p+1)/2
          let L := support p 1
          eligible p ∧ (m.Prime ∧ ¬((m+1).log2.Prime ∧ m+1 = 2^(m+1).log2) ∧
            ∃ r ∈ (L.erase p).erase m, r.Prime ∧ 2 < r ∧ r ∣ m+1))).card ≤ K

/-- Composite squarefree successors with at least two distinct prime factors. -/
def H3 : Prop := ∀ d:ℕ, Odd d → 1 < d → ∃ K:ℕ, ∀ s:ℕ, 4*(d+1) ≤ 2^s →
    let U := 2*(2^s)*(2^s)+2*(2^s)+1
    let support := (fun (F d : ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
          let q := F-i
          if q.Prime ∧ 2 < q ∧ d.factorization q < (F*(∏ v ∈ T,(v+1))).factorization q
          then insert q T else T) F)
    let P := support U d
    Nat.gcd U (2*s+1) ∣ d →
      U*(∏ q ∈ P,(q+1)) = (2^(2*s+1-d.log2)*d)*(∏ q ∈ P,q) →
      let eligible := fun p : ℕ =>
        let m := (p+1)/2
        let L := support p 1
        p%24 = 13 ∧ p ∈ L ∧ (∀ q ∈ L, max d 13 < q ∧ (q%24 = 1 ∨ q%24 = 7 ∨ q%24 = 13) ∧ Odd ((q+1).factorization 2)) ∧
          ordCompl[2] (p*(∏ q ∈ L,(q+1))) = (∏ q ∈ L,q) ∧ Squarefree m ∧
          m%12 = 7 ∧ m.primeFactors ⊆ L.erase p ∧ (∃ r ∈ m.primeFactors, r ∈ L ∧ r%24 = 7) ∧
          ¬p ∣ 2*s+1 ∧ ¬p^2 ∣ 2^(p-1)-1
      (U.primeFactors.filter (fun p : ℕ =>
          let m := (p+1)/2
          eligible p ∧ (¬m.Prime ∧ 2 ≤ m.primeFactors.card))).card ≤ K

theorem counted_for_divisor (h1 : H1) (h2 : H2) (h3 : H3) (d : ℕ)
    (od : Odd d) (hd : 1 < d) : ∃ K : ℕ, ∀ (s j : ℕ) (P : Finset ℕ),
    4*(d+1) ≤ 2^s → (∀ p ∈ P, p.Prime ∧ 2 < p) →
    (∏ p∈P,(p+1))<2*(∏ p∈P,p) →
    (2*(2^s)*(2^s)+2*(2^s)+1)*(∏ p∈P,(p+1))=(2^j*d)*(∏ p∈P,p) →
    (2*(2^s)*(2^s)+2*(2^s)+1).primeFactorsList.countP (fun p=>decide (p%24=13))≤K := by
  obtain ⟨K1,h1⟩:=h1 d od hd
  obtain ⟨K2,h2⟩:=h2 d od hd
  obtain ⟨K3,h3⟩:=h3 d od hd
  let w := fun p : ℕ => decide (p≠2)
  refine ⟨d.primeFactorsList.countP w+((range (max d 13+1)).filter Nat.Prime).card+K1+K2+K3,?_⟩
  intro s j P gap pr cap eq
  let U : ℕ := 2*(2^s)*(2^s)+2*(2^s)+1
  let support := (fun (F d : ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun i T =>
      let q := F-i
      if q.Prime ∧ 2<q ∧ d.factorization q < (F*(∏ v∈T,(v+1))).factorization q
      then insert q T else T) F)
  let eligible := fun p : ℕ =>
      let m := (p+1)/2
      let L := support p 1
      p%24=13 ∧ p∈L ∧ (∀ q∈L, max d 13 < q ∧ (q%24=1 ∨ q%24=7 ∨ q%24=13) ∧ Odd ((q+1).factorization 2)) ∧
        ordCompl[2] (p*(∏ q∈L,(q+1))) = (∏ q∈L,q) ∧ Squarefree m ∧
        m%12=7 ∧ m.primeFactors ⊆ L.erase p ∧ (∃ r∈m.primeFactors, r∈L ∧ r%24=7) ∧
        ¬p∣2*s+1 ∧ ¬p^2∣2^(p-1)-1
  let B1 := U.primeFactors.filter (fun p : ℕ =>
      let m := (p+1)/2
      eligible p ∧ (m.Prime ∧ (m+1).log2.Prime ∧ m+1=2^(m+1).log2 ∧ 5 ≤ (m+1).log2 ∧ (m+1).log2+2 ≤ Nat.gcd (2*s+1) (2^((m+1).log2-1)-1)))
  let B2 := U.primeFactors.filter (fun p : ℕ =>
      let m := (p+1)/2
      let L := support p 1
      eligible p ∧ (m.Prime ∧ ¬((m+1).log2.Prime ∧ m+1=2^(m+1).log2) ∧
        ∃ r∈(L.erase p).erase m, r.Prime ∧ 2<r ∧ r∣m+1))
  let B3 := U.primeFactors.filter (fun p : ℕ =>
      let m := (p+1)/2
      eligible p ∧ (¬m.Prime ∧ 2 ≤ m.primeFactors.card))
  let A := (range (max d 13+1)).filter Nat.Prime
  let B := A ∪ (B1 ∪ (B2 ∪ B3))
  have up : 0<U := Nat.succ_pos _
  have dp : 0<d := by omega
  have test := (UpperFlow.finite_test (s:=s) (d:=d) (by omega) hd od).mp ⟨j,P,pr,cap,eq⟩
  have hb1 : B1.card≤K1 := h1 s gap test.1 test.2
  have hb2 : B2.card≤K2 := h2 s gap test.1 test.2
  have hb3 : B3.card≤K3 := h3 s gap test.1 test.2
  have alloc := UpperFlow.allocate_seed (B:=B) up dp pr eq (by
    intro p pf res L sub k leq
    have pp := Nat.prime_of_mem_primeFactors pf
    have lp := fun q (hq:q∈L) => pr q (sub hq)
    have pm := UpperFlow.root_mem pp (by omega) lp leq
    by_cases low : ∃ q∈L,q ≤ max d 13
    · obtain ⟨q,hq,small⟩ := low
      exact ⟨q,hq,mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),(lp q hq).1⟩)⟩
    · have large (q) (qm:q∈L) : max d 13 < q := by
        by_contra! small
        exact low ⟨q,qm,small⟩
      have no3 : 3∉L := by
        intro h
        have l := large 3 h
        obtain ⟨a,ha⟩ := od
        omega
      have residues := ResidueFlow.clean_residues lp no3 leq
      have id : support p 1 = L := UpperFlow.recover_support (d:=1) (j:=k) pp.pos (by decide) lp (by simpa using leq)
      obtain ⟨sq,modulo,inside,primeCase,compositeCase⟩ := UpperFlow.pure_children pp res lp leq
      have noIndex : ¬p∣2*s+1 := by
        intro h
        have gd : p∣d := (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors pf) h).trans test.1
        have := Nat.le_of_dvd dp gd
        have := large p pm
        omega
      have commonProof : eligible p := by
        dsimp only [eligible]
        rw [id]
        exact ⟨res,pm,fun q h=>⟨large q h,residues q h,ResidueFlow.clean_binary_odd lp no3 leq q h⟩,UpperFlow.pure_odd_test lp leq,
          sq,modulo,inside,ResidueFlow.clean_child pp res lp no3 leq,noIndex,
          UpperOrder.regular_root dp (fun q h => (pr q h).1) pp (Nat.dvd_of_mem_primeFactors pf)
            (fun h => (not_le_of_gt ((le_max_left d 13).trans_lt (large p pm))) (Nat.le_of_dvd dp h)) eq⟩
      refine ⟨p,pm,mem_union_right _ ?_⟩
      let m:=(p+1)/2
      by_cases p1 : m.Prime
      · by_cases fast : ∃ e:ℕ, e.Prime ∧ m+1=2^e
        · obtain ⟨e,ep,ee⟩:=fast
          have form : p+3=2^(e+1) := by
            have v : 2*m=p+1 := by dsimp [m]; omega
            rw [pow_succ,←ee]
            omega
          have pgt : 13<p := (le_max_right d 13).trans_lt (large p pm)
          have ge : 5 ≤ e := by
            by_contra! sm
            interval_cases e <;> norm_num at form ep <;> omega
          have idx : (m+1).log2=e := by rw [ee,Nat.log2_two_pow]
          apply mem_union_left
          apply mem_filter.mpr
          refine ⟨pf,commonProof,p1,?_,?_,?_,?_⟩
          · change (m+1).log2.Prime
            rwa [idx]
          · change m+1=2^(m+1).log2
            rwa [idx]
          · change 5 ≤ (m+1).log2
            rwa [idx]
          change (m+1).log2+2 ≤ Nat.gcd (2*s+1) (2^((m+1).log2-1)-1)
          rw [idx]
          exact UpperOrder.mersenne_successor pp (Nat.dvd_of_mem_primeFactors pf)
            (ep.odd_of_ne_two (by omega)) ge form
        · apply mem_union_right
          apply mem_union_left
          apply mem_filter.mpr
          refine ⟨pf,commonProof,p1,(fun h=>fast ⟨_,h.1,h.2⟩),?_⟩
          rw [id]
          exact (primeCase p1).resolve_left fast
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
          ⟨pf,commonProof,p1,compositeCase p1⟩)))
  have one:=Finset.card_union_le A (B1∪(B2∪B3))
  have two:=Finset.card_union_le B1 (B2∪B3)
  have three:=Finset.card_union_le B2 B3
  change U.primeFactorsList.countP (fun q=>decide (q%24=13)) ≤ d.primeFactorsList.countP w+(A∪(B1∪(B2∪B3))).card at alloc
  change U.primeFactorsList.countP (fun q=>decide (q%24=13)) ≤ d.primeFactorsList.countP w+A.card+K1+K2+K3
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H2 := by
  intro h1 h2 h3 c _ _ _ _
  let bound (d:ℕ) := if ok : Odd d ∧ 1<d then
    (counted_for_divisor h1 h2 h3 d ok.1 ok.2).choose else 0
  refine ⟨(range (c+1)).sup bound,?_⟩
  intro s j d P _ gap od hd dc _ pr cap eq
  have ok : Odd d ∧ 1<d := ⟨od,hd⟩
  have upper := (counted_for_divisor h1 h2 h3 d ok.1 ok.2).choose_spec s j P (by omega) pr cap eq
  apply upper.trans
  have e : bound d = (counted_for_divisor h1 h2 h3 d ok.1 ok.2).choose := by simp [bound,ok]
  rw [←e]
  exact Finset.le_sup (f:=bound) (mem_range.mpr (by omega))

end

open Finset
open scoped Classical

theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H2) :
    H1 ∧ H2 ∧ H3 := by
  repeat' constructor
  all_goals
    intro d od hd
    obtain ⟨K,hK⟩ := DyadicBounds.drop_core parent d od hd
    refine ⟨K,?_⟩
    intro s gap U support trial hg test eligible
    have existsActual := (UpperFlow.finite_test (s:=s) (d:=d) gap hd od).mpr ⟨hg,test⟩
    obtain ⟨j,P,pr,cap,bal⟩ := existsActual
    apply le_trans _ (hK s j P pr cap bal)
    apply UpperFlow.distinct_count
    intro p hp
    exact ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1.1⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H2_R1

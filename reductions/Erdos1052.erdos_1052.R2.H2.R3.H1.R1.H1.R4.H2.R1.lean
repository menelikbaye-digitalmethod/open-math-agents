import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4

/-!
Fix the odd powerful core c and vary the exponent a and the simple support S
in the exact unitary-perfect balance. Consider one admissible order 2d.
After discarding at most Omega(c)+2(B+1) roots, the remaining roots have
a joint payout with no odd factor. Every vertex used in this payout exceeds
B and has (B+1)*v2(q+1) < d+1, for any cutoff B the prover chooses for c.
The threshold depends on the half-order even for a large odd multiple a of d.

To prove this, isolate the product Q of the order class from the full seed.
Its support has abundancy below two, so its entire dyadic shift budget is at
most ceil(log2 Q), which is at most d+1. A second, disjoint allocation
removes the roots meeting small vertices, expensive shifts or an odd core
payment. The two remaining estimates concern orders that are powers of two,
and orders that have an odd factor. Each is necessary as well as jointly
sufficient. The separate square packing bound uses distinct prime exponents
of the Mersenne terminals and gives (card R minus Omega(c))^2 <= d.

The parent SeedBudget estimate counts terminal costs against a+1 and its
SeedFiber factorial estimate uses d. We isolate the dyadic budget at d.
The product formula is due to Subbarao and Warren. The source partition is
adapted from drdedge's merged LeafArithmetic.partition_source.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4_H2_R1
open Finset ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/- Descending allocation is due to drdedge's merged LeafArithmetic.partition_source.
The required parent imports a different branch of the reduction tree. -/
theorem split_two_sources (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 2<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

theorem cap_subset {S L : Finset ℕ} (sub : L ⊆ S)
    (cap : (∏ p ∈ S, (p+1)) < 2*(∏ p ∈ S, p)) :
    (∏ p ∈ L, (p+1)) < 2*(∏ p ∈ L, p) := by
  classical
  let R := S \ L
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun _ hl hr => (mem_sdiff.mp hr).2 hl)
  have union : L∪R=S := union_sdiff_of_subset sub
  have inc : (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := prod_le_prod' fun _ _ => by omega
  rw [← union,prod_union dis,prod_union dis] at cap
  have less := (Nat.mul_le_mul_left (∏ p ∈ L, (p+1)) inc).trans_lt cap
  rw [← Nat.mul_assoc 2] at less
  exact Nat.lt_of_mul_lt_mul_right less


/-- Discard a source prime precisely when its part of the payout has an odd
divisor or its disjoint part of the support contains a forbidden vertex. -/
theorem clean_packet (R U Z : Finset ℕ) {M : ℕ} (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p)
    (bal : (∏ p∈R,p)*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    ∃ G ⊆ R, ∃ T ⊆ U, Disjoint T Z ∧ ∃ k : ℕ,
      (∏ p∈G,p)*(∏ p∈T,(p+1))=2^k*(∏ p∈T,p) ∧
      R.card ≤ G.card + cardFactors (ordCompl[2] M) + (U∩Z).card := by
  classical
  induction R using Finset.induction_on generalizing U M with
  | empty => exact ⟨∅,by simp,∅,by simp,by simp,0,by simp,by simp⟩
  | @insert p R out ih =>
    rw [prod_insert out] at bal
    obtain ⟨L,V,dis,un,C,D,cd,left,right⟩ := split_two_sources U p (∏ q∈R,q) M pr bal
    have lsub : L ⊆ U := un ▸ subset_union_left
    have vsub : V ⊆ U := un ▸ subset_union_right
    have pos : 0<C*D := cd ▸ mp
    have cp : 0<C := Nat.pos_of_mul_pos_right pos
    have dp : 0<D := Nat.pos_of_mul_pos_left pos
    obtain ⟨G,gr,T,tv,tz,k,eq,bd⟩ := ih V dp (fun q h => pr q (vsub h)) right
    have cost : cardFactors (ordCompl[2] M) =
        cardFactors (ordCompl[2] C) + cardFactors (ordCompl[2] D) := by
      rw [←cd,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne'
        (Nat.ordCompl_pos 2 dp.ne').ne']
    have cover : (U∩Z).card = (L∩Z).card + (V∩Z).card := by
      rw [←un,Finset.union_inter_distrib_right,Finset.card_union_of_disjoint]
      exact dis.mono Finset.inter_subset_left Finset.inter_subset_left
    have pg : p∉G := fun h => out (gr h)
    by_cases clean : ordCompl[2] C = 1 ∧ Disjoint L Z
    · have pure : C=2^C.factorization 2 := by
        simpa [clean.1] using (Nat.ordProj_mul_ordCompl_eq_self C 2).symm
      rw [pure] at left
      have dt := Finset.disjoint_of_subset_right tv dis
      refine ⟨insert p G,Finset.insert_subset_insert _ gr,L∪T,un ▸ union_subset_union (by rfl) tv,
        Finset.disjoint_union_left.mpr ⟨clean.2,tz⟩,C.factorization 2+k,?_,?_⟩
      · rw [prod_insert pg,prod_union dt,prod_union dt,pow_add]
        linear_combination ((∏ q∈G,q)*(∏ q∈T,(q+1)))*left +
          (2^C.factorization 2*(∏ q∈L,q))*eq
      · rw [card_insert_of_notMem out,card_insert_of_notMem pg]; omega
    · have pay : 0<cardFactors (ordCompl[2] C) + (L∩Z).card := by
        by_contra! zero
        apply clean
        refine ⟨(cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega)).resolve_left
          (Nat.ordCompl_pos 2 cp.ne').ne',?_⟩
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      exact ⟨G,gr.trans (subset_insert _ _),T,tv.trans vsub,tz,k,eq,by rw [card_insert_of_notMem out]; omega⟩

theorem shifts_two {F M : ℕ} {U : Finset ℕ} (fp : 0<F) (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p)
    (bal : F*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    (∑ p∈U,(p+1).factorization 2) ≤ M.factorization 2 := by
  have pu := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (pr p h).1.pos)
  have oddp : Odd (∏ p∈U,p) := U.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun p h => (pr p h).1.odd_of_ne_two (pr p h).2.ne')
  have z : (∏ p∈U,p).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd oddp.not_two_dvd_nat
  have eq := congrArg (fun x : ℕ => x.factorization 2) bal
  simp only [Nat.factorization_mul fp.ne' (Finset.prod_pos (fun p (_ : p∈U) => Nat.succ_pos p)).ne',
    Nat.factorization_mul mp.ne' pu.ne', Finsupp.add_apply, z, Nat.add_zero,
    Nat.factorization_prod (fun p (_ : p∈U) => (Nat.succ_pos p).ne'), Finsupp.finsetSum_apply] at eq
  change F.factorization 2 + (∑ p∈U,(p+1).factorization 2) = M.factorization 2 at eq
  omega

/-- The two-adic spend is local to the source factor and to its odd payout.
In particular its upper bound is independent of the exponent of the full seed. -/
theorem local_price {F M : ℕ} {U : Finset ℕ} (fp : 0<F) (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p) (cap : (∏ p∈U,(p+1)) < 2*(∏ p∈U,p))
    (bal : F*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    M < 2*F ∧ (∑ p∈U,(p+1).factorization 2) ≤ Nat.clog 2 F := by
  have pay : M < 2*F := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏ p∈U,p)
    rw [←bal]
    simpa [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left cap fp
  have div := Nat.ordProj_dvd M 2
  have bd := Nat.le_of_dvd mp div
  change 2^M.factorization 2 ≤ M at bd
  have ceil := Nat.le_pow_clog (by decide : 1<2) F
  have small : M.factorization 2 ≤ Nat.clog 2 F := by
    by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show Nat.clog 2 F+1≤M.factorization 2 by omega)
    rw [pow_succ] at he
    omega
  exact ⟨pay,(shifts_two fp mp pr bal).trans small⟩

/-- A uniform bound for the vertices consuming at least a fixed fraction of
the localized binary budget. -/
theorem expensive_card (U : Finset ℕ) (v : ℕ → ℕ) {B D : ℕ}
    (pos : 0<D) (budget : (∑ q∈U,v q)≤D) :
    (U.filter (fun q => D ≤ (B+1)*v q)).card ≤ B+1 := by
  let T := U.filter (fun q => D ≤ (B+1)*v q)
  have mass : T.card*D ≤ (B+1)*D := calc
    T.card*D = ∑ _ ∈ T,D := by simp
    _ ≤ ∑ q∈T,(B+1)*v q := Finset.sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ = (B+1)*∑ q∈T,v q := (Finset.mul_sum ..).symm
    _ ≤ (B+1)*D := Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset
      (Finset.filter_subset _ _)).trans budget)
  exact Nat.le_of_mul_le_mul_right mass pos

/-- Extract a dyadic subpacket, excluding both small primes and large
two-adic shifts everywhere below the retained roots. -/
theorem packet_window {R S : Finset ℕ} {M K D : ℕ} (B : ℕ) (mp : 0<M) (dp : 0<D)
    (pr : ∀ p∈S, p.Prime ∧ 2<p) (roots : ∀ p∈R, p.Prime)
    (bound : (∏ p∈R,p) ≤ 2^D)
    (cap : (∏ p∈S,(p+1)) < 2*(∏ p∈S,p))
    (bal : (∏ p∈R,p)*K*(∏ p∈S,(p+1))=M*(∏ p∈S,p)) :
    ∃ G ⊆ R, ∃ T ⊆ S,
      (∀ q∈T, B<q ∧ (B+1)*(q+1).factorization 2 < D) ∧
      (∏ p∈G,p)*(∏ q∈T,(q+1))=2^(Nat.clog 2 (∏ p∈G,p))*(∏ q∈T,q) ∧
      R.card ≤ G.card + cardFactors (ordCompl[2] M) + 2*(B+1) := by
  classical
  let Q := ∏ p∈R,p
  have qp : 0<Q := Finset.prod_pos (fun p h => (roots p h).pos)
  obtain ⟨U,V,_,uv,C,E,ce,left,_⟩ := split_two_sources S Q K M pr bal
  have us : U⊆S := uv ▸ subset_union_left
  have pu (q : ℕ) (h : q∈U) := pr q (us h)
  have pos : 0<C*E := ce ▸ mp
  have cp : 0<C := Nat.pos_of_mul_pos_right pos
  have ep : 0<E := Nat.pos_of_mul_pos_left pos
  have cu := cap_subset us cap
  have budget := (local_price qp cp pu cu left).2.trans
    ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr bound)
  let small := U.filter (fun q => q≤B)
  let high := U.filter (fun q : ℕ => D≤(B+1)*(q+1).factorization 2)
  have ch : high.card ≤ B+1 := expensive_card U (fun q : ℕ => (q+1).factorization 2) dp budget
  have cs : small.card ≤ B+1 := by
    calc small.card ≤ (range (B+1)).card := Finset.card_le_card (fun q h =>
          Finset.mem_range.mpr (by have := (mem_filter.mp h).2; change q≤B at this; omega))
         _ = B+1 := Finset.card_range _
  let Z := small ∪ high
  have cz : (U∩Z).card ≤ 2*(B+1) := by
    have lo := Finset.card_le_card (show U∩Z ⊆ Z from inter_subset_right)
    have hi := Finset.card_union_le small high
    change Z.card ≤ small.card+high.card at hi
    omega
  obtain ⟨G,gr,T,tu,tz,k,pay,bd⟩ := clean_packet R U Z cp pu left
  have gt : 0 < ∏ p∈G,p := Finset.prod_pos (fun p h => (roots p (gr h)).pos)
  have tt : 0 < ∏ q∈T,q := Finset.prod_pos (fun q h => (pu q (tu h)).1.pos)
  have hi := (local_price gt (Nat.two_pow_pos k) (fun q h => pu q (tu h))
    (cap_subset tu cu) pay).1
  have low : (∏ p∈G,p) ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_right _ tt
    rw [←pay]
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun q _ => Nat.le_succ q))
  have ceil := Nat.le_pow_clog (by decide : 1<2) (∏ p∈G,p)
  have he : k=Nat.clog 2 (∏ p∈G,p) := by
    have lo := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr low
    by_contra ne
    have strict := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show Nat.clog 2 (∏ p∈G,p)+1≤k by omega)
    rw [pow_succ] at strict
    omega
  have cost : cardFactors (ordCompl[2] C) ≤ cardFactors (ordCompl[2] M) := by
    rw [←ce,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne'
      (Nat.ordCompl_pos 2 ep.ne').ne']
    omega
  refine ⟨G,gr,T,tu.trans us,?_,he ▸ pay,by omega⟩
  intro q h
  have nz := Finset.disjoint_left.mp tz h
  constructor
  · by_contra! sm; exact nz (Finset.mem_union_left high (mem_filter.mpr ⟨tu h,sm⟩))
  · by_contra! big; exact nz (Finset.mem_union_right small (mem_filter.mpr ⟨tu h,big⟩))

theorem layer_source {c a o : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (ord : o∈(2*a).divisors \ a.divisors) :
    let R := S.filter (fun p => orderOf (2:ZMod p)=o)
    let Q := ∏ p∈R,p
    (∀ p∈S,p.Prime ∧ 2<p) ∧ Q≤2^(o/2+1) ∧
      (∏ p∈S,(p+1)) < 2*(∏ p∈S,p) ∧
      ∃ K : ℕ, Q*K*(∏ p∈S,(p+1))=(2*(2^a*c))*(∏ p∈S,p) := by
  classical
  dsimp only
  let R := S.filter (fun p => orderOf (2:ZMod p)=o)
  let Q := ∏ p∈R,p
  let C := ∏ p∈c.primeFactors,(1+p^c.factorization p)
  have pr (p : ℕ) (h : p∈S) : p.Prime ∧ 2<p := by
    have no : p≠2 := by
      rintro rfl
      exact (hs _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    exact ⟨(hs p h).1,lt_of_le_of_ne (hs p h).1.two_le no.symm⟩
  have pro (p : ℕ) (h : p∈R) := (pr p (mem_filter.mp h).1).1
  obtain ⟨om,on⟩ := mem_sdiff.mp ord
  have odv := (Nat.mem_divisors.mp om).1
  have eveno : 2∣o := by
    by_contra no
    exact on (Nat.mem_divisors.mpr ⟨(Nat.coprime_two_right.mpr
      (Nat.not_even_iff_odd.mp (fun e => no (even_iff_two_dvd.mp e)))).dvd_of_dvd_mul_left odv,ha.ne'⟩)
  have eqo : o=2*(o/2) := (Nat.mul_div_cancel' eveno).symm
  have opos := Nat.pos_of_mem_divisors om
  have dp : 0<o/2 := by omega
  have divides (n : ℕ) (pos : 0<n) (all : ∀ p∈R,p∣n) : Q∣n := by
    exact (Finset.prod_dvd_prod_of_subset R n.primeFactors _ (fun p h =>
      Nat.mem_primeFactors.mpr ⟨pro p h,all p h,pos.ne'⟩)).trans (Nat.prod_primeFactors_dvd _)
  have source : Q∣2^a+1 := divides _ (by positivity) (fun p h =>
    SeedPartition.seed_of_layer (pro p h) ((mem_filter.mp h).2 ▸ ord))
  have localDiv : Q∣2^(o/2)+1 := divides _ (by positivity) (fun p h =>
    (SeedFiber.same_order dp (pro p h) (pr p (mem_filter.mp h).1).2.ne'
      ((mem_filter.mp h).2.trans eqo)).1)
  have bound : Q ≤ 2^(o/2+1) := by
    have le := Nat.le_of_dvd (by positivity : 0<2^(o/2)+1) localDiv
    rw [pow_succ]; have := Nat.two_pow_pos (o/2); omega
  have cle : c≤C := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p∈c.primeFactors) => by omega :
      ∀ p∈c.primeFactors, p^c.factorization p ≤ 1+p^c.factorization p))
  rw [sigma_power_two_times ha hc] at bal
  have orig : (2^a+1)*C*(∏ p∈S,(p+1))=(2*(2^a*c))*(∏ p∈S,p) := by
    simpa only [C,Nat.add_comm 1] using bal
  have cap : (∏ p∈S,(p+1))<2*(∏ p∈S,p) := by
    have less : 2^a*c<(2^a+1)*C :=
      (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c).trans_le (Nat.mul_le_mul_left _ cle)
    have pos := Finset.prod_pos (f:=fun q : ℕ => q) (fun q h => (pr q h).1.pos)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2^a+1)*C) bad
    have two := Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏ q∈S,q) by positivity)
    nlinarith only [orig,one,two]
  obtain ⟨K,eqk⟩ := source
  have all : Q*(K*C)*(∏ p∈S,(p+1))=(2*(2^a*c))*(∏ p∈S,p) := by
    rw [←Nat.mul_assoc Q K C,←eqk]; exact orig
  exact ⟨pr,bound,cap,K*C,all⟩

theorem layer_window {c a o : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (ord : o∈(2*a).divisors \ a.divisors) (B : ℕ) :
    let R := S.filter (fun p => orderOf (2:ZMod p)=o)
    ∃ G ⊆ R, ∃ T ⊆ S,
      (∀ q∈T, B<q ∧ (B+1)*(q+1).factorization 2 < o/2+1) ∧
      (∏ p∈G,p)*(∏ q∈T,(q+1))=2^(Nat.clog 2 (∏ p∈G,p))*(∏ q∈T,q) ∧
      R.card ≤ G.card + cardFactors c + 2*(B+1) := by
  classical
  obtain ⟨pr,bound,cap,K,all⟩ := layer_source ha hc hs bal ord
  let R := S.filter (fun p => orderOf (2:ZMod p)=o)
  have pro (p : ℕ) (h : p∈R) := (pr p (mem_filter.mp h).1).1
  have result := packet_window B (by have := hc.pos; positivity : 0<2*(2^a*c))
    (Nat.succ_pos (o/2)) pr pro bound cap all
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ];ring,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)] at result
  exact result

/-- Any nonempty set of n different primes has sum at least n²+1. -/
theorem prime_sum_square {E : Finset ℕ} (ps : ∀ q∈E, q.Prime) :
    E.Nonempty → E.card^2+1 ≤ ∑ q∈E,q := by
  classical
  induction E using Finset.strongInduction with
  | H E ih =>
    intro ne
    let m := E.max' ne
    have hm : m∈E := E.max'_mem _
    have pm := ps m hm
    have encode (q : ℕ) (hq : q∈E) : q=2 ∨ ∃ k, q=2*k+1 ∧ 0<k := by
      by_cases h : q=2
      · exact Or.inl h
      · obtain ⟨v,hv⟩ := (ps q hq).odd_of_ne_two h
        exact Or.inr ⟨v,hv,by have := (ps q hq).two_le; omega⟩
    have packed : E.card ≤ (m+1)/2 := by
      rw [←Finset.card_range ((m+1)/2)]
      apply Finset.card_le_card_of_injOn (fun q : ℕ => (q-1)/2)
      · intro q h
        have mx := E.le_max' q h
        change q≤ m at mx
        apply Finset.mem_range.mpr
        change (q-1)/2 < (m+1)/2
        rcases encode q h with h|⟨k,hk,_⟩ <;> omega
      · intro q h r g eq
        change (q-1)/2=(r-1)/2 at eq
        rcases encode q h with h|⟨k,h,_⟩ <;> rcases encode r g with g|⟨v,g,_⟩ <;> omega
    let W := E.erase m
    have count : W.card+1=E.card := Finset.card_erase_add_one hm
    have sum : (∑ q∈W,q)+m=∑ q∈E,q := Finset.sum_erase_add _ _ hm
    by_cases some : W.Nonempty
    · have prior := ih W (erase_ssubset hm) (fun q h => ps q (mem_of_mem_erase h)) some
      have lift : 2*W.card+1≤ m := by omega
      rw [←count,←sum,pow_two] at ⊢
      nlinarith [prior,lift]
    · have empty := not_nonempty_iff_eq_empty.mp some
      rw [empty] at count sum
      simp only [card_empty,zero_add,sum_empty] at count sum
      rw [←count,←sum]
      simpa using pm.two_le

/-- In one allocated component the number of source primes is paid for by
the odd payout and the Mersenne leaves. This requires no global exponent. -/
theorem local_leaves {R U : Finset ℕ} {M : ℕ} (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p) (rr : ∀ p∈R, p.Prime ∧ 2<p)
    (bal : (∏ p∈R,p)*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    R.card ≤ cardFactors (ordCompl[2] M) + (U.filter (fun p => ordCompl[2] (p+1)=1)).card := by
  classical
  have oddSet (T : Finset ℕ) (ts : ∀ p∈T,p.Prime ∧ 2<p) :
      ordCompl[2] (∏ p∈T,p) = ∏ p∈T,p := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    right
    exact (T.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      (fun p h => (ts p h).1.odd_of_ne_two (ts p h).2.ne')).not_two_dvd_nat
  have count (T : Finset ℕ) (ts : ∀ p∈T,p.Prime ∧ 2<p) :
      cardFactors (∏ p∈T,p)=T.card := by
    rw [SeedLayers.omega_finset_prod T (fun p => p) (fun _ h => (ts _ h).1.ne_zero)]
    rw [Finset.sum_congr rfl (fun p hp => cardFactors_apply_prime (ts p hp).1)]
    simp
  have hrp := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (rr p h).1.pos)
  have hup := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (pr p h).1.pos)
  have nz (p : ℕ) := (Nat.ordCompl_pos 2 (Nat.succ_pos p).ne').ne'
  have oddEq := congrArg (fun n : ℕ => ordCompl[2] n) bal
  simp only [Nat.ordCompl_mul,oddSet R rr,oddSet U pr] at oddEq
  have dist (A : Finset ℕ) : ordCompl[2] (∏ p∈A,(p+1)) = ∏ p∈A,ordCompl[2] (p+1) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert x T hx ih => rw [prod_insert hx,prod_insert hx,Nat.ordCompl_mul,ih]
  rw [dist] at oddEq
  have eq := congrArg cardFactors oddEq
  rw [cardFactors_mul hrp.ne' (prod_ne_zero_iff.mpr (fun p _ => nz p)),
    cardFactors_mul (Nat.ordCompl_pos 2 mp.ne').ne' hup.ne',count R rr,count U pr,
    SeedLayers.omega_finset_prod U _ (fun p _ => nz p)] at eq
  have lo : U.card ≤ (U.filter (fun p => ordCompl[2] (p+1)=1)).card +
      ∑ p∈U,cardFactors (ordCompl[2] (p+1)) := by
    rw [Finset.card_filter,←Finset.sum_add_distrib]
    calc U.card = ∑ _ ∈ U,1 := by simp
         _ ≤ _ := Finset.sum_le_sum (fun p h => by
              by_cases one : ordCompl[2] (p+1)=1
              · simp [one]
              · simp only [one,if_false,zero_add]
                exact Nat.one_le_iff_ne_zero.mpr (fun z =>
                  (cardFactors_eq_zero_iff_eq_zero_or_one.mp z).elim (nz p) one))
  change R.card + (∑ p∈U,cardFactors (ordCompl[2] (p+1))) = cardFactors (ordCompl[2] M)+U.card at eq
  omega

/-- Measure the Mersenne terminals by their distinct prime exponents. -/
theorem square_terminal_price {U : Finset ℕ} {N : ℕ}
    (pr : ∀ p∈U,p.Prime) (cap : (∑ q∈U,(q+1).factorization 2)≤N) :
    let L := U.filter (fun p => ordCompl[2] (p+1)=1)
    L.Nonempty → L.card^2+1≤N := by
  classical
  let L := U.filter (fun p => ordCompl[2] (p+1)=1)
  let v := fun p : ℕ => (p+1).factorization 2
  have shape (p : ℕ) (h : p∈L) : 2^(v p) = p+1 := by
    simpa [v,(mem_filter.mp h).2] using Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have inj : Set.InjOn v L := by
    intro p h q g eq
    have a := shape p h
    rw [eq,shape q g] at a; omega
  have prime (x : ℕ) (h : x∈L.image v) : x.Prime := by
    obtain ⟨p,hm,rfl⟩ := mem_image.mp h
    apply Nat.Prime.of_mersenne
    have id : mersenne (v p) = p := by unfold mersenne; rw [shape p hm]; omega
    rw [id]; exact pr p (mem_filter.mp hm).1
  change L.Nonempty → L.card^2+1≤N
  intro ne
  have lower := prime_sum_square prime (ne.image v)
  rw [Finset.card_image_of_injOn inj,Finset.sum_image inj] at lower
  exact lower.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans cap)

/-- The budget is the ceiling binary logarithm of the *product of the roots
in the selected layer*. The final bound involves the half-order, even for
an imprimitive layer of an arbitrarily larger binary exponent. -/
theorem order_square {c a o : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (ord : o∈(2*a).divisors \ a.divisors) :
    let R := S.filter (fun p => orderOf (2:ZMod p)=o)
    let y := R.card-cardFactors c
    y^2 ≤ o/2 ∧ (0<y → y^2+1≤Nat.clog 2 (∏ p∈R,p)) := by
  classical
  let R := S.filter (fun p => orderOf (2:ZMod p)=o)
  let Q := ∏ p∈R,p
  let y := R.card-cardFactors c
  change y^2≤o/2 ∧ (0<y → y^2+1≤Nat.clog 2 Q)
  obtain ⟨pr,bound,cap,K,all⟩ := layer_source ha hc hs bal ord
  have rr (p : ℕ) (h : p∈R) := pr p (mem_filter.mp h).1
  have qp : 0<Q := Finset.prod_pos (fun p h => (rr p h).1.pos)
  obtain ⟨U,V,_,uv,C,E,ce,left,_⟩ := split_two_sources S Q K (2*(2^a*c)) pr all
  have us : U⊆S := uv ▸ subset_union_left
  have pu (q : ℕ) (h : q∈U) := pr q (us h)
  have pos : 0<C*E := by rw [ce]; have := hc.pos; positivity
  have cp : 0<C := Nat.pos_of_mul_pos_right pos
  have ep : 0<E := Nat.pos_of_mul_pos_left pos
  have cost : cardFactors (ordCompl[2] C) ≤ cardFactors c := by
    have cd : ordCompl[2] C * ordCompl[2] E = c := by
      rw [←Nat.ordCompl_mul,ce,show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,
        Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
        (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)]
    rw [←cd,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Nat.ordCompl_pos 2 ep.ne').ne']
    omega
  have price := (local_price qp cp pu (cap_subset us cap) left).2
  let L := U.filter (fun p => ordCompl[2] (p+1)=1)
  have lc := local_leaves cp pu rr left
  change R.card ≤ cardFactors (ordCompl[2] C)+L.card at lc
  have yl : y ≤ L.card := by dsimp [y]; omega
  have sharp (hy : 0<y) : y^2+1≤Nat.clog 2 Q := by
    have ln : L.Nonempty := Finset.card_pos.mp (hy.trans_le yl)
    exact (Nat.succ_le_succ (Nat.pow_le_pow_left yl 2)).trans
      (square_terminal_price (fun p h => (pu p h).1) price ln)
  refine ⟨?_,sharp⟩
  by_cases zero : y=0
  · simp [zero]
  · have strong := sharp (Nat.pos_of_ne_zero zero)
    have ceil : Nat.clog 2 Q≤o/2+1 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr bound
    omega

/-- Pure packets of Fermat order. A single cutoff chosen for the core
excludes both small support primes and shifts expensive relative to the order. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ o ∈ (2*a).divisors \ a.divisors,
        (∃ s : ℕ, o=2^s) →
        ∀ (G T : Finset ℕ), G ⊆ S.filter (fun p => orderOf (2 : ZMod p)=o) → T⊆S →
        (∀ q∈T, B<q ∧ (B+1)*(q+1).factorization 2 < o/2+1) →
        (∏ p∈G,p)*(∏ q∈T,(q+1))=2^(Nat.clog 2 (∏ p∈G,p))*(∏ q∈T,q) →
        G.card ≤ K

/-- Pure packets in layers whose order contains an odd factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ o ∈ (2*a).divisors \ a.divisors,
        (¬∃ s : ℕ, o=2^s) →
        ∀ (G T : Finset ℕ), G ⊆ S.filter (fun p => orderOf (2 : ZMod p)=o) → T⊆S →
        (∀ q∈T, B<q ∧ (B+1)*(q+1).factorization 2 < o/2+1) →
        (∏ p∈G,p)*(∏ q∈T,(q+1))=2^(Nat.clog 2 (∏ p∈G,p))*(∏ q∈T,q) →
        G.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4.H2 := by
  classical
  intro h₁ h₂ c hc powerful
  obtain ⟨B₁,K₁,h₁⟩ := h₁ c hc powerful
  obtain ⟨B₂,K₂,h₂⟩ := h₂ c hc powerful
  refine ⟨max (K₁+2*(B₁+1)) (K₂+2*(B₂+1))+cardFactors c,?_⟩
  intro a S b u ha nS interval pr bal o ord
  by_cases fermat : ∃ s : ℕ, o=2^s
  · obtain ⟨G,gr,T,ts,win,pure,loss⟩ := layer_window (by omega : 0<a) hc pr bal ord B₁
    have sz := h₁ a S ha nS interval pr bal o ord fermat G T gr ts win pure
    omega
  · obtain ⟨G,gr,T,ts,win,pure,loss⟩ := layer_window (by omega : 0<a) hc pr bal ord B₂
    have sz := h₂ a S ha nS interval pr bal o ord fermat G T gr ts win pure
    omega

theorem converse (bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4.H2) : H1 ∧ H2 := by
  constructor <;> intro c hc powerful <;>
    obtain ⟨K,hK⟩ := bound c hc powerful <;>
    refine ⟨0,K,?_⟩ <;>
    intro a S b u ha nS interval pr bal o ord _ G T gr _ _ _ <;>
    exact (Finset.card_le_card gr).trans (hK a S ha nS interval pr bal o ord)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4_H2_R1

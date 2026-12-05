import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1

/-!
A realizable prefix bounds the odd square divisors of the seed times the product
of its cofactors. Counting leaves also bounds the total number of odd cofactor
primes. The resulting bounds restrict the prime divisors that can appear in
sufficiently late cofactors.

For `t = 16` and `q = 21523361`, the seed is `2 * q`. With `B = 2` and
`W = 2`, the edge from 7 to 349 fits the distinct-prime bound, but its cofactor
50 forces a third repeated prime through `5 ^ 2`. The edge from 7 to 181 has
cofactor 26 and fits the square-divisor bound. When `W = 1`, its cofactor
prime 13 makes the distinct-prime set `{3, q, 13}` too large.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1_H2_R1

/-- The two prefix bounds yield finite odd prime support for the whole sequence,
and a set of at most B primes supporting every sufficiently late cofactor. -/
def H1 : Prop :=
  ∀ q B W t : ℕ, ∀ m : ℕ → ℕ, 0 < W → (∀ i, 0 < m i) →
    (∀ k,
      let L := (3 ^ t + 1) * ∏ i ∈ Finset.range k, m i
      (L.primeFactors.filter (fun r => r ≠ 2 ∧ r ^ 2 ∣ L) ∪ {3, q}).card ≤ B) →
    (∀ k, ((Finset.range k).biUnion (fun i => (m i).primeFactors.erase 2) ∪ {3, q}).card + 1 ≤
      B + W) →
    (∃ F E : Finset ℕ, {3, q} ⊆ F ∧ F.card ≤ B ∧ E.card + 1 ≤ W ∧
      (∀ i, (m i).primeFactors.erase 2 ⊆ F ∪ E) ∧
      ∃ N, ∀ i ≥ N, (m i).primeFactors.erase 2 ⊆ F)

/-- The infinite-chain obstruction with a fixed set of odd primes for the late cofactors. -/
def H2 : Prop :=
  ∀ q B W p : ℕ, (∃ e : ℕ,p+1=2^e) → ∀ t∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
  (∀ b h : ℕ,(t,p,b,h)∈({(8,7,2,3),(12,7,3,2),(16,7,2,2),(16,31,2,2),(17,7,4,3),(20,7,3,5),(22,7,3,4),(22,31,2,2),(23,7,2,3),(25,7,2,2),(25,31,2,2),(25,127,2,2),(26,7,2,3),(28,7,3,3),(29,127,2,3),(31,7,3,4),(32,7,2,4),(34,7,3,3),(34,31,2,5),(35,7,2,3),(35,31,3,3),(37,31,2,2),(38,7,3,2)}:Finset (ℕ×ℕ×ℕ×ℕ)) → b≤B) → ¬p∣3^t+1 → ((((3^t+1).primeFactors.filter (fun r => r≠2 ∧ p∣r+1)) ∪ {3,q}).card≤B) →
  let G := fun (k : ℕ) (f : ℕ → ℕ) => f 0=p ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    3∈S ∧ q∈S ∧ q≠3 ∧ n.factorization 3%(2*t)=t ∧
    S.card≤B ∧ (P.filter (fun z => ∀ c∈P,¬c∣z+1)).card≤W ∧ (∀ c∈P,¬c∣p+1) ∧
    (∀ i≤k,f i∈P) ∧ ∀ i<k,f i∣f (i+1)+1
  ∀ f : ℕ → ℕ, f 0=p → (∀ i,(f i).Prime) → (∀ i,2*f i≤f (i+1)+1) → StrictMono f →
    let m := fun i => (f (i+1)+1)/f i
    (∃ R : Finset ℕ, (R∪{3,q}).card≤B ∧ (∀ r∈R, r.Prime ∧ 3≤r ∧ r≤3^t+1) ∧ (∀ i,f i∉R) ∧
      ∀ i l : ℕ, ∀ z : ℕ → ℕ, z 0=f i → (∀ j≤l,(z j).Prime ∧ z j≠2) →
        (∀ j<l,z j∣z (j+1)+1) → z l∣3^t+1 → ∃ j≤l,z j∈R) →
    (∀ i j, i≤j → (f i).Coprime (m j)) →
    (∀ s d : ℕ, 0<d → ∃ i<d*f s,m (s+i)≠m (s+(i%d))) →
    (∀ e a d : ℕ, f 0+1=2^e → 0<d → ((∏ i∈Finset.range d,m i) ≡ 2^a [MOD f 0]) → ¬(2^a ≡ 1 [MOD f 0]) →
      ∃ i<d*e,m i≠m (i%d)) →
    (∀ k,
      let L := (3 ^ t + 1) * ∏ i ∈ Finset.range k, m i
      (L.primeFactors.filter (fun r => r ≠ 2 ∧ r ^ 2 ∣ L) ∪ {3, q}).card ≤ B) →
    (∃ F E : Finset ℕ, {3, q} ⊆ F ∧ F.card ≤ B ∧ E.card + 1 ≤ W ∧
      (∀ i, (m i).primeFactors.erase 2 ⊆ F ∪ E) ∧
      ∃ N, ∀ i ≥ N, (m i).primeFactors.erase 2 ⊆ F) →
    ∃ k, ¬G k f

/-- The ternary seed and edge cofactors use distinct factors in the unitary-perfect
product. Every odd prime whose square divides their product is a repeated prime of n. -/
lemma prefix_square_budget {n q t k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (con : n.factorization 3 % (2 * t) = t) (f : ℕ → ℕ) (inc : StrictMono f) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    let L := (3 ^ t + 1) * ∏ i ∈ Finset.range k, (f (i + 1) + 1) / f i
    3 ∈ S → q ∈ S → (∀ i ≤ k, f i ∈ P) → (∀ i < k, f i ∣ f (i + 1) + 1) →
    L ∣ 2 * n ∧ (L.primeFactors.filter (fun r => r ≠ 2 ∧ r ^ 2 ∣ L) ∪ {3, q}) ⊆ S := by
  classical
  intro S P L h3 hq mem edge
  let C : ℕ → ℕ := fun z => 1 + z ^ n.factorization z
  let A : Finset ℕ := (Finset.range k).image (fun i => f (i + 1))
  have h3info := Finset.mem_filter.mp h3
  have simple (i : ℕ) (hi : i < k) :
      f (i + 1) ∈ n.primeFactors ∧ n.factorization (f (i + 1)) = 1 := by
    obtain ⟨hi', _, one⟩ := Finset.mem_filter.mp (mem (i + 1) (by omega))
    exact ⟨hi', one⟩
  have sub : A ⊆ n.primeFactors := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (simple i (Finset.mem_range.mp hi)).1
  have absent : 3 ∉ A := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    apply h3info.2.2
    rw [← he]
    exact (simple i (Finset.mem_range.mp hi)).2
  have source : (∏ z ∈ insert 3 A, C z) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact Finset.prod_dvd_prod_of_subset _ _ C (Finset.insert_subset h3info.1 sub)
  have imageProd : (∏ z ∈ A, C z) = ∏ i ∈ Finset.range k, C (f (i + 1)) := by
    apply Finset.prod_image
    intro i _ j _ heq
    have eq := inc.injective heq
    omega
  rw [Finset.prod_insert absent, imageProd] at source
  have cofactors : (∏ i ∈ Finset.range k, (f (i + 1) + 1) / f i) ∣
      ∏ i ∈ Finset.range k, C (f (i + 1)) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have lt := Finset.mem_range.mp hi
    refine ⟨f i, ?_⟩
    change 1 + f (i + 1) ^ n.factorization (f (i + 1)) = (f (i + 1) + 1) / f i * f i
    rw [(simple i lt).2, pow_one, add_comm 1, mul_comm]
    exact (Nat.mul_div_cancel' (edge i lt)).symm
  have seed : 3 ^ t + 1 ∣ C 3 := by
    simpa only [C, add_comm 1] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1.exponent_seed con
  have div : L ∣ 2 * n := (mul_dvd_mul seed cofactors).trans source
  refine ⟨div, Finset.union_subset ?_ (Finset.insert_subset h3
    (Finset.singleton_subset_iff.mpr hq))⟩
  intro r hr
  obtain ⟨rL, n2, square⟩ := Finset.mem_filter.mp hr
  have prime := Nat.prime_of_mem_primeFactors rL
  have rDiv := (Nat.dvd_of_mem_primeFactors rL).trans div
  have rn : r ∣ n := (prime.dvd_mul.mp rDiv).resolve_left
    (fun h => n2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
  refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, rn, hn.2.ne'⟩, n2, ?_⟩
  intro one
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1.no_square_supply hn prime n2 one div square

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1 in
/-- The distinct odd cofactor primes together with 3 and `q` use fewer slots
than the total number of repeated odd primes and leaves of the simple-prime graph. -/
lemma side_prime_budget :
    ∀ n q k : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
      let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
      3 ∈ S → q ∈ S →
      ∀ f : ℕ → ℕ, StrictMono f → (∀ i ≤ k, f i ∈ P) →
        (∀ i < k, f i ∣ f (i + 1) + 1) →
        let m := fun i => (f (i + 1) + 1) / f i
        ((Finset.range k).biUnion (fun i => (m i).primeFactors.erase 2) ∪ {3, q}).card + 1 ≤
          S.card + (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z + 1)).card := by
  classical
  intro n q k hn S P h3 hq f inc mem edge m
  let L := P.filter (fun z => ∀ c ∈ P, ¬c ∣ z + 1)
  let D := P \ L
  let T := (Finset.range k).biUnion (fun i => (m i).primeFactors.erase 2)
  let U := T ∩ P
  obtain ⟨prime, noSquare, unique⟩ := simple_projection hn
  have target (i : ℕ) (hi : i < k) : f (i + 1) ∈ P := mem (i + 1) (by omega)
  have split (i : ℕ) (hi : i < k) : f (i + 1) + 1 = f i * m i :=
    (Nat.mul_div_cancel' (edge i hi)).symm
  have grows {c z : ℕ} (hc : c ∈ P) (hz : z ∈ P) (div : c ∣ z + 1) : c < z := by
    have h := two_mul_le (prime c hc).1 (prime c hc).2 (prime z hz).1 (prime z hz).2 div
    have := (prime c hc).1.two_le
    omega
  have cofactor {r : ℕ} (hr : r ∈ T) :
      ∃ i < k, r.Prime ∧ r ≠ 2 ∧ r ∣ m i := by
    obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨odd, rf⟩ := Finset.mem_erase.mp hr
    exact ⟨i, Finset.mem_range.mp hi, Nat.prime_of_mem_primeFactors rf, odd,
      Nat.dvd_of_mem_primeFactors rf⟩
  have targetSupply {z : ℕ} (hz : z ∈ P) : z + 1 ∣ 2 * n := by
    obtain ⟨hz', _, one⟩ := Finset.mem_filter.mp hz
    have dv := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hz'
    rwa [prod_eq_two_mul hn, one, pow_one, add_comm 1] at dv
  have cover : T ∪ {3, q} ⊆ S ∪ U := by
    apply Finset.union_subset
    · intro r hr
      obtain ⟨i, hi, rp, odd, dv⟩ := cofactor hr
      have hits : r ∣ f (i + 1) + 1 := (split i hi) ▸ dv.mul_left _
      have rn : r ∣ n := (rp.dvd_mul.mp (hits.trans (targetSupply (target i hi)))).resolve_left
        (fun h => odd ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
      have rs := Nat.mem_primeFactors.mpr ⟨rp, rn, hn.2.ne'⟩
      by_cases one : n.factorization r = 1
      · exact Finset.mem_union_right S (Finset.mem_inter.mpr
          ⟨hr, Finset.mem_filter.mpr ⟨rs, odd, one⟩⟩)
      · exact Finset.mem_union_left U (Finset.mem_filter.mpr ⟨rs, odd, one⟩)
    · exact (Finset.insert_subset h3 (Finset.singleton_subset_iff.mpr hq)).trans
        Finset.subset_union_left
  -- Choose the actual chain predecessor whenever the target is on the chain.
  have choosePred (z : ℕ) (hz : z ∈ D) :
      ∃ c ∈ P, c ∣ z + 1 ∧ ∀ i < k, f (i + 1) = z → c = f i := by
    by_cases onChain : ∃ i < k, f (i + 1) = z
    · obtain ⟨i, hi, eq⟩ := onChain
      refine ⟨f i, mem i hi.le, eq ▸ edge i hi, ?_⟩
      intro j _ ej
      have index := inc.injective (eq.trans ej.symm)
      exact congrArg f (by omega : i = j)
    · have hp := (Finset.mem_sdiff.mp hz).1
      have hnL := (Finset.mem_sdiff.mp hz).2
      have pred : ∃ c ∈ P, c ∣ z + 1 := by
        by_contra none
        apply hnL
        refine Finset.mem_filter.mpr ⟨hp, ?_⟩
        exact fun c hc dv => none ⟨c, hc, dv⟩
      obtain ⟨c, hc, div⟩ := pred
      exact ⟨c, hc, div, fun i hi eq => (onChain ⟨i, hi, eq⟩).elim⟩
  let pick (z : ℕ) : ℕ := if hz : z ∈ D then Classical.choose (choosePred z hz) else 0
  have picked {z : ℕ} (hz : z ∈ D) :
      pick z ∈ P ∧ pick z ∣ z + 1 ∧ ∀ i < k, f (i + 1) = z → pick z = f i := by
    simpa only [pick, dif_pos hz] using Classical.choose_spec (choosePred z hz)
  let A := D.image pick
  have pMem {z : ℕ} (hz : z ∈ D) : z ∈ P := (Finset.mem_sdiff.mp hz).1
  have pickInj : Set.InjOn pick D := by
    intro z hz y hy eq
    exact unique _ (picked hz).1 z (pMem hz) y (pMem hy) (picked hz).2.1
      (eq ▸ (picked hy).2.1)
  have disj : Disjoint A U := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨ht, hp⟩ := Finset.mem_inter.mp hu
    obtain ⟨i, hi, _, _, div⟩ := cofactor ht
    have hits : pick z ∣ f (i + 1) + 1 := (split i hi) ▸ div.mul_left _
    have same := unique _ hp (f (i + 1)) (target i hi) z (pMem hz) hits (picked hz).2.1
    have eq := (picked hz).2.2 i hi same
    apply noSquare _ hp _ (target i hi)
    rw [split i hi, pow_two, ← eq]
    exact mul_dvd_mul_left _ div
  -- A simple prime larger than every possible source gives the extra slot.
  have inhabited : P.Nonempty := ⟨f 0, mem 0 (Nat.zero_le k)⟩
  let pmax := P.max' inhabited
  have hmax : pmax ∈ P := Finset.max'_mem _ _
  have maxOut : pmax ∉ A ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with ha | hu
    · obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp ha
      have max_lt : pmax < z := calc
        pmax = pick z := eq.symm
        _ < z := grows (picked hz).1 (pMem hz) (picked hz).2.1
      exact (not_lt_of_ge (Finset.le_max' P z (pMem hz))) max_lt
    · obtain ⟨ht, _⟩ := Finset.mem_inter.mp hu
      obtain ⟨i, hi, _, _, div⟩ := cofactor ht
      have hits : pmax ∣ f (i + 1) + 1 := (split i hi) ▸ div.mul_left _
      exact (not_lt_of_ge (Finset.le_max' P _ (target i hi))) (grows hmax (target i hi) hits)
  have sub : insert pmax (A ∪ U) ⊆ P := by
    refine Finset.insert_subset hmax (Finset.union_subset ?_ Finset.inter_subset_right)
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
    exact (picked hz).1
  have reserved : A.card + U.card + 1 ≤ P.card := by
    simpa only [Finset.card_insert_of_notMem maxOut, Finset.card_union_of_disjoint disj] using
      Finset.card_le_card sub
  have count : A.card + L.card = P.card := by
    change (D.image pick).card + L.card = P.card
    rw [Finset.card_image_of_injOn pickInj]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have capacity := (Finset.card_le_card cover).trans (Finset.card_union_le S U)
  change (T ∪ {3, q}).card + 1 ≤ S.card + L.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1.H2 := by
  classical
  intro extract obstruction q B W p hp t ht params avoid initial G f hf primes grow inc m
    seedBarrier cop aperiodic dyadic
  by_contra! every
  have budgets (k : ℕ) :
      (let L := (3 ^ t + 1) * ∏ i ∈ Finset.range k, m i
       (L.primeFactors.filter (fun r => r ≠ 2 ∧ r ^ 2 ∣ L) ∪ {3, q}).card ≤ B) ∧
      ((Finset.range k).biUnion (fun i => (m i).primeFactors.erase 2) ∪ {3, q}).card + 1 ≤
        B + W := by
    obtain ⟨_, n, hn, h3, hq, _, con, cb, cw, _, mem, edge⟩ := every k
    have square := prefix_square_budget (q := q) (k := k) hn con f inc h3 hq mem edge
    exact ⟨(Finset.card_le_card square.2).trans cb,
      (side_prime_budget n q k hn h3 hq f inc mem edge).trans
        (Nat.add_le_add cb cw)⟩
  have mpos (i : ℕ) : 0 < m i := by
    change 0 < (f (i + 1) + 1) / f i
    exact Nat.div_pos (by have := grow i; omega) (primes i).pos
  have widthPos : 0 < W := by
    obtain ⟨fp, n, _, _, _, _, _, _, cw, terminal, mem, _⟩ := every 0
    have hpP := mem 0 (Nat.le_refl _)
    rw [fp] at hpP
    apply lt_of_lt_of_le ?_ cw
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, terminal⟩⟩
  have support := extract q B W t m widthPos mpos (fun k => (budgets k).1) (fun k => (budgets k).2)
  obtain ⟨k, fail⟩ := obstruction q B W p hp t ht params avoid initial f hf primes grow inc
    seedBarrier cop aperiodic dyadic (fun k => (budgets k).1) support
  exact fail (every k)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H1_R1_H2_R1

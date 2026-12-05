import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1

/-!
# Bounding unitary perfect numbers by two residue classes

Ordinary prime divisors are partitioned into maximal chains with successive
primes related by `q = 2*p - 1`. A chain beginning at a fixed prime is finite
by Fermat's little theorem. Its entire abundancy factor tends uniformly to one
as its first prime grows. These facts give finiteness for a bounded number of
chains. Disjointness of the ordinary factors of distinct `p+1` bounds the
number of chain starts using two residue classes.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H2
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H2_R2

open Finset

/-- The factor contributed by a chain with first prime `b+1` and `k` links. -/
private theorem chain_product (b k : ℕ) (hb : 0 < b) :
    (∏ i ∈ range (k+1), ((2:ℝ)^i*b + 2) / (2^i*b + 1)) =
      2^k * (b+2) / (2^k*b + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, pow_succ]
    have h : (0:ℝ) < 2^k := by positivity
    field_simp

/-- The term at index `p-1` is composite, so it bounds the first gap. -/
private theorem chain_gap {p : ℕ} (hp : p.Prime) (large : 3 < p) :
    ¬ (2^(p-1)*(p-1)+1).Prime := by
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2 ≠ p by omega)
  have h := ((Nat.ModEq.pow_card_sub_one_eq_one hp cop).mul_right (p-1)).add_right 1
  have e : 1*(p-1)+1 = p := by omega
  rw [e] at h
  have dv : p ∣ 2^(p-1)*(p-1)+1 :=
    Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have big : 1 < 2^(p-1) := one_lt_pow₀ (by decide) (by omega)
  intro prime
  have := (Nat.prime_dvd_prime_iff_eq hp prime).mp dv
  have hb : 0 < p-1 := by omega
  nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega),
    Nat.mul_le_mul_right (p-1) (show 2 ≤ 2^(p-1) by omega)]

private theorem list_product_bounds {α : Type*} (w : α → ℝ) (L : List α)
    (low : ∀ x ∈ L, 1 < w x) :
    1 ≤ (L.map w).prod ∧ (L ≠ [] → 1 < (L.map w).prod) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h, _⟩ := ih (fun y hy => low y (by simp [hy]))
    have hx := low x (by simp)
    have hlt : 1 < w x * (xs.map w).prod :=
      lt_of_lt_of_le hx (le_mul_of_one_le_right (by linarith) h)
    exact ⟨hlt.le, fun _ => hlt⟩

private theorem list_product_upper {α : Type*} (w : α → ℝ) (L : List α) (c : ℝ)
    (hc : 0 ≤ c) (hw : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ c) :
    (L.map w).prod ≤ c^L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (fun y hy => hw y (by simp [hy])))
      (hw x (by simp)).1 |>.trans
        (mul_le_mul_of_nonneg_right (hw x (by simp)).2 (pow_nonneg hc _))

/-- In a fixed product of bounded length, a factor must start at bounded height.
For each such height there are only finitely many admissible link counts. -/
private theorem bounded_starts (w : ℕ × ℕ → ℝ)
    (hw : ∀ x : ℕ × ℕ, 0 < x.1 → 1 < w x ∧ w x ≤ 1 + 2 * (x.1 : ℝ)⁻¹)
    (k : ℕ) (r : ℝ) :
    ∃ B : ℕ, ∀ L : List (ℕ × ℕ), L.length ≤ k →
      (∀ x ∈ L, 0 < x.1 ∧ x.2 ≤ x.1) → (L.map w).prod = r →
      ∀ x ∈ L, x.1 ≤ B := by
  classical
  induction k generalizing r with
  | zero =>
    refine ⟨0, ?_⟩
    intro L len
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]
  | succ k ih =>
    by_cases hr : 1 < r
    · have lim : Filter.Tendsto (fun m : ℕ => (1 + 2 * (m:ℝ)⁻¹)^(k+1))
          Filter.atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
          ((tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))).pow (k+1)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (lim.eventually (gt_mem_nhds hr))
      let N := max M 1
      let codes := range (N+1) ×ˢ range (N+1)
      choose bound smaller using fun y : ℕ × ℕ => ih (r / w y)
      refine ⟨max N (codes.sup bound), ?_⟩
      intro L len valid eq x hx
      have hN : 0 < N := by dsimp [N]; omega
      have exists_small : ∃ y ∈ L, y.1 ≤ N := by
        by_contra! far
        have Npos : (0:ℝ) < N := by exact_mod_cast hN
        let c : ℝ := 1 + 2 * (N:ℝ)⁻¹
        have hc : 1 ≤ c := by dsimp [c]; linarith [inv_nonneg.mpr Npos.le]
        have u := list_product_upper w L c (by linarith) (by
          intro y hy
          obtain ⟨lo, hi⟩ := hw y (valid y hy).1
          have hxy : (N:ℝ) ≤ y.1 := by exact_mod_cast (far y hy).le
          exact ⟨by linarith, hi.trans (by dsimp [c]; gcongr)⟩)
        have top := pow_le_pow_right₀ hc len
        have contra := hM N (le_max_left ..)
        change c^(k+1) < r at contra
        linarith
      obtain ⟨y, hy, hsmall⟩ := exists_small
      by_cases same : x = y
      · exact same ▸ hsmall.trans (le_max_left ..)
      · have perm := List.perm_cons_erase hy
        have rest_valid : ∀ z ∈ L.erase y, 0 < z.1 ∧ z.2 ≤ z.1 :=
          fun z hz => valid z (List.mem_of_mem_erase hz)
        have len' := perm.length_eq
        simp only [List.length_cons] at len'
        have prod' := (perm.map w).prod_eq
        simp only [List.map_cons, List.prod_cons, eq] at prod'
        have rest_eq : ((L.erase y).map w).prod = r / w y := by
          apply (eq_div_iff (by linarith [(hw y (valid y hy).1).1])).mpr
          simpa only [mul_comm] using prod'.symm
        have hx' : x ∈ L.erase y := (List.mem_cons.mp (perm.mem_iff.mp hx)).resolve_left same
        have key : y ∈ codes := mem_product.mpr
          ⟨mem_range.mpr (by omega), mem_range.mpr (by have := (valid y hy).2; omega)⟩
        exact (smaller y _ (by omega) rest_valid rest_eq x hx').trans
          ((le_sup (f := bound) key).trans (le_max_right ..))
    · refine ⟨0, ?_⟩
      intro L _ valid eq x hx
      have pos := (list_product_bounds w L (fun y hy => (hw y (valid y hy).1).1)).2
        (List.ne_nil_of_mem hx)
      linarith

/-- Remove the entire chain at the least prime. Its removal creates no new
start, since the next term after its last member was already absent. -/
private theorem decompose_chains (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) :
    ∃ L : List (ℕ × ℕ),
      L.length ≤ (S.filter (fun p => (p+1)/2 ∉ S)).card ∧
      (∀ x ∈ L, 0 < x.1 ∧ x.2 ≤ x.1) ∧
      (L.map (fun x => (2:ℝ)^x.2 * (x.1+2) / (2^x.2*x.1+1))).prod =
        ∏ p ∈ S, ((p:ℝ)+1)/p := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[], by simp⟩
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    obtain ⟨prime, large⟩ := pr p hp
    let b := p-1
    let term (i : ℕ) := 2^i*b+1
    have hb : 0 < b := by dsimp [b]; omega
    have t0 : term 0 = p := by dsimp [term,b]; omega
    have step (i : ℕ) : term (i+1)+1 = 2*term i := by dsimp [term]; rw [pow_succ]; ring
    have increasing : StrictMono term := strictMono_nat_of_lt_succ (fun i => by
      have h : 1 < term i := by dsimp [term]; have := Nat.mul_pos (by positivity : 0 < 2^i) hb; omega
      have := step i
      omega)
    have gap : term b ∉ S := fun h => chain_gap prime large (pr _ h).1
    have missing : ∃ i, term i ∉ S := ⟨b,gap⟩
    let len := Nat.find missing
    have off : term len ∉ S := Nat.find_spec missing
    have inside {i : ℕ} (hi : i < len) : term i ∈ S :=
      not_not.mp (Nat.find_min missing hi)
    have len_pos : 0 < len := by
      by_contra! h
      have el : len = 0 := by omega
      exact off (el ▸ t0 ▸ hp)
    have len_le : len ≤ b := Nat.find_min' missing gap
    let C := (range len).image term
    let T := S \ C
    have Csub : C ⊆ S := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact inside (mem_range.mp hi)
    have pC : p ∈ C := mem_image.mpr ⟨0,mem_range.mpr len_pos,t0⟩
    have pT : p ∉ T := fun h => (mem_sdiff.mp h).2 pC
    have Tsub : T ⊂ S := Finset.ssubset_iff_of_subset (sdiff_subset) |>.mpr ⟨p,hp,pT⟩
    obtain ⟨L, count, valid, prod⟩ := ih T Tsub (fun q h => pr q (mem_sdiff.mp h).1)
    have preserved : T.filter (fun q => (q+1)/2 ∉ T) ⊆
        (S.filter (fun q => (q+1)/2 ∉ S)).erase p := by
      intro q h
      obtain ⟨qT, hpred⟩ := mem_filter.mp h
      obtain ⟨qS,qC⟩ := mem_sdiff.mp qT
      refine mem_erase.mpr ⟨fun eq => pT (eq ▸ qT), mem_filter.mpr ⟨qS, ?_⟩⟩
      intro pred
      have predC : (q+1)/2 ∈ C := by
        by_contra no
        exact hpred (mem_sdiff.mpr ⟨pred,no⟩)
      obtain ⟨i,hi,eq⟩ := mem_image.mp predC
      have qodd := (pr q qS).1.odd_of_ne_two (by have := (pr q qS).2; omega)
      obtain ⟨k,hk⟩ := qodd
      have next : term (i+1) = q := by have := step i; omega
      have il := mem_range.mp hi
      by_cases last : i+1 = len
      · exact off (last ▸ next ▸ qS)
      · exact qC (mem_image.mpr ⟨i+1,mem_range.mpr (by omega),next⟩)
    have pstart : p ∈ S.filter (fun q => (q+1)/2 ∉ S) := by
      refine mem_filter.mpr ⟨hp, fun h => ?_⟩
      have := S.min'_le _ h
      change p ≤ (p+1)/2 at this
      omega
    have fewer := Finset.card_le_card preserved
    have erase_count := Finset.card_erase_add_one pstart
    have length_eq : len-1+1 = len := by omega
    refine ⟨(b,len-1)::L, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hb, by dsimp; omega⟩
      · exact valid x hx
    · have on_chain : (∏ q ∈ C, ((q:ℝ)+1)/q) =
          (2:ℝ)^(len-1)*(b+2)/(2^(len-1)*b+1) := by
        rw [Finset.prod_image (fun _ _ _ _ eq => increasing.injective eq)]
        convert chain_product b (len-1) hb using 1
        rw [length_eq]
        norm_num [term, add_assoc]
      rw [List.map_cons,List.prod_cons,prod,←on_chain, mul_comm]
      exact Finset.prod_sdiff Csub

/-- Outside the two exceptional classes, half of `p+1` is either another
ordinary prime or contains two distinct ordinary primes. Each such factor
can be used by at most one parent. -/
private theorem count_starts (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ S)
    (unique : ∀ p ∈ S, ∀ r ∈ S, ∀ q : ℕ, q.Prime → 3 < q →
      q ∣ p+1 → q ∣ r+1 → p = r)
    (simple : ∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ p+1) :
    (S.filter (fun p => (p+1)/2 ∉ S)).card ≤
      2 * ((S.filter (fun p => 4 ∣ p+1)).card +
           (S.filter (fun p => ¬4 ∣ p+1 ∧ 3 ∣ p+1)).card) := by
  classical
  let G := S.filter (fun p => ¬4 ∣ p+1 ∧ ¬3 ∣ p+1)
  let D := S \ G
  let half (p : ℕ) := (p+1)/2
  let children (p : ℕ) := (half p).primeFactors
  have twice {p : ℕ} (h : p ∈ S) : 2 * half p = p+1 := by
    obtain ⟨j,hj⟩ := (pr p h).1.odd_of_ne_two (by have := (pr p h).2; omega)
    dsimp [half]
    omega
  have child_info {p q : ℕ} (hp : p ∈ G) (hc : q ∈ children p) :
      q.Prime ∧ 3 < q ∧ q ∣ p+1 ∧ q ∈ S := by
    obtain ⟨hS, no4, no3⟩ := mem_filter.mp hp
    have pq := Nat.prime_of_mem_primeFactors hc
    have dv := Nat.dvd_of_mem_primeFactors hc
    change q ∣ half p at dv
    have dh : half p ∣ p+1 := ⟨2, by rw [←twice hS]; omega⟩
    have dp := dv.trans dh
    have gt : 3 < q := by
      have lo := pq.two_le
      by_contra! hi
      have cases : q = 2 ∨ q = 3 := by omega
      rcases cases with rfl | rfl
      · have := twice hS
        omega
      · exact no3 dp
    exact ⟨pq,gt,dp,closed p hS q pq gt dp⟩
  have many {p : ℕ} (hp : p ∈ G) :
      1 + (if half p ∉ S then 1 else 0) ≤ (children p).card := by
    have hpS : p ∈ S := (mem_filter.mp hp).1
    have hlarge := (pr p hpS).2
    have eq := twice hpS
    have mpos : 1 < half p := by omega
    obtain ⟨q,prime,dv⟩ := Nat.exists_prime_and_dvd (show half p ≠ 1 by omega)
    have qchild : q ∈ children p := Nat.mem_primeFactors.mpr ⟨prime,dv,by omega⟩
    by_cases bad : half p ∉ S
    · rw [if_pos bad]
      have ⟨j,hj⟩ := dv
      have jone : j ≠ 1 := by
        rintro rfl
        exact bad (by simpa [hj] using (child_info hp qchild).2.2.2)
      obtain ⟨r,rprime,rd⟩ := Nat.exists_prime_and_dvd jone
      have rc : r ∈ children p := Nat.mem_primeFactors.mpr
        ⟨rprime, hj ▸ dvd_mul_of_dvd_right rd q, by omega⟩
      have distinct : q ≠ r := by
        rintro rfl
        apply simple p hpS q prime (child_info hp qchild).2.1
        rw [←eq, hj]
        exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left q rd) 2
      exact Finset.one_lt_card.mpr ⟨q,qchild,r,rc,distinct⟩
    · simpa [bad] using (Finset.card_pos.mpr ⟨q,qchild⟩ : 0 < (children p).card)
  have disj : (↑G : Set ℕ).PairwiseDisjoint children := by
    intro p hp r hr ne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨pq,gt,dp,_⟩ := child_info hp hq
    exact ne (unique p (mem_filter.mp hp).1 r (mem_filter.mp hr).1 q pq gt dp
      (child_info hr hq').2.2.1)
  have all_children : G.biUnion children ⊆ S := by
    intro q hq
    obtain ⟨p,hp,hc⟩ := Finset.mem_biUnion.mp hq
    exact (child_info hp hc).2.2.2
  have total : G.card + (G.filter (fun p => half p ∉ S)).card ≤ S.card := by
    calc
      _ = ∑ p ∈ G, (1 + if half p ∉ S then 1 else 0) := by rw [sum_add_distrib, sum_boole]; simp
      _ ≤ ∑ p ∈ G, (children p).card := sum_le_sum (fun p hp => many hp)
      _ = (G.biUnion children).card := (Finset.card_biUnion disj).symm
      _ ≤ _ := Finset.card_le_card all_children
  have part := Finset.card_sdiff_add_card_eq_card (show G ⊆ S from filter_subset ..)
  change D.card + G.card = S.card at part
  have starts : S.filter (fun p => (p+1)/2 ∉ S) ⊆ D ∪ G.filter (fun p => half p ∉ S) := by
    intro p hp
    obtain ⟨hS, h⟩ := mem_filter.mp hp
    by_cases regular : p ∈ G
    · exact mem_union_right _ (mem_filter.mpr ⟨regular,h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hS,regular⟩)
  have covers : D ⊆ (S.filter (fun p => 4 ∣ p+1)) ∪
      (S.filter (fun p => ¬4 ∣ p+1 ∧ 3 ∣ p+1)) := by
    intro p hp
    obtain ⟨hS,off⟩ := mem_sdiff.mp hp
    by_cases h4 : 4 ∣ p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨hS,h4⟩)
    · have h3 : 3 ∣ p+1 := by
        by_contra no
        exact off (mem_filter.mpr ⟨hS,h4,no⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hS,h4,h3⟩)
  have hc := (Finset.card_le_card covers).trans (Finset.card_union_le ..)
  have hs := (Finset.card_le_card starts).trans (Finset.card_union_le ..)
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect kernel_balance_one prime_dvd_prime_pow facts)

/-- For unitary perfect numbers whose only repeated odd prime is three,
bounding the counts in the classes 3 modulo 4 and 5 modulo 12 bounds the
entire binary exponent. -/
theorem two_adic_bound_of_residue_counts (K : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      (n.primeFactors.filter (fun p => 3 < p ∧ 4 ∣ p+1)).card +
      (n.primeFactors.filter (fun p => 3 < p ∧ ¬4 ∣ p+1 ∧ 3 ∣ p+1)).card ≤ K →
      padicValNat 2 n ≤ A := by
  classical
  let w (x : ℕ × ℕ) : ℝ := 2^x.2 * (x.1+2) / (2^x.2*x.1+1)
  have weight (x : ℕ × ℕ) (hb : 0 < x.1) :
      1 < w x ∧ w x ≤ 1 + 2 * (x.1 : ℝ)⁻¹ := by
    have bpos : (0:ℝ) < x.1 := by exact_mod_cast hb
    have power : (1:ℝ) ≤ 2^x.2 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have den : (0:ℝ) < 2^x.2 * x.1 + 1 := by positivity
    dsimp [w]
    constructor
    · apply (lt_div_iff₀ den).mpr
      linarith
    · calc
        _ ≤ ((x.1:ℝ)+2)/x.1 := (div_le_div_iff₀ den bpos).mpr (by nlinarith)
        _ = _ := by field_simp
  obtain ⟨B,bound⟩ := bounded_starts w weight (2*K+2) 2
  refine ⟨B, ?_⟩
  intro n unit rep budget
  have nz := unit.2.ne'
  have h2 := two_dvd_of_isUnitaryPerfect unit
  have h3 := (dvd_pow_self 3 two_ne_zero).trans ((rep 3).mpr rfl).2.2
  have epos := Nat.prime_three.factorization_pos_of_dvd nz h3
  have apos := Nat.prime_two.factorization_pos_of_dvd nz h2
  have exp_one (p : ℕ) (hp : p ∈ n.primeFactors) (ne2 : p ≠ 2) (ne3 : p ≠ 3) :
      n.factorization p = 1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    by_contra bad
    exact ne3 ((rep p).mp ⟨prime,ne2,(prime.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  let S := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  have ord : S = n.primeFactors.filter (fun p => 3 < p) := by
    ext p
    simp only [S,mem_filter,mem_erase,mem_singleton]
    constructor
    · rintro ⟨⟨ne2,hp⟩,ne3⟩
      exact ⟨hp, by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega⟩
    · rintro ⟨hp,gt⟩
      exact ⟨⟨by omega,hp⟩,by omega⟩
  have pr (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 < p := by
    rw [ord] at hp
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  obtain ⟨hS, eq⟩ := kernel_balance_one unit (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,nz⟩)
    (by decide) exp_one
  obtain ⟨closed,_,unique,_,_,simple,_,_⟩ := facts hS (prime_dvd_prime_pow Nat.prime_three) eq
  have count := count_starts S pr
    (fun p hp q pq gt dv => closed q pq (by omega) (by simp; omega) p hp dv)
    (fun p hp r hr q pq gt dp dr => unique q pq (by omega) (by simp; omega) p hp r hr dp dr)
    (fun p hp q pq gt => simple q pq (by omega) (by simp; omega) p hp)
  have exceptional : (S.filter (fun p => 4 ∣ p+1)).card +
      (S.filter (fun p => ¬4 ∣ p+1 ∧ 3 ∣ p+1)).card ≤ K := by
    simpa only [ord,filter_filter] using budget
  obtain ⟨L,len,valid,prod⟩ := decompose_chains S pr
  let X := 2^n.factorization 2
  let Y := 3^n.factorization 3
  have hx : 1 < X := Nat.one_lt_pow apos.ne' (by decide)
  have hy : 1 < Y := Nat.one_lt_pow epos.ne' (by decide)
  have en : (X+1)*(1+Y)*(∏ p ∈ S, (p+1)) = 2*X*Y*∏ p ∈ S, p := by
    simpa only [X,Y,S,pow_succ'] using eq
  have er : ((X:ℝ)+1)*(1+(Y:ℝ))*(∏ p ∈ S, ((p:ℝ)+1)) =
      2*(X:ℝ)*Y*∏ p ∈ S, (p:ℝ) := by
    have h := congrArg (fun t : ℕ => (t:ℝ)) en
    push_cast at h
    exact h
  have ratio : (((X:ℝ)+1)/X)*(((Y:ℝ)+1)/Y) * (∏ p ∈ S, ((p:ℝ)+1)/p) = 2 := by
    rw [prod_div_distrib]
    have den : 0 < ∏ p ∈ S, (p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).1.pos)
    have xnz : (X:ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    have ynz : (Y:ℝ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
    field_simp [xnz,ynz,den.ne']
    linear_combination er
  have single (t : ℕ) (ht : 1 < t) : w (t-1,0) = ((t:ℝ)+1)/t := by
    have h := Nat.cast_sub (R := ℝ) (show 1 ≤ t by omega)
    simp only [w,pow_zero,one_mul,h,Nat.cast_one]
    ring_nf
  let all := (X-1,0)::(Y-1,0)::L
  have v : ∀ z ∈ all, 0 < z.1 ∧ z.2 ≤ z.1 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by dsimp; omega, Nat.zero_le _⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by dsimp; omega, Nat.zero_le _⟩
    exact valid z hz
  have full : (all.map w).prod = 2 := by
    change (L.map w).prod = _ at prod
    simpa only [all,List.map_cons,List.prod_cons,single X hx,single Y hy,prod,←mul_assoc] using ratio
  have small := bound all (by dsimp [all]; omega) v full (X-1,0) (by simp [all])
  change X-1 ≤ B at small
  rw [←Nat.factorization_def n Nat.prime_two]
  have lt := Nat.lt_two_pow_self (n := n.factorization 2)
  change n.factorization 2 < X at lt
  omega

/-- Count the ordinary primes congruent to three modulo four. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    7 ∣ n → (¬7 ∣ 1+3^n.factorization 3) →
    (∃! p : ℕ, p.Prime ∧ p ∣ n ∧ 3<p ∧ 7∣p+1 ∧ ¬7*7∣p+1) →
    (n.primeFactors.filter (fun p => 3 < p ∧ 4 ∣ p+1)).card ≤ C

/-- Count the ordinary primes congruent to five modulo twelve. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    7 ∣ n → (¬7 ∣ 1+3^n.factorization 3) →
    (∃! p : ℕ, p.Prime ∧ p ∣ n ∧ 3<p ∧ 7∣p+1 ∧ ¬7*7∣p+1) →
    (n.primeFactors.filter (fun p => 3 < p ∧ ¬4 ∣ p+1 ∧ 3 ∣ p+1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  obtain ⟨A,bound⟩ := two_adic_bound_of_residue_counts (C+D)
  refine ⟨A, ?_⟩
  intro n unit rep five large sieve3 sieve2 seven seed donor
  exact bound n unit rep (Nat.add_le_add
    (hC n unit rep five large sieve3 sieve2 seven seed donor)
    (hD n unit rep five large sieve3 sieve2 seven seed donor))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H2_R2

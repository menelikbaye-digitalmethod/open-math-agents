import OMAStatements.S_mo_510833

namespace OMA.R_mo_510833_R1

private def isPerfectPower (m : ℕ) : Prop :=
  ∃ x a : ℕ, 0 < x ∧ 2 ≤ a ∧ x ^ a = m

/-- The set counts pairs of values, even when a value has more than
one representation as a perfect power. -/
private def representations (k : ℕ) : Set (ℕ × ℕ) :=
  {p | isPerfectPower p.1 ∧ isPerfectPower p.2 ∧ p.2 + k = p.1}

private def oddSquarePair (k d : ℕ) : ℕ × ℕ :=
  (((k / d + d) / 2)^2, ((k / d - d) / 2)^2)

private theorem odd_factor_pair_data {d m : ℕ} (hd : Odd d) (hm : Odd m) (hlt : d < m) :
    let x := (m + d) / 2
    let y := (m - d) / 2
    0 < y ∧ x - y = d ∧ y^2 + d*m = x^2 := by
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨v, rfl⟩ := hd
  have h : v < u := by omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ u by omega)
  dsimp only
  have h₁ : (2 * (v+a) + 1 + (2*v+1)) / 2 = 2*v+a+1 := by omega
  have h₂ : (2 * (v+a) + 1 - (2*v+1)) / 2 = a := by omega
  rw [h₁, h₂]
  exact ⟨by omega, by omega, by ring⟩

private theorem oddPair_certificate {k d : ℕ} (hk : Odd k)
    (hd : d ∣ k) (hlt : d^2 < k) :
    oddSquarePair k d ∈ representations k ∧
      (oddSquarePair k d).1.sqrt - (oddSquarePair k d).2.sqrt = d := by
  have heq := Nat.mul_div_cancel' hd
  have hmod : Odd d ∧ Odd (k/d) := Nat.odd_mul.mp (heq.symm ▸ hk)
  have hm : d < k/d := by
    by_contra! h
    have h' := Nat.mul_le_mul_left d h
    rw [heq, ← pow_two] at h'
    omega
  have ⟨hy, hdiff, hpow⟩ := odd_factor_pair_data hmod.1 hmod.2 hm
  have hx : 0 < (k / d + d) / 2 := by omega
  constructor
  · refine ⟨⟨_, 2, hx, le_rfl, rfl⟩, ⟨_, 2, hy, le_rfl, rfl⟩, ?_⟩
    exact (congrArg (((k / d - d) / 2)^2 + ·) heq.symm).trans hpow
  · simpa [oddSquarePair, Nat.sqrt_eq'] using hdiff

private theorem small_divisor_count_le {k m B : ℕ} (f : ℕ → ℕ × ℕ) (code : ℕ → ℕ)
    (hinj : Function.Injective code)
    (certificate : ∀ d, 0 < d → d ∣ m → d ^ 2 < m →
      f d ∈ representations k ∧ (f d).1.sqrt - (f d).2.sqrt = code d)
    (hB : B ^ 2 < m) (hfin : (representations k).Finite) :
    ((Finset.Icc 1 B).filter (fun d => d ∣ m)).card ≤ (representations k).ncard := by
  let D := (Finset.Icc 1 B).filter fun d => d ∣ m
  have hd (d : ℕ) (h : d ∈ (D : Set ℕ)) :
      f d ∈ representations k ∧ (f d).1.sqrt - (f d).2.sqrt = code d := by
    have ⟨hi, hdiv⟩ := Finset.mem_filter.mp (show d ∈ D from h)
    have ⟨hpos, hle⟩ := Finset.mem_Icc.mp hi
    exact certificate d hpos hdiv ((Nat.pow_le_pow_left hle _).trans_lt hB)
  have hle := Set.ncard_le_ncard_of_injOn (s := (D : Set ℕ)) f
    (fun d h => (hd d h).1) (by
      intro a ha b hb he
      apply hinj
      have h := congrArg (fun x : ℕ × ℕ => x.1.sqrt - x.2.sqrt) he
      rwa [(hd a ha).2, (hd b hb).2] at h) hfin
  simpa only [Set.ncard_coe_finset] using hle

/-- Every positive divisor d at most B gives a distinct square difference
when the odd difference k is larger than B squared. -/
private theorem small_divisors_lower_bound {k B : ℕ} (hk : Odd k) (hB : B^2 < k)
    (hfin : (representations k).Finite) :
    ((Finset.Icc 1 B).filter (fun d => d ∣ k)).card ≤ (representations k).ncard :=
  small_divisor_count_le (oddSquarePair k) id (fun _ _ h => h)
    (fun _ _ hdiv hlt => oddPair_certificate hk hdiv hlt) hB hfin

private def fourSquarePair (m d : ℕ) : ℕ × ℕ :=
  ((m / d + d)^2, (m / d - d)^2)

private theorem fourPair_certificate {m d : ℕ} (hd : 0 < d) (hdvd : d ∣ m)
    (hlt : d^2 < m) :
    fourSquarePair m d ∈ representations (4*m) ∧
      (fourSquarePair m d).1.sqrt - (fourSquarePair m d).2.sqrt = 2*d := by
  have heq := Nat.mul_div_cancel' hdvd
  have hm : d < m/d := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d h
    rw [heq, ← pow_two] at hh
    omega
  have hx : 0 < m/d+d := by omega
  have hy : 0 < m/d-d := by omega
  constructor
  · refine ⟨⟨_, 2, hx, le_rfl, rfl⟩, ⟨_, 2, hy, le_rfl, rfl⟩, ?_⟩
    change (m/d-d)^2 + 4*m = (m/d+d)^2
    calc
      _ = (m/d-d)^2 + 4*(d*(m/d)) := by rw [heq]
      _ = _ := by
        generalize m/d = a at *
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hm)
        rw [show d + v - d = v by omega]
        ring
  · simp only [fourSquarePair, Nat.sqrt_eq']
    omega

/-- For a multiple of four, use the bounded divisors of one quarter of
the difference to construct distinct representations. -/
private theorem small_divisors_lower_bound_four {m B : ℕ} (hB : B^2 < m)
    (hfin : (representations (4*m)).Finite) :
    ((Finset.Icc 1 B).filter (fun d => d ∣ m)).card ≤ (representations (4*m)).ncard :=
  small_divisor_count_le (fourSquarePair m) (fun d => 2 * d) (by
    intro a b h
    change 2 * a = 2 * b at h
    omega)
    (fun _ => fourPair_certificate) hB hfin

/-- Coprimality with a fixed modulus depends only on the remainder. The
quotient and remainder put the initial coprime count under one totient
per block, with one extra block for the endpoint. -/
private theorem coprime_count_bound {modulus : ℕ} (hm : 0 < modulus) (N : ℕ) :
    ((Finset.range (N + 1)).filter (Nat.Coprime modulus)).card ≤
      (N / modulus + 1) * modulus.totient := by
  let S := (Finset.range (N + 1)).filter (Nat.Coprime modulus)
  let R := (Finset.range modulus).filter (Nat.Coprime modulus)
  let T := (Finset.range (N / modulus + 1)).product R
  have h : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun k => (k / modulus, k % modulus))
    · intro k hk
      have ⟨hN, hc⟩ := Finset.mem_filter.mp (show k ∈ S from hk)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right
          (Nat.le_of_lt_succ (Finset.mem_range.mp hN)))
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
      · change modulus.gcd (k % modulus) = 1
        rw [Nat.gcd_comm modulus (k % modulus), ← Nat.gcd_rec]
        exact hc
    · intro a ha b hb he
      have ⟨h₁, h₂⟩ := Prod.mk.inj he
      have da := Nat.mod_add_div a modulus
      have db := Nat.mod_add_div b modulus
      rw [h₁, h₂] at da
      exact da.symm.trans db
  have hc : T.card = (Finset.range (N / modulus + 1)).card * R.card :=
    Finset.card_product (Finset.range (N / modulus + 1)) R
  rw [Finset.card_range] at hc
  exact hc ▸ h

open Filter
open scoped Topology BigOperators

private theorem largePrimeBlock (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ B < p) ∧
      ((∏ p ∈ S, p).totient : ℝ) / (∏ p ∈ S, p : ℕ) ≤ ε := by
  classical
  let f : ℕ → ℝ := Set.indicator {p | p.Prime} (fun n => 1 / (n : ℝ))
  have hf (n : ℕ) : 0 ≤ f n := by
    apply Set.indicator_nonneg
    intro p hp
    positivity
  have hlim : Tendsto (fun n : ℕ => ∑ p ∈ Finset.range n, f p) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp not_summable_one_div_on_primes
  let base := ∑ p ∈ Finset.range (B + 1), f p
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hlim (base - Real.log ε))
  let n := max N (B + 1)
  let S := (Finset.Ico (B + 1) n).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ B < p := by
    have h := Finset.mem_filter.mp hp
    exact ⟨h.2, (Finset.mem_Ico.mp h.1).1⟩
  refine ⟨S, hS, ?_⟩
  have hsum : -Real.log ε ≤ ∑ p ∈ S, 1 / (p : ℝ) := by
    have htail : (∑ p ∈ S, 1 / (p : ℝ)) = (∑ p ∈ Finset.range n, f p) - base := by
      rw [← Finset.sum_Ico_eq_sub _ (le_max_right N (B + 1))]
      simp only [S, Finset.sum_filter, f, Set.indicator, Set.mem_ofPred_eq]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.Prime <;> simp [hx]
    rw [htail]
    have hbig := hN n (le_max_left N (B + 1))
    linarith
  have hcross :
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤ Real.exp (-∑ p ∈ S, 1 / (p : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (hS p hp).1.one_le
      exact sub_nonneg.mpr (div_le_one_of_le₀ hp' (by positivity))
    · intro p hp
      have h := Real.add_one_le_exp (-(1 / (p : ℝ)))
      simpa only [neg_add_eq_sub] using h
  let M := ∏ p ∈ S, p
  have hM : 0 < M := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hfact : M.primeFactors = S := Nat.primeFactors_prod (fun p hp => (hS p hp).1)
  have he := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
  push_cast at he
  rw [hfact] at he
  simp only [← one_div] at he
  change (M.totient : ℝ) / (M : ℝ) ≤ ε
  calc
    _ = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by rw [he, mul_div_cancel_left₀ _ (by positivity : (M : ℝ) ≠ 0)]
    _ ≤ Real.exp (-∑ p ∈ S, 1 / (p : ℝ)) := hcross
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

private theorem primeBlocks (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∃ S : Fin r → Finset ℕ,
      (∀ i p, p ∈ S i → p.Prime ∧ p ≤ B) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      ∀ i, ((∏ p ∈ S i, p).totient : ℝ) / (∏ p ∈ S i, p : ℕ) ≤ ε := by
  induction r with
  | zero =>
    refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ r ih =>
    obtain ⟨B, S, hS, hdis, hratio⟩ := ih
    obtain ⟨T, hT, hTratio⟩ := largePrimeBlock B hε
    let blocks : Fin (r + 1) → Finset ℕ := Fin.cases T S
    refine ⟨max B (T.sup id), blocks, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro p hp
        change p ∈ T at hp
        exact ⟨(hT p hp).1, (Finset.le_sup (f := id) hp).trans (le_max_right _ _)⟩
      · intro p hp
        change p ∈ S j at hp
        exact ⟨(hS j p hp).1, (hS j p hp).2.trans (le_max_left _ _)⟩
    · intro i j hij
      let separate (j : Fin r) : Disjoint T (S j) := by
        apply Finset.disjoint_left.mpr
        intro p hp hq
        exact (not_le_of_gt (hT p hp).2) (hS j p hq).2
      refine Fin.cases ?_ (fun i => ?_) i j hij
      · intro j
        refine Fin.cases ?_ (fun j _ => separate j) j
        intro h
        exact (h rfl).elim
      · intro j
        refine Fin.cases (fun _ => (separate i).symm) (fun j h => ?_) j
        exact hdis (fun h' => h (congrArg Fin.succ h'))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hTratio
      · exact hratio j

private def blockProduct {r : ℕ} (S : Fin r → Finset ℕ) (j : Fin r) : ℕ :=
  ∏ p ∈ S j, p

private theorem blockProduct_pos {r B : ℕ} {S : Fin r → Finset ℕ}
    (hS : ∀ i p, p ∈ S i → p.Prime ∧ p ≤ B) (j : Fin r) :
    0 < blockProduct S j :=
  Finset.prod_pos fun p hp => (hS j p hp).1.pos

private theorem blockCoprime_of_misses {r B m : ℕ} {S : Fin r → Finset ℕ}
    (hS : ∀ i p, p ∈ S i → p.Prime ∧ p ≤ B) {j : Fin r}
    (hmiss : ∀ p ∈ S j, ¬ p ∣ m) : (blockProduct S j).Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have hmem : p ∈ (blockProduct S j).primeFactors :=
    hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_left _ _)) (Nat.ne_of_gt (blockProduct_pos hS j))
  have he : (blockProduct S j).primeFactors = S j :=
    Nat.primeFactors_prod fun p hp => (hS j p hp).1
  exact hmiss p (he ▸ hmem) (hd.trans (Nat.gcd_dvd_right _ _))

private theorem misses_of_few_divisors {r B m : ℕ} {S : Fin r → Finset ℕ}
    (hS : ∀ i p, p ∈ S i → p.Prime ∧ p ≤ B)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hfew : ((Finset.Icc 1 B).filter (fun d => d ∣ m)).card < r) :
    ∃ j, (blockProduct S j).Coprime m := by
  classical
  by_contra hn
  have hit : ∀ j, ∃ p ∈ S j, p ∣ m := by
    intro j
    by_contra! hm
    exact hn ⟨j, blockCoprime_of_misses hS hm⟩
  choose p hp hdvd using hit
  have hcard : (Finset.univ : Finset (Fin r)).card ≤
      ((Finset.Icc 1 B).filter (fun d => d ∣ m)).card := by
    apply Finset.card_le_card_of_injOn p
    · intro j _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (hS j _ (hp j)).2⟩, hdvd j⟩
      exact (hS j _ (hp j)).1.one_le
    · intro i hi j hj he
      by_contra h
      exact Finset.disjoint_left.mp (hdis h) (hp i) (he.symm ▸ hp j)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private noncomputable def outsideCount (i N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter
    (fun k => k % 4 ≠ 2 ∧ (representations k).ncard = i)).card

private theorem fourCoprime_count_le (M N : ℕ) :
    ((Finset.range (N+1)).filter (fun k => k % 4 = 0 ∧ M.Coprime (k/4))).card ≤
      ((Finset.range (N+1)).filter (Nat.Coprime M)).card := by
  apply Finset.card_le_card_of_injOn (fun k => k/4)
  · intro k hk
    have ⟨hn, _, hc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hc⟩
    have := Finset.mem_range.mp hn
    change k / 4 < N + 1
    omega
  · intro a ha b hb h
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    have h' : a / 4 = b / 4 := h
    omega

private theorem outsideCount_le {i B : ℕ} {S : Fin (i+1) → Finset ℕ}
    (hS : ∀ j p, p ∈ S j → p.Prime ∧ p ≤ B)
    (hdis : Pairwise (fun a b => Disjoint (S a) (S b)))
    (hfin : ∀ k : ℕ, 0 < k → (representations k).Finite) (N : ℕ) :
    outsideCount i N ≤ 4*B^2 +
      2 * ∑ j : Fin (i+1), (N / blockProduct S j + 1) * (blockProduct S j).totient := by
  classical
  let A (j : Fin (i+1)) :=
    (Finset.range (N+1)).filter (Nat.Coprime (blockProduct S j))
  let E (j : Fin (i+1)) :=
    (Finset.range (N+1)).filter (fun k => k % 4 = 0 ∧ (blockProduct S j).Coprime (k/4))
  let small := Finset.Icc 1 (4*B^2)
  let bad := (Finset.Icc 1 N).filter (fun k => k % 4 ≠ 2 ∧ (representations k).ncard = i)
  have covers : bad ⊆ small ∪ Finset.univ.biUnion A ∪ Finset.univ.biUnion E := by
    intro k hk
    obtain ⟨hk, hmod, hnum⟩ := Finset.mem_filter.mp hk
    obtain ⟨hpos, hu⟩ := Finset.mem_Icc.mp hk
    have hrange : k ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    by_cases hsmall : k ≤ 4 * B^2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpos, hsmall⟩))
    · by_cases hodd : Odd k
      · have hbound : B^2 < k := by omega
        have hcount := small_divisors_lower_bound hodd hbound (hfin k hpos)
        have hfew : ((Finset.Icc 1 B).filter (fun d => d ∣ k)).card < i+1 := by omega
        obtain ⟨j, hc⟩ := misses_of_few_divisors hS hdis hfew
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hrange, hc⟩⟩))
      · have hm2 : k % 2 = 0 := by rw [Nat.odd_iff] at hodd; omega
        have hm4 : k % 4 = 0 := by omega
        have hmul : 4 * (k/4) = k := by omega
        have hbound : B^2 < k/4 := by omega
        have hcount := small_divisors_lower_bound_four hbound (hfin (4*(k/4)) (by omega))
        rw [hmul] at hcount
        have hfew : ((Finset.Icc 1 B).filter (fun d => d ∣ k/4)).card < i+1 := by omega
        obtain ⟨j, hc⟩ := misses_of_few_divisors hS hdis hfew
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hrange, hm4, hc⟩⟩)
  let c (j : Fin (i+1)) := (N / blockProduct S j + 1) * (blockProduct S j).totient
  have hA (j : Fin (i+1)) : (A j).card ≤ c j :=
    coprime_count_bound (blockProduct_pos hS j) N
  have hE (j : Fin (i+1)) : (E j).card ≤ c j :=
    (fourCoprime_count_le (blockProduct S j) N).trans (hA j)
  have hAu : (Finset.univ.biUnion A).card ≤ ∑ j, c j :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hA j)
  have hEu : (Finset.univ.biUnion E).card ≤ ∑ j, c j :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hE j)
  have hsmall : small.card = 4 * B^2 := by simp [small]
  have hsum := (Finset.card_le_card covers).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change bad.card ≤ 4 * B^2 + 2 * ∑ j, c j
  rw [hsmall] at hsum
  omega

private theorem block_count_cast {M N : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : (M.totient : ℝ) / M ≤ δ) :
    (((N / M + 1) * M.totient : ℕ) : ℝ) ≤ (N : ℝ) * δ + M.totient := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hd : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    apply (le_div_iff₀ hM').mpr
    exact_mod_cast Nat.div_mul_le_self N M
  push_cast
  calc
    _ = ((N / M : ℕ) : ℝ) * M.totient + M.totient := by ring
    _ ≤ (N : ℝ) / M * M.totient + M.totient := by gcongr
    _ = (N : ℝ) * ((M.totient : ℝ) / M) + M.totient := by ring
    _ ≤ (N : ℝ) * δ + M.totient := by gcongr

private theorem outsideFrequency_zero
    (hfin : ∀ k : ℕ, 0 < k → (representations k).Finite) (i : ℕ) :
    Tendsto (fun N : ℕ => (outsideCount i N : ℝ) / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (8 * ((i : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B, S, hS, hdis, hratio⟩ := primeBlocks (i+1) hδ
  let C : ℝ := ((4*B^2 : ℕ) : ℝ) + 2 * ∑ j : Fin (i+1), ((blockProduct S j).totient : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2*C/ε)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N from (show 0 < 1 by decide).trans_le
      ((le_max_left 1 N₀).trans hN))
  have hlarge : 2*C/ε < (N : ℝ) :=
    hN₀.trans_le (by exact_mod_cast ((le_max_right 1 N₀).trans hN))
  have hC : C < (N : ℝ) * ε / 2 := by
    linarith [(div_lt_iff₀ hε).mp hlarge]
  have hscale : ((i : ℝ) + 1) * δ = ε / 8 := by
    dsimp [δ]
    field_simp
  have hsum :
      ∑ j : Fin (i+1), (((N / blockProduct S j + 1) * (blockProduct S j).totient : ℕ) : ℝ) ≤
        (N : ℝ) * (ε/8) + ∑ j : Fin (i+1), ((blockProduct S j).totient : ℝ) := by
    calc
      _ ≤ ∑ j : Fin (i+1), ((N : ℝ) * δ + ((blockProduct S j).totient : ℝ)) :=
        Finset.sum_le_sum (fun j _ => block_count_cast (blockProduct_pos hS j) (hratio j))
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [show ((i : ℝ) + 1) * ((N : ℝ) * δ) = (N : ℝ) * (((i : ℝ) + 1) * δ) by ring, hscale]
  have hcnt := outsideCount_le hS hdis hfin N
  have hcnt' : (outsideCount i N : ℝ) ≤ ((4*B^2 : ℕ) : ℝ) +
      2 * ∑ j : Fin (i+1), (((N / blockProduct S j + 1) * (blockProduct S j).totient : ℕ) : ℝ) := by
    exact_mod_cast hcnt
  have hnonneg : 0 ≤ (outsideCount i N : ℝ) / (N : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  apply (div_lt_iff₀ hNpos).mpr
  have hmul : 0 < (N : ℝ) * ε := mul_pos hNpos hε
  dsimp [C] at hC
  nlinarith

private noncomputable def frequency (i N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter (fun k => (representations k).ncard = i)).card : ℝ) / N

private noncomputable def residueCount (i N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter
    (fun k => k % 4 = 2 ∧ (representations k).ncard = i)).card

private noncomputable def residueFrequency (i N : ℕ) : ℝ := (residueCount i N : ℝ) / N

private theorem frequency_eq (i N : ℕ) :
    frequency i N = residueFrequency i N + (outsideCount i N : ℝ) / N := by
  classical
  let A := (Finset.Icc 1 N).filter (fun k => (representations k).ncard = i)
  have hc := Finset.card_filter_add_card_filter_not (s := A) (fun k : ℕ => k % 4 = 2)
  have h : residueCount i N + outsideCount i N = A.card := by
    simpa [residueCount, outsideCount, A, Finset.filter_filter, and_comm] using hc
  change (A.card : ℝ) / N = (residueCount i N : ℝ) / N + (outsideCount i N : ℝ) / N
  rw [← add_div, ← h, Nat.cast_add]

/-- Zero representations among shifts congruent to two modulo four. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → (representations k).Finite) →
    ∃ d : ℝ, 0 < d ∧ Tendsto (residueFrequency 0) atTop (𝓝 d)

/-- Each positive representation count among shifts congruent to two modulo four. -/
def H2 : Prop :=
  (∀ k : ℕ, 0 < k → (representations k).Finite) →
    ∀ i : ℕ, 0 < i → ∃ d : ℝ, 0 < d ∧ Tendsto (residueFrequency i) atTop (𝓝 d)

theorem main : H1 → H2 → type_of% @OMA.S_mo_510833.main := by
  intro h₁ h₂ hfin i
  have h : ∃ d : ℝ, 0 < d ∧ Tendsto (residueFrequency i) atTop (𝓝 d) := by
    by_cases hi : i = 0
    · subst i
      exact h₁ hfin
    · exact h₂ hfin i (Nat.pos_of_ne_zero hi)
  obtain ⟨d, hd, hlim⟩ := h
  refine ⟨d, hd, ?_⟩
  change Tendsto (frequency i) atTop (𝓝 d)
  rw [show frequency i = (fun N => residueFrequency i N + (outsideCount i N : ℝ) / N) from
    funext (frequency_eq i)]
  simpa only [add_zero] using hlim.add (outsideFrequency_zero hfin i)

end OMA.R_mo_510833_R1

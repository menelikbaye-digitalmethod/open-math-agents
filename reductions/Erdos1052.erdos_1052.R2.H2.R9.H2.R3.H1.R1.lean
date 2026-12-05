import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    3 ∣ c → ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ((S.filter (fun p => ¬ 3 ∣ 1+p)).image (fun p : ℕ => (1+p).factorization 2)).card ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    3 ∣ c → ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ t : ℕ, (S.filter (fun p => ¬ 3 ∣ 1+p ∧ (1+p).factorization 2 = t)).card ≤ B

-- The bounded-length ratio argument and valuation estimates are adapted from
-- Erdos1052 R2.H2.R1.H3.R2, including its demand counts from R2.H2.R3.
/-- Along a strictly increasing sequence, only finitely many terms can be
products of k reciprocal shifts. Dickson's lemma applies to the k denominators. -/
theorem finite_fixed_length_ratios (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ j, 0 < v j) ∧
      f a = ∏ j, (1 + 1 / (v j : ℚ))}.Finite := by
  classical
  by_contra hi
  obtain ⟨g, hg, h⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨a, ha, hNa⟩ := (Set.Infinite.exists_gt hi N)
    exact ⟨a, hNa, ha⟩)
  choose v hv heq using h
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    refine Finset.prod_le_prod (fun t _ => by positivity) fun t _ => ?_
    have hpos : 0 < (v i t : ℚ) := by exact_mod_cast hv i t
    have hden : (v i t : ℚ) ≤ (v j t : ℚ) := by exact_mod_cast hle t
    exact add_le_add_right (one_div_le_one_div_of_le hpos hden) _
  exact (hf (hg hij)).not_ge (by simpa only [heq] using hprod)

/-- A fixed upper bound on the number of positive terms suffices.
The values of individual denominators may grow without bound. -/
private theorem finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (1 + 1 / (p : ℚ))}.Finite := by
  classical
  apply (Set.finite_iUnion (fun k : Fin (B+1) => finite_fixed_length_ratios k.val hf)).subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let k : Fin (B+1) := ⟨S.card, by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k, S.orderEmbOfFin rfl, fun j => hpos _ (S.orderEmbOfFin_mem rfl j), ?_⟩
  rw [heq]
  conv_lhs => rw [← S.map_orderEmbOfFin_univ (k := S.card) rfl, Finset.prod_map]
  rfl

/-- The balance in a fixed core makes the required ratio strictly increasing with a. -/
private theorem strictMono_core_ratio {K c : ℕ} (hc : 0 < c) (hK : 0 < K) :
    StrictMono (fun a : ℕ => (2*(c:ℚ)/(K:ℚ)) * (2:ℚ)^a / (2^a+1)) := by
  intro i j hij
  have hpow : (2:ℚ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hcoef : 0 < 2*(c:ℚ)/(K:ℚ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hpow hcoef]

private theorem product_valuation (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p∈S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

/-- The number of shifts divisible by a given prime is limited by its supply in c and S. -/
private theorem demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) {p : ℕ} (prime : p.Prime) :
    (S.filter (fun q => p ∣ d q)).card ≤ c.factorization p + (if p∈S then 1 else 0) := by
  classical
  have hS := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have hD := Finset.prod_ne_zero_iff.mpr hd
  have val := (Nat.factorization_le_iff_dvd hD (mul_ne_zero hc hS)).mpr balance p
  rw [Nat.factorization_mul hc hS, Finsupp.add_apply,
    product_valuation S hp,
    Nat.factorization_prod hd, Finsupp.finsetSum_apply] at val
  apply le_trans _ val
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro q hq
  split_ifs with h
  · exact (prime.dvd_iff_one_le_factorization (hd q hq)).mp h
  · omega

/-- Translate the balanced product into the increasing rational ratio. -/
private theorem ratio_of_balance {c K a : ℕ} {S : Finset ℕ}
    (hK : 0 < K) (pos : ∀ p ∈ S, 0 < p)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (2*(c:ℚ)/(K:ℚ))*(2:ℚ)^a/(2^a+1) = ∏ p ∈ S, (1+1/(p:ℚ)) := by
  have hcast : ((2:ℚ)^a+1)*K*(∏ p ∈ S, (1+(p:ℚ))) =
      2*(2^a*(c:ℚ))*(∏ p ∈ S, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) bal
  have hden : (∏ p ∈ S, (p:ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (pos p hp).ne')
  have hpterm (p : ℕ) (hp : p ∈ S) : 1+1/(p:ℚ) = (1+p)/(p:ℚ) := by
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
    ring
  rw [Finset.prod_congr rfl hpterm, Finset.prod_div_distrib]
  have hnK : (K:ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hseed : (2:ℚ)^a+1 ≠ 0 := by positivity
  field_simp [hnK, hden, hseed]
  linarith only [hcast]


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3.H1 := by
  classical
  intro h₁ h₂ c hc powerful h3
  obtain ⟨L, hL⟩ := h₁ c hc powerful h3
  obtain ⟨M, hM⟩ := h₂ c hc powerful h3
  let K := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hK : 0 < K := Finset.prod_pos fun _ _ => by omega
  apply (finite_bounded_support_ratios (c.factorization 3 + 1 + L*M)
    (strictMono_core_ratio hc.pos hK)).subset
  rintro a ⟨⟨ho, restriction⟩, ha, S, hcard, hsub, hs, eq⟩
  specialize hL a ho restriction ha S hcard hsub hs eq
  specialize hM a ho restriction ha S hcard hsub hs eq
  let T := (S.filter (fun p => ¬ 3 ∣ 1+p)).image (fun p => (1+p).factorization 2)
  let F := fun t : ℕ => S.filter (fun p => ¬ 3 ∣ 1+p ∧ (1+p).factorization 2 = t)
  have cover : S ⊆ S.filter (fun p => 3 ∣ 1+p) ∪ T.biUnion F := by
    intro p hp
    by_cases h : 3 ∣ 1+p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,h⟩),
        Finset.mem_filter.mpr ⟨hp,h,rfl⟩⟩
  have tail : (T.biUnion F).card ≤ L*M := calc
    _ ≤ ∑ t ∈ T, (F t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, M := Finset.sum_le_sum fun t _ => hM t
    _ = T.card*M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hL
  have dv : (∏ p ∈ S, (1+p)) ∣ (2*(2^a*c))*∏ p ∈ S,p := by
    rw [← eq]
    exact dvd_mul_left _ _
  have hcpos := hc.pos
  have budget := demand_budget (by positivity : 2*(2^a*c) ≠ 0)
    (fun p hp => (hs p hp).1) (fun (p : ℕ) (_ : p ∈ S) => (by omega : 1+p ≠ 0)) dv (by norm_num : Nat.Prime 3)
  have v : (2*(2^a*c)).factorization 3 = c.factorization 3 := by
    rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hc.pos.ne', Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.prime_two.factorization, Finsupp.single_apply]
    simp
  rw [v] at budget
  have cap : (S.filter (fun p => 3 ∣ 1+p)).card ≤ c.factorization 3 + 1 := by
    split_ifs at budget <;> omega
  have bound := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add cap tail))
  rw [Core42255027.sigma_power_two_times (by omega) hc hc.pos.ne'] at eq
  exact ⟨S, bound, fun p hp => (hs p hp).1.pos, ratio_of_balance hK (fun p hp => (hs p hp).1.pos) eq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H1_R1

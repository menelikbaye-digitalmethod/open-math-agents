import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, 5 ≤ a → (c = 3^7*139^2 → 4 ∣ a) →
      ∀ k t : ℕ, 0 < k → Odd t → a = 2^k*t →
        let p := (Nat.fermatNumber k).minFac
        let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
        ¬ p ∣ c → ∀ r : ℕ, 2^a+1 = p*r → ¬ p ∣ r*C →
          ∀ U : Finset ℕ, 3 ≤ U.card → p ∉ U →
            (∀ q ∈ U, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) →
            r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) →
            (U.filter (fun q => q ∣ r)).card ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, 5 ≤ a → (c = 3^7*139^2 → 4 ∣ a) →
      ∀ k t : ℕ, 0 < k → Odd t → a = 2^k*t →
        let p := (Nat.fermatNumber k).minFac
        let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
        ¬ p ∣ c → ∀ r : ℕ, 2^a+1 = p*r → ¬ p ∣ r*C →
          ∀ U : Finset ℕ, 3 ≤ U.card → p ∉ U →
            (∀ q ∈ U, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) →
            r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) →
            (U.filter (fun q => ¬ q ∣ r)).card ≤ B

-- The bounded-support ratio lemmas are from Erdos1052 R2.H2.R9.H2.R1.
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

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3.H2 := by
  classical
  intro seed rest c hc powerful
  obtain ⟨M, hm⟩ := seed c hc powerful
  obtain ⟨N, hn⟩ := rest c hc powerful
  let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hC : 0 < C := Finset.prod_pos fun _ _ => by omega
  apply (finite_bounded_support_ratios (M+N+1) (strictMono_core_ratio hc.pos hC)).subset
  rintro a ⟨ha,hs,k,t,hk,ht,hat,hd,r,hr,clean,U,hcard,np,hU,bal⟩
  let p := (Nat.fermatNumber k).minFac
  have hp : p.Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one k)
  have odd := hp.odd_of_ne_two ((Nat.odd_fermatNumber k).ne_two_of_dvd_nat (Nat.minFac_dvd _))
  have half : 1+p = 2*((1+p)/2) := by obtain ⟨j,hj⟩ := odd; omega
  have small := hm a ha hs k t hk ht hat hd r hr clean U hcard np hU bal
  have large := hn a ha hs k t hk ht hat hd r hr clean U hcard np hU bal
  have partition := Finset.card_filter_add_card_filter_not (s := U) (p := fun q => q ∣ r)
  have bound : U.card ≤ M+N := by omega
  have pos : ∀ q ∈ insert p U, 0 < q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hp.pos
    · exact (hU q h).1.pos
  refine ⟨insert p U, ?_, pos, ratio_of_balance hC pos ?_⟩
  · rw [Finset.card_insert_of_notMem np]
    omega
  · change r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) at bal
    rw [Finset.prod_insert np, Finset.prod_insert np, hr]
    change p*r*C*((1+p)*(∏ q ∈ U, (1+q))) = 2*(2^a*c)*(p*(∏ q ∈ U, q))
    rw [half]
    linear_combination 2*p*bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R1

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! For a large 2-adic valuation, the leaf product bound forces 3 to divide n.
The parity of that valuation then determines whether a simple odd prime supplies the factor 3.
Credit: @Rexarrior. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg tail_bound zleaf_bound)

private theorem oneFiveLeafSize {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (hform : q + 1 = 2 ^ k * 5) : q = 19 ∨ 79 ≤ q := by
  by_cases hlarge : 4 ≤ k
  · right
    have hpow : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlarge
    norm_num at hpow
    omega
  · interval_cases k
    · norm_num at hform
      have heq : q = 9 := by omega
      subst q
      norm_num at hq
    · norm_num at hform
      exact Or.inl (by omega)
    · norm_num at hform
      have heq : q = 39 := by omega
      subst q
      norm_num at hq

private theorem oneFiveLeafSpacing {q r k l : ℕ} (hq : q + 1 = 2 ^ k * 5)
    (hr : r + 1 = 2 ^ l * 5) (hlt : q < r) : 2 * q + 1 ≤ r := by
  have hkl : k < l := by
    by_contra h
    have hpow : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpow : 2 ^ (k + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hkl
  rw [pow_succ] at hpow
  omega

theorem fiveLeafBound (L : Finset ℕ) (hprime : ∀ q ∈ L, q.Prime)
    (hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (2500 : ℚ) / 1881 := by
  classical
  let B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let multipleFives (q : ℕ) : Prop := ∃ k j, 1 ≤ k ∧ 2 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j
  let Q := L.filter (fun q => ¬ multipleFives q)
  change ∏ q ∈ L, B q ≤ _
  have hmultiple : ∏ q ∈ L.filter multipleFives, B q ≤ (25 : ℚ) / 22 := by
    have h := zleaf_bound (z := 5) (by norm_num) 2 (by norm_num) (L.filter multipleFives)
      (fun q hq => (Finset.mem_filter.mp hq).2)
    exact h.trans (by norm_num)
  have hsingle : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 5 := by
    intro q hq
    obtain ⟨hqL, hqnot⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hk, hj, heq⟩ := hform q hqL
    have hjone : j = 1 := by
      by_contra hne
      exact hqnot ⟨k, j, hk, by omega, heq⟩
    exact ⟨k, hk, by simpa [hjone] using heq⟩
  have htail : ∏ q ∈ Q.erase 19, B q ≤ (80 : ℚ) / 76 := by
    have h := tail_bound (Q.erase 19).card (Q.erase 19) 79 rfl (by norm_num)
      (fun q hq => by
        have hqQ := Finset.mem_of_mem_erase hq
        obtain ⟨k, hk, heq⟩ := hsingle q hqQ
        exact (oneFiveLeafSize (hprime q (Finset.mem_filter.mp hqQ).1) hk heq).resolve_left
          (Finset.ne_of_mem_erase hq))
      (fun q hq r hr hlt => by
        obtain ⟨_, _, hqform⟩ := hsingle q (Finset.mem_of_mem_erase hq)
        obtain ⟨_, _, hrform⟩ := hsingle r (Finset.mem_of_mem_erase hr)
        exact oneFiveLeafSpacing hqform hrform hlt)
    exact h.trans (by norm_num)
  have hQ : ∏ q ∈ Q, B q ≤ (20 : ℚ) / 18 * (80 / 76) := by
    by_cases h19 : 19 ∈ Q
    · rw [← Finset.mul_prod_erase Q B h19]
      have h19B : B 19 = (20 : ℚ) / 18 := by norm_num [B]
      rw [h19B]
      exact mul_le_mul_of_nonneg_left htail (by norm_num)
    · rw [Finset.erase_eq_of_notMem h19] at htail
      exact htail.trans (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L multipleFives B]
  calc
    _ ≤ (25 : ℚ) / 22 * ((20 : ℚ) / 18 * (80 / 76)) :=
      mul_le_mul hmultiple hQ
        (Finset.prod_nonneg fun q hq => B_nonneg (hprime q (Finset.mem_filter.mp hq).1).one_lt.le)
        (by norm_num)
    _ = (2500 : ℚ) / 1881 := by norm_num


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem three_not_dvd_even_seed {x m : ℕ}
    (hx : x ^ 2 % 3 = 1) (hm : Even m) : ¬ 3 ∣ x ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hpow : x ^ (k + k) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod, hx]
    norm_num
  have hsum : (x ^ (k + k) + 1) % 3 = 2 := by
    rw [Nat.add_mod, hpow]
  omega

theorem odd_no_three_consumer {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : Odd a) : ∀ p ∈ P, p % 3 ≠ 2 := by
  obtain ⟨_, _, _, hno, _, _, _, _⟩ := facts hP (hK5 e) E
  have hseed := three_dvd_two_pow_add_one (Nat.odd_iff.mp ha)
  intro p hp hmod
  exact hno 3 Nat.prime_three (by decide) (by decide) hseed p hp (by omega)

theorem even_unique_three_consumer {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : Even a) (he : Even e) (h3 : 3 ∈ P) :
    ∃! p, p ∈ P ∧ p % 3 = 2 := by
  have haSeed := three_not_dvd_even_seed (x := 2) (by decide) ha
  have heSeed : ¬ 3 ∣ 1 + 5 ^ e := by
    simpa [add_comm] using three_not_dvd_even_seed (x := 5) (by decide) he
  have hdiv : 3 ∣ (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h3).mul_left _
  have hprod : 3 ∣ ∏ p ∈ P, (p + 1) := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdiv with hseed | hprod
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hseed with h | h
      · exact (haSeed h).elim
      · exact (heSeed h).elim
    · exact hprod
  obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hprod
  obtain ⟨_, _, huniq, _, _, _, _, _⟩ := facts hP (hK5 e) E
  refine ⟨p, ⟨hp, by omega⟩, ?_⟩
  rintro q ⟨hq, hqmod⟩
  exact huniq 3 Nat.prime_three (by decide) (by decide) q hq p hp (by omega) hpd

private theorem three_forced
    (pure : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2^k * 5^j) →
      (∏ q ∈ L, (((q:ℚ)+1)/(q-1))) ≤ (25/22)*(20/18)*(80/76))
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : 8 ≤ padicValNat 2 n) (he : 4 ≤ n.factorization 5) : 3 ∣ n := by
  classical
  by_contra hn
  obtain ⟨hp, _, E⟩ := setup h hs
  let B := fun (p : ℕ) => ((p:ℚ)+1)/(p-1)
  obtain ⟨L, hsub, hleaf, hprod⟩ := master_gen hp (hK5 _) (by positivity) E B
    (fun p h => ⟨one_add_le_B (hp p h).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  let M := fun (p : ℕ) => ∃ k : ℕ, p+1 = 2^k
  let C := fun (p : ℕ) => if p = 3 then (1:ℚ) else B p
  have ne3 : ∀ q ∈ L, q ≠ 3 := by
    intro q hq rfl
    exact hn (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp (hsub hq)).1).2)
  have hmer := mersenne_bound C (L.filter M)
    (fun q hq => (hp q (hsub (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => by
      have hqL := (Finset.mem_filter.mp hq).1
      simp only [C, if_neg (ne3 q hqL), B, le_refl, and_true]
      have hh : (2:ℚ) ≤ q := by exact_mod_cast (hp q (hsub hqL)).1.two_le
      exact div_pos (by linarith) (by linarith))
    (by norm_num [C,B])
  have eqprod : (∏ q ∈ L.filter M, B q) = ∏ q ∈ L.filter M, C q :=
    Finset.prod_congr rfl (fun q hq => by simp [C,ne3 q (Finset.mem_filter.mp hq).1])
  rw [← eqprod] at hmer
  have mersenneConst : C 3 * C 7 * C 31 * C 127 * (2048 / 2047) = 8388608 / 5803245 := by norm_num [C,B]
  rw [mersenneConst] at hmer
  have hrest := pure (L.filter (fun q => ¬ M q))
    (fun q hq => hp q (hsub (Finset.mem_filter.mp hq).1))
    (fun q hq => by
      obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hq
      exact zleaf_form Nat.prime_five (by decide) (hp q (hsub hl)).1 (hp q (hsub hl)).2 (hleaf q hl) hm)
  have hmul := mul_le_mul hmer hrest
    (by apply Finset.prod_nonneg; intro q hq; exact B_nonneg (hp q (hsub (Finset.mem_filter.mp hq).1)).1.pos) (by norm_num)
  change (∏ q ∈ L.filter M, B q) * (∏ q ∈ L.filter (fun q => ¬ M q), B q) ≤ _ at hmul
  rw [Finset.prod_filter_mul_prod_filter_not] at hmul
  have h2 : (256 : ℚ) ≤ 2 ^ padicValNat 2 n := by
    calc (256 : ℚ) = 2^8 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  have h5 : (625 : ℚ) ≤ 5 ^ n.factorization 5 := by
    calc (625 : ℚ) = 5^4 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
  push_cast at hprod
  have heq : (1 + 5^(n.factorization 5) : ℚ)/5^(n.factorization 5) = 1+1/5^(n.factorization 5) := by field_simp; ring
  rw [heq] at hprod
  have x := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256) h2
  have y := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<625) h5
  have b := mul_le_mul (add_le_add_left x (1:ℚ)) (add_le_add_left y (1:ℚ)) (by positivity) (by norm_num)
  have c := mul_le_mul b hmul (by apply Finset.prod_nonneg; intro q hq; exact B_nonneg (hp q (hsub hq)).1.pos) (by norm_num)
  linarith

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    3 ∣ n → Odd (padicValNat 2 n) → (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))), p % 3 ≠ 2) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    3 ∣ n → Even (padicValNat 2 n) → (∃! p, p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))) ∧ p % 3 = 2) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 8 (max A B), ?_⟩
  intro n h hs he hev hd ho h14 hr
  by_cases ha : 8 ≤ padicValNat 2 n
  · have h3 := three_forced (fun L hp hf => by
      have hh := fiveLeafBound L (fun q hq => (hp q hq).1) hf
      convert hh using 1; norm_num) h hs ha (by omega : 4 ≤ n.factorization 5)
    obtain ⟨hp, _, E⟩ := setup h hs
    rcases Nat.even_or_odd (padicValNat 2 n) with hEven | hOdd
    · have hn : n ≠ 0 := by intro hh; subst n; simp at he
      have hm : 3 ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))) := by
        simp [Nat.mem_primeFactors, Nat.prime_three, h3, hn]
      have := hB n h hs he hev hd ho h14 hr h3 hEven (even_unique_three_consumer hp E hEven hev hm)
      omega
    · have := hA n h hs he hev hd ho h14 hr h3 hOdd (odd_no_three_consumer hp E hOdd)
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2

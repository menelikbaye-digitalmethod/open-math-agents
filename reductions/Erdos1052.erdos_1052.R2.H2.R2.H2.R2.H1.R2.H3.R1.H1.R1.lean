import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2_H3_R1

/-!
If the odd powerful core is 9d with d coprime to 15, the factor 1 + 9
forces 5 into the simple support. Replacing 9 and 5 by a simple 3 gives
a completion at d, since (10/9)(6/5) = 4/3. The three primes of a fork
above the original core survive the replacement, so the bound for d works
for 9d. The two hypotheses cover the remaining cores.

Credit: @UlteriorAI. The substitution at d = 1 appears in the proofs of
@bioshazard and @ivillar and in @usjpin's parent reduction (PR 76852).
The support bound for a balanced equation is due to @ubuwaits (reduction R2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2_H3_R1_H1_R1

/-- The seed-fork bound for nontrivial cores prime to 3. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → c ≠ 1 → ¬ 3 ∣ c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ t ∈ S, t ∣ 2 ^ a + 1 →
        ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p * r ∣ 1 + t → max 2 c < min p r → min p r ≤ B

/-- The seed-fork bound when 3 divides the core and either 27 or 5 also divides it. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → 3 ∣ c → (27 ∣ c ∨ 5 ∣ c) → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ t ∈ S, t ∣ 2 ^ a + 1 →
        ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p * r ∣ 1 + t → max 2 c < min p r → min p r ≤ B

/-- A unitary factor 9 contributes exactly 10 to the unitary divisor sum. -/
theorem nine_factor {n : ℕ} (hc : Nat.Coprime 3 n) :
    (∏ p ∈ (9 * n).primeFactors, (1 + p ^ (9 * n).factorization p)) =
      10 * ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  let f := fun p e : ℕ => 1 + p ^ e
  have h9 : Nat.Coprime 9 n := hc.pow_left 2
  change (9 * n).factorization.prod f = 10 * n.factorization.prod f
  rw [Nat.factorization_mul_of_coprime h9, Finsupp.prod_add_index_of_disjoint h9.disjoint_primeFactors]
  have value : (9 : ℕ).factorization.prod f = 10 := by
    change (∏ p ∈ (3 ^ 2 : ℕ).primeFactors, (1 + p ^ (3 ^ 2 : ℕ).factorization p)) = 10
    rw [Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_three, Finset.prod_singleton,
      Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
    decide
  rw [value]

/-- Removing the unitary factor 9 preserves the powerful condition. -/
theorem powerful_cofactor {d : ℕ} (hd : d ≠ 0) (h3 : ¬ 3 ∣ d)
    (hcore : ∀ q ∈ (9 * d).primeFactors, 2 ≤ (9 * d).factorization q) :
    ∀ q ∈ d.primeFactors, 2 ≤ d.factorization q := by
  intro q hq
  obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hnine : ¬ q ∣ 9 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from h))
    exact h3 (eq ▸ hqd)
  have h := hcore q (Nat.mem_primeFactors.mpr
    ⟨hp, dvd_mul_of_dvd_right hqd _, mul_ne_zero (by decide) hd⟩)
  simpa only [Nat.factorization_mul (by decide : (9 : ℕ) ≠ 0) hd, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnine, zero_add] using h

/-- The exchanged simple support has the same cardinality, consists of primes
outside the smaller base, and satisfies its exact balance. -/
theorem contract_nine {d a : ℕ} {S : Finset ℕ} (h3 : ¬ 3 ∣ d) (h5 : ¬ 5 ∣ d)
    (support : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * (9 * d))
    (balance : (∏ p ∈ (2 ^ a * (9 * d)).primeFactors, (1 + p ^ (2 ^ a * (9 * d)).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * (9 * d))) * ∏ p ∈ S, p) :
    let T := insert 3 (S.erase 5)
    let b := 2 ^ a * d
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    T.card = S.card ∧ (∀ s ∈ T, s.Prime ∧ ¬ s ∣ b) ∧
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * ∏ p ∈ T, p := by
  let b := 2 ^ a * d
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have hb : 2 ^ a * (9 * d) = 9 * b := by dsimp [b]; ring
  have hb3 : Nat.Coprime 3 b :=
    ((show Nat.Coprime 3 2 by decide).pow_right a).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
  have prime5 : Nat.Prime 5 := by decide
  have hb5 : Nat.Coprime 5 b :=
    ((show Nat.Coprime 5 2 by decide).pow_right a).mul_right (prime5.coprime_iff_not_dvd.mpr h5)
  rw [hb, nine_factor hb3] at balance
  change (10 * u) * (∏ p ∈ S, (1+p)) = (2 * (9 * b)) * ∏ p ∈ S, p at balance
  have forced : 5 ∈ S := by
    have hd : 5 ∣ (10 * u) * (∏ p ∈ S, (1+p)) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5 ∣ 10) _) _
    rw [balance] at hd
    have cop : Nat.Coprime 5 (2 * (9 * b)) :=
      (show Nat.Coprime 5 2 by decide).mul_right ((show Nat.Coprime 5 9 by decide).mul_right hb5)
    obtain ⟨s, hs, hdiv⟩ := (prime5.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp
      (cop.dvd_of_dvd_mul_left hd)
    exact ((Nat.prime_dvd_prime_iff_eq prime5 (support s hs).1).mp hdiv) ▸ hs
  have h3erase : 3 ∉ S.erase 5 := by
    intro h
    apply (support 3 (Finset.mem_of_mem_erase h)).2
    rw [hb]
    exact dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem h3erase]
    exact Finset.card_erase_add_one forced
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Nat.prime_three, Nat.prime_three.coprime_iff_not_dvd.mp hb3⟩
    · obtain ⟨prime, h⟩ := support s (Finset.mem_of_mem_erase hs)
      exact ⟨prime, fun div => h (hb ▸ dvd_mul_of_dvd_right div 9)⟩
  · change u * (∏ p ∈ insert 3 (S.erase 5), (1+p)) =
      (2*b) * ∏ p ∈ insert 3 (S.erase 5), p
    have e₁ := (Finset.mul_prod_erase S (fun p : ℕ => 1 + p) forced).symm
    have e₂ := (Finset.mul_prod_erase S (fun p : ℕ => p) forced).symm
    rw [e₁, e₂] at balance
    rw [Finset.prod_insert h3erase, Finset.prod_insert h3erase]
    nlinarith only [balance]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2_H3_R1.H1 := by
  intro h₁ h₂ c hc hc1 hc9 hcore
  by_cases h3 : 3 ∣ c
  · by_cases hres : 27 ∣ c ∨ 5 ∣ c
    · exact h₂ c hc h3 hres hcore
    · have h9 : 9 ∣ c := (Nat.prime_three.pow_dvd_iff_le_factorization hc.pos.ne').mpr
        (hcore 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hc.pos.ne'⟩))
      obtain ⟨d, rfl⟩ := h9
      have hd : Odd d := (Nat.odd_mul.mp hc).2
      have hd1 : d ≠ 1 := by intro he; apply hc9; rw [he, mul_one]
      have hd3 : ¬ 3 ∣ d := by
        rintro ⟨k, rfl⟩
        exact hres (Or.inl ⟨k, by ring⟩)
      have hd5 : ¬ 5 ∣ d := fun h => hres (Or.inr (dvd_mul_of_dvd_right h 9))
      obtain ⟨B, bound⟩ := h₁ d hd hd1 hd3 (powerful_cofactor hd.pos.ne' hd3 hcore)
      refine ⟨B, ?_⟩
      intro a S b u ha hcard _ hS hbal t ht hseed p r hp hr hpr hfork hlarge
      let T := insert 3 (S.erase 5)
      obtain ⟨size, primes, balance⟩ := contract_nine hd3 hd5 hS hbal
      have hu : 0 < ∏ s ∈ (2 ^ a * d).primeFactors, (1 + s ^ (2 ^ a * d).factorization s) :=
        Finset.prod_pos fun s _ => by positivity
      have two : 2 ∣ 2 ^ a * d := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) d
      have interval := OMA.R_Erdos1052_erdos_1052_R2.support_bound hu
        (fun s hs => ⟨(primes s hs).1, fun eq => (primes s hs).2 (eq ▸ two)⟩) balance
      have pd := min_le_left p r
      have rd := min_le_right p r
      have dc : d ≤ 9 * d := by omega
      have six : 6 < min p r := by
        have := hd.pos
        omega
      have survives {s : ℕ} (hs : s ∈ S) (hne : s ≠ 5) : s ∈ T :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hs⟩)
      have ht5 : t ≠ 5 := by
        rintro rfl
        have div : p ∣ 1 + 5 := (dvd_mul_right p r).trans hfork
        have := Nat.le_of_dvd (by decide : 0 < 1 + 5) div
        omega
      exact bound a T ha (by simpa only [T, size] using hcard) interval primes balance
        t (survives ht ht5) hseed p r (survives hp (by omega)) (survives hr (by omega))
        hpr hfork (lt_of_le_of_lt (max_le_max_left 2 dc) hlarge)
  · exact h₁ c hc hc1 h3 hcore

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2_H3_R1_H1_R1

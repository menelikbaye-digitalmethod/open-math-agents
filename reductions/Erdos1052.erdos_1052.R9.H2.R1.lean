import OMAReductions.R_Erdos1052_erdos_1052_R9

-- Reduction Erdos1052.erdos_1052.R9.H2.R1 of step Erdos1052.erdos_1052.R9.H2
-- Credit: @TheBarLab

/-!
# Unconditional `v₂(n) ≠ 5` Obstruction, Simple-Prime Chain Divisibility, and 3-Divisibility / Mod-6 Dichotomy (`R9.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R9.H2` (bounding `padicValNat 2 n` for unitary perfect
numbers with `5 ≤ padicValNat 2 n`, exact Egyptian-fraction unitary representation, harmonic
small cluster `≥ 5 / 4`, and a forced simple odd prime `p ≤ 4 * padicValNat 2 n`) by proving
unconditionally inside this reduction:

1. **Exact 2-adic conservation and Fermat-seed divisibility (`sum_padicValNat_two_eq`,
   `two_pow_add_one_dvd_odd_part`)**:
   `∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1`
   and `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
2. **Unconditional Subbarao–Warren `v₂(n) ≠ 5` theorem (`no_unitary_perfect_v2_eq_five`)**:
   No unitary perfect number has `padicValNat 2 n = 5`. Since `2 ^ 5 + 1 = 33 = 3 * 11 ∣ n`,
   splitting on the exact exponents of `3` and `11` bounds the remaining odd prime-power product
   below the required ratio in all four cases (`84/65 < 4/3`, `96/65 < 8/5`, `1176/845 < 88/61`,
   `1344/845 < 528/305`).
3. **Simple-prime chain divisibility and 2-adic budget (`simple_odd_prime_chain`)**:
   For any simple odd prime `p ∥ n`, `1 + p ∣ 2 * n` and
   `padicValNat 2 (1 + p) + ((n.primeFactors.erase 2).erase p).card ≤ padicValNat 2 n + 1`.
4. **Unconditional 3-coprime mod-6 rigidity (`not_three_dvd_rigidity`)**:
   Whenever `¬ 3 ∣ n`, `Even (padicValNat 2 n)` and every odd prime `q ∈ n.primeFactors.erase 2`
   satisfies `7 ≤ q ^ n.factorization q` and `q ^ n.factorization q % 6 = 1`.

This splits `OMA.R_Erdos1052_erdos_1052_R9.H2` cleanly into:
- `H1`: Frei's 3-coprime threshold (`¬ 3 ∣ n` with mod-6 rigidity and `6 ≤ v₂(n)` forces `50 ≤ v₂(n)`);
- `H2`: Bounding `v₂(n)` in the `3 ∣ n`, `6 ≤ v₂(n)` branch carrying the harmonic small cluster,
  Fermat seed, exact 2-adic balance, and forced simple odd prime chain `1 + p ∣ 2 * n`;
- `H3`: Bounding `v₂(n)` in the `¬ 3 ∣ n`, `50 ≤ v₂(n)` even Frei branch carrying mod-6 rigidity,
  harmonic small cluster, exact 2-adic balance, and forced simple `1 mod 6` prime chain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R1

open scoped BigOperators Classical
open Finset OMA.R_Erdos1052_erdos_1052_R9

/-- Frei's 3-coprime threshold: any unitary perfect number with `¬ 3 ∣ n`, `6 ≤ v₂(n)`, and
all odd prime powers `≥ 7` and `≡ 1 (mod 6)` satisfies `50 ≤ padicValNat 2 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → 6 ≤ padicValNat 2 n →
    Even (padicValNat 2 n) →
    (∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) →
    50 ≤ padicValNat 2 n

/-- Core (`3 ∣ n` branch): bounding `v₂(n)` for `3`-divisible unitary perfect numbers with
`6 ≤ v₂(n)`, exact 2-adic balance, Fermat seed, harmonic small cluster `≥ 5 / 4`, and forced
simple odd prime `p ≤ 4 * v₂(n)` with `1 + p ∣ 2 * n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → 6 ≤ padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors.erase 2, n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n ∧
      1 + p ∣ 2 * n ∧
      padicValNat 2 (1 + p) + ((n.primeFactors.erase 2).erase p).card ≤ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

/-- Core (`¬ 3 ∣ n` Frei branch): bounding `v₂(n)` for `3`-coprime unitary perfect numbers with
`50 ≤ v₂(n)` even, mod-6 rigidity, exact 2-adic balance, Fermat seed, harmonic small cluster `≥ 5 / 4`,
and forced simple `1 mod 6` prime `7 ≤ p ≤ 4 * v₂(n)` with `1 + p ∣ 2 * n`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → 50 ≤ padicValNat 2 n →
    Even (padicValNat 2 n) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) →
    (∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors.erase 2, n.factorization p = 1 ∧ 7 ≤ p ∧ p % 6 = 1 ∧
      p ≤ 4 * padicValNat 2 n ∧ 1 + p ∣ 2 * n ∧
      padicValNat 2 (1 + p) + ((n.primeFactors.erase 2).erase p).card ≤ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

lemma padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [padicValNat.mul hfa hfs, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma one_le_padicValNat_two_of_odd_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ padicValNat 2 (1 + p ^ e) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdvd : 2 ∣ 1 + p ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.pow.add_one
  exact one_le_padicValNat_of_dvd (by positivity) hdvd

/-- Exact 2-adic balance identity for unitary perfect numbers with `1 ≤ padicValNat 2 n`. -/
theorem sum_padicValNat_two_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (padicValNat 2) hbal
  rw [padicValNat.mul hne1 hne2, padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hval
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have he : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]; exact ha1
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_left h2pow).mp hdiv
    norm_num at this
  have hzero : padicValNat 2 (1 + 2 ^ n.factorization 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd hodd2
  rw [hzero, zero_add, padicValNat_two_prod (fun _ _ => by positivity)] at hval
  omega

/-- Fermat-seed divisibility: `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`. -/
theorem two_pow_add_one_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hdiv2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, ← Finset.mul_prod_erase _ _ h2mem, hfac2, add_comm 1 (2 ^ padicValNat 2 n)]
    exact dvd_mul_right _ _
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h2n_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  rw [h2n_eq] at hdiv2n
  have hodd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_right h2p).mp hdiv
    norm_num at this
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdiv2n

lemma prime_pow_injOn {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    Set.InjOn (fun p => p ^ n.factorization p) (S : Set ℕ) := by
  intro p1 hp1 p2 hp2 heq
  have hp1' : p1.Prime := Nat.prime_of_mem_primeFactors (hS hp1)
  have hp2' : p2.Prime := Nat.prime_of_mem_primeFactors (hS hp2)
  have he1 : 1 ≤ n.factorization p1 :=
    (hp1'.dvd_iff_one_le_factorization (Nat.pos_of_ne_zero
      (Nat.mem_primeFactors.mp (hS hp1)).2.2).ne').mp (Nat.dvd_of_mem_primeFactors (hS hp1))
  dsimp only at heq
  have hdvd : p1 ∣ p2 ^ n.factorization p2 := heq ▸ dvd_pow_self p1 (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hp1' hp2').mp (hp1'.dvd_of_dvd_pow hdvd)

/-- Weighted product upper bound for a set `Q` of odd integers `≥ 5` avoiding `9` and `11`
(so every `q ∈ Q` satisfies `q = 5 ∨ q = 7 ∨ 13 ≤ q`). -/
lemma prod_ratio_le_of_five_seven_thirteen {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q = 5 ∨ q = 7 ∨ 13 ≤ q) :
    ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ (14 / 13 : ℚ) ^ Q.card * ((39 / 35) * (52 / 49)) := by
  let g : ℕ → ℚ := fun q => if q = 5 then 39 / 35 else if q = 7 then 52 / 49 else 1
  have h1 : ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ ∏ q ∈ Q, ((14 / 13 : ℚ) * g q) := by
    refine Finset.prod_le_prod (fun q hq => by
      have hpos : (0 : ℚ) < (q : ℚ) := by
        rcases hQ q hq with rfl | rfl | h13 <;> positivity
      positivity) (fun q hq => ?_)
    rcases hQ q hq with rfl | rfl | h13
    · norm_num [g]
    · norm_num [g]
    · have hne5 : q ≠ 5 := by omega
      have hne7 : q ≠ 7 := by omega
      have h13q : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h13
      dsimp only [g]
      rw [if_neg hne5, if_neg hne7, mul_one,
        div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 13)]
      linarith
  have hg_le : ∏ q ∈ Q, g q ≤ (39 / 35 : ℚ) * (52 / 49) := by
    have heq : ∏ q ∈ Q, g q = ∏ q ∈ Q ∩ {5, 7}, g q := by
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun q hq hnot => ?_
      have hne5 : q ≠ 5 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      have hne7 : q ≠ 7 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      simp [g, hne5, hne7]
    rw [heq]
    by_cases h5m : 5 ∈ Q <;> by_cases h7m : 7 ∈ Q
    · have hs : Q ∩ {5, 7} = {5, 7} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [hs, Finset.prod_pair (by omega)]; simp [g]
    · have hs : Q ∩ {5, 7} = {5} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact absurd hx h7m
        · rintro rfl; exact ⟨h5m, Or.inl rfl⟩
      rw [hs]; norm_num [g]
    · have hs : Q ∩ {5, 7} = {7} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · exact absurd hx h5m
          · rfl
        · rintro rfl; exact ⟨h7m, Or.inr rfl⟩
      rw [hs]; norm_num [g]
    · have hs : Q ∩ {5, 7} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl | rfl⟩ <;> contradiction
      rw [hs]; norm_num
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))

/-- Weighted product upper bound when every `q ∈ Q` satisfies `q = 5 ∨ 13 ≤ q`. -/
lemma prod_ratio_le_of_five_thirteen {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q = 5 ∨ 13 ≤ q) :
    ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ (14 / 13 : ℚ) ^ Q.card * (39 / 35) := by
  let g : ℕ → ℚ := fun q => if q = 5 then 39 / 35 else 1
  have h1 : ∏ q ∈ Q, ((1 + (q : ℚ)) / (q : ℚ)) ≤ ∏ q ∈ Q, ((14 / 13 : ℚ) * g q) := by
    refine Finset.prod_le_prod (fun q hq => by
      have hpos : (0 : ℚ) < (q : ℚ) := by rcases hQ q hq with rfl | h13 <;> positivity
      positivity) (fun q hq => ?_)
    rcases hQ q hq with rfl | h13
    · norm_num [g]
    · have hne5 : q ≠ 5 := by omega
      have h13q : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h13
      dsimp only [g]
      rw [if_neg hne5, mul_one,
        div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 13)]
      linarith
  have hg_le : ∏ q ∈ Q, g q ≤ 39 / 35 := by
    have heq : ∏ q ∈ Q, g q = ∏ q ∈ Q ∩ {5}, g q := by
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun q hq hnot => ?_
      have hne5 : q ≠ 5 := fun h => hnot (Finset.mem_inter.mpr ⟨hq, by simp [h]⟩)
      simp [g, hne5]
    rw [heq]
    by_cases h5m : 5 ∈ Q
    · have hs : Q ∩ {5} = {5} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h5m, h⟩⟩
      rw [hs]; simp [g]
    · have hs : Q ∩ {5} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact h5m hx
      rw [hs]; norm_num
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))

/-- Subbarao–Warren `v₂(n) ≠ 5` theorem: no unitary perfect number has `padicValNat 2 n = 5`. -/
theorem no_unitary_perfect_v2_eq_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n ≠ 5 := by
  intro ha5
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hfac2 : n.factorization 2 = 5 := by rw [Nat.factorization_def n Nat.prime_two, ha5]
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha1, hpos.ne'⟩
  have h33dvd : 33 ∣ n := by
    have h1 := (two_pow_add_one_dvd_odd_part hn ha1).trans
      (Nat.div_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := n)))
    rw [ha5] at h1
    exact h1
  have h3dvd : 3 ∣ n := (by decide : 3 ∣ 33).trans h33dvd
  have h11dvd : 11 ∣ n := (by decide : 11 ∣ 33).trans h33dvd
  have h3p : Nat.Prime 3 := Nat.prime_three
  have h11p : Nat.Prime 11 := by decide
  let S := n.primeFactors.erase 2
  have h3S : 3 ∈ S := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨h3p, h3dvd, hpos.ne'⟩⟩
  let S' := S.erase 3
  have h11S' : 11 ∈ S' := Finset.mem_erase.mpr ⟨by omega,
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨h11p, h11dvd, hpos.ne'⟩⟩⟩
  let S'' := S'.erase 11
  have hS''_sub : S'' ⊆ n.primeFactors :=
    (Finset.erase_subset 11 S').trans ((Finset.erase_subset 3 S).trans (Finset.erase_subset 2 _))
  -- Exact rational product equation over S''
  have hprod_rat :
      ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
      ((1 + ((11 ^ n.factorization 11 : ℕ) : ℚ)) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) *
      ∏ p ∈ S'', ((1 + ((p ^ n.factorization p : ℕ) : ℚ)) / ((p ^ n.factorization p : ℕ) : ℚ)) =
      64 / 33 := by
    have hbal := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hpos.ne'
    have hbal_q : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hself_q : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
      exact_mod_cast hself
    have hfull : ∏ p ∈ n.primeFactors,
        (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
      rw [Finset.prod_div_distrib, hbal_q, hself_q]
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem] at hfull
    change (((1 + 2 ^ n.factorization 2 : ℕ) : ℚ) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ∏ p ∈ S, (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 at hfull
    rw [← Finset.mul_prod_erase _ _ h3S] at hfull
    change (((1 + 2 ^ n.factorization 2 : ℕ) : ℚ) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ((((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
      ∏ p ∈ S', (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ))) = 2 at hfull
    rw [← Finset.mul_prod_erase _ _ h11S'] at hfull
    change (((1 + 2 ^ n.factorization 2 : ℕ) : ℚ) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ((((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
      ((((1 + 11 ^ n.factorization 11 : ℕ) : ℚ) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) *
      ∏ p ∈ S'', (((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)))) = 2 at hfull
    rw [hfac2] at hfull
    push_cast at hfull ⊢
    linarith
  -- Exact 2-adic budget over S''
  have hv2_eq :
      padicValNat 2 (1 + 3 ^ n.factorization 3) +
      padicValNat 2 (1 + 11 ^ n.factorization 11) +
      ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) = 6 := by
    have hsum := sum_padicValNat_two_eq hn ha1
    rw [ha5] at hsum
    change ∑ p ∈ S, padicValNat 2 (1 + p ^ n.factorization p) = 5 + 1 at hsum
    rw [← Finset.add_sum_erase _ _ h3S] at hsum
    change padicValNat 2 (1 + 3 ^ n.factorization 3) +
      ∑ p ∈ S', padicValNat 2 (1 + p ^ n.factorization p) = 5 + 1 at hsum
    rw [← Finset.add_sum_erase _ _ h11S'] at hsum
    change padicValNat 2 (1 + 3 ^ n.factorization 3) +
      (padicValNat 2 (1 + 11 ^ n.factorization 11) +
      ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p)) = 5 + 1 at hsum
    omega
  have hS''_v1 : ∀ p ∈ S'', 1 ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
    intro p hp
    have hpS := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hpS
    exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hpm) hp2
  have hcard_le_sum : S''.card ≤ ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) := by
    calc S''.card = ∑ _p ∈ S'', 1 := by simp
      _ ≤ ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) := Finset.sum_le_sum hS''_v1
  let Q'' := S''.image (fun p => p ^ n.factorization p)
  have hQ''_card : Q''.card = S''.card := Finset.card_image_of_injOn (prime_pow_injOn hS''_sub)
  have hprod_Q'' :
      ∏ p ∈ S'', ((1 + ((p ^ n.factorization p : ℕ) : ℚ)) / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
    rw [Finset.prod_image (prime_pow_injOn hS''_sub)]
  rw [hprod_Q''] at hprod_rat
  have hQ''_prop : ∀ q ∈ Q'', q = 5 ∨ q = 7 ∨ 13 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp11 : p ≠ 11 := (Finset.mem_erase.mp hp).1
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS''_sub hp)
    have he1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hS''_sub hp))
    have hq_odd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hq5 : 5 ≤ p ^ n.factorization p := by
      have h4 : p ≠ 4 := fun h => by rw [h] at hpp; norm_num at hpp
      have hp5 : 5 ≤ p := by have := hpp.two_le; omega
      exact le_trans hp5 (Nat.le_self_pow (by omega) p)
    have hne9 : p ^ n.factorization p ≠ 9 := by
      intro h9
      have h3d : p ∣ 3 ^ 2 := by simpa [h9] using dvd_pow_self p (by omega : n.factorization p ≠ 0)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp h3p).mp (hpp.dvd_of_dvd_pow h3d))
    have hne11 : p ^ n.factorization p ≠ 11 := by
      intro h11
      have h11d : p ∣ 11 := h11 ▸ dvd_pow_self p (by omega)
      exact hp11 ((Nat.prime_dvd_prime_iff_eq hpp h11p).mp h11d)
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hv3_ge1 : 1 ≤ padicValNat 2 (1 + 3 ^ n.factorization 3) :=
    one_le_padicValNat_two_of_odd_prime h3p (by omega)
  have hv11_ge1 : 1 ≤ padicValNat 2 (1 + 11 ^ n.factorization 11) :=
    one_le_padicValNat_two_of_odd_prime h11p (by omega)
  have he3_ge1 : 1 ≤ n.factorization 3 := (h3p.dvd_iff_one_le_factorization hpos.ne').mp h3dvd
  have he11_ge1 : 1 ≤ n.factorization 11 := (h11p.dvd_iff_one_le_factorization hpos.ne').mp h11dvd
  have hQ''_pos : (0 : ℚ) < ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
    refine Finset.prod_pos fun q hq => ?_
    have hqpos : (0 : ℚ) < (q : ℚ) := by rcases hQ''_prop q hq with rfl | rfl | h13 <;> positivity
    positivity
  have h3_le_10_9 : 2 ≤ n.factorization 3 →
      ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) ≤ 10 / 9 := by
    intro h2
    have h9 : (9 : ℚ) ≤ ((3 ^ n.factorization 3 : ℕ) : ℚ) := by
      have : 9 ≤ 3 ^ n.factorization 3 := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) h2)
      exact_mod_cast this
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 9)]
    linarith
  have h11_le_122 : 2 ≤ n.factorization 11 →
      ((1 + ((11 ^ n.factorization 11 : ℕ) : ℚ)) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) ≤ 122 / 121 := by
    intro h2
    have h121 : (121 : ℚ) ≤ ((11 ^ n.factorization 11 : ℕ) : ℚ) := by
      have : 121 ≤ 11 ^ n.factorization 11 := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) h2)
      exact_mod_cast this
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 121)]
    linarith
  have hv3_eq2 : n.factorization 3 = 1 → padicValNat 2 (1 + 3 ^ n.factorization 3) = 2 := by
    intro h1; rw [h1]
    have h4 : 1 + 3 ^ 1 = 2 ^ 2 := by norm_num
    rw [h4, padicValNat.prime_pow]
  have hv11_eq2 : n.factorization 11 = 1 → padicValNat 2 (1 + 11 ^ n.factorization 11) = 2 := by
    intro h1; rw [h1]
    have h12 : 1 + 11 ^ 1 = 2 ^ 2 * 3 := by norm_num
    rw [h12, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide)]
  by_cases h3_1 : n.factorization 3 = 1 <;> by_cases h11_1 : n.factorization 11 = 1
  · -- Case (e3 = 1, e11 = 1)
    have hv3 := hv3_eq2 h3_1
    have hv11 := hv11_eq2 h11_1
    have hsum2 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 2 := by omega
    have hcard2 : S''.card ≤ 2 := by omega
    rw [h3_1, h11_1] at hprod_rat
    have hlb : (4 : ℚ) / 3 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have h3eq : ((1 + ((3 ^ 1 : ℕ) : ℚ)) / ((3 ^ 1 : ℕ) : ℚ)) = 4 / 3 := by norm_num
      have h11eq : ((1 + ((11 ^ 1 : ℕ) : ℚ)) / ((11 ^ 1 : ℕ) : ℚ)) = 12 / 11 := by norm_num
      rw [h3eq, h11eq] at hprod_rat
      linarith
    by_cases hc1 : S''.card ≤ 1
    · have hub : ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) ≤ (6 / 5 : ℚ) ^ Q''.card := by
        calc ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ))
            ≤ ∏ _q ∈ Q'', (6 / 5 : ℚ) := by
              refine Finset.prod_le_prod (fun q hq => by
                have hqpos : (0 : ℚ) < (q : ℚ) := by rcases hQ''_prop q hq with rfl | rfl | h13 <;> positivity
                positivity) (fun q hq => ?_)
              have hq5 : (5 : ℚ) ≤ (q : ℚ) := by
                rcases hQ''_prop q hq with rfl | rfl | h13
                · norm_num
                · norm_num
                · exact_mod_cast (by omega : 5 ≤ q)
              rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 5)]
              linarith
          _ = (6 / 5 : ℚ) ^ Q''.card := by rw [Finset.prod_const]
      have hpow : (6 / 5 : ℚ) ^ Q''.card ≤ (6 / 5 : ℚ) ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have hc2 : S''.card = 2 := by omega
      have hall_v1 : ∀ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
        intro p hp
        have hsp := Finset.add_sum_erase S'' (fun x => padicValNat 2 (1 + x ^ n.factorization x)) hp
        have hrest : (S''.erase p).card ≤ ∑ x ∈ S''.erase p, padicValNat 2 (1 + x ^ n.factorization x) := by
          calc (S''.erase p).card = ∑ _x ∈ S''.erase p, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun x hx => hS''_v1 x (Finset.mem_of_mem_erase hx)
        have her : (S''.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp, hc2]
        have hv := hS''_v1 p hp
        omega
      have hQ''_5_13 : ∀ q ∈ Q'', q = 5 ∨ 13 ≤ q := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hnot4 : ¬ 4 ∣ 1 + p ^ n.factorization p := by
          intro h4
          have h2le : 2 ≤ padicValNat 2 (1 + p ^ n.factorization p) :=
            (padicValNat_dvd_iff_le (by positivity)).mp (by simpa using h4)
          have := hall_v1 p hp
          omega
        rcases hQ''_prop (p ^ n.factorization p) hq with h5 | h7 | h13
        · exact Or.inl h5
        · exfalso; rw [h7] at hnot4; exact hnot4 (by decide)
        · exact Or.inr h13
      have hub := prod_ratio_le_of_five_thirteen hQ''_5_13
      rw [hQ''_card, hc2] at hub
      linarith
  · -- Case (e3 = 1, 2 ≤ e11)
    have hv3 := hv3_eq2 h3_1
    have hsum3 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 3 := by omega
    have hcard3 : S''.card ≤ 3 := by omega
    have h11b := h11_le_122 (by omega)
    rw [h3_1] at hprod_rat
    have hlb : (88 : ℚ) / 61 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have hmul : (64 : ℚ) / 33 ≤ (4 / 3) * (122 / 121) * ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
        rw [← hprod_rat]
        have h3eq : ((1 + ((3 ^ 1 : ℕ) : ℚ)) / ((3 ^ 1 : ℕ) : ℚ)) = 4 / 3 := by norm_num
        rw [h3eq]
        nlinarith
      linarith
    by_cases h7 : 7 ∈ S'' ∧ n.factorization 7 = 1
    · obtain ⟨h7m, h7e⟩ := h7
      have hv7 : padicValNat 2 (1 + 7 ^ n.factorization 7) = 3 := by
        rw [h7e]
        have h8 : 1 + 7 ^ 1 = 2 ^ 3 := by norm_num
        rw [h8, padicValNat.prime_pow]
      have hsp := Finset.add_sum_erase S'' (fun x => padicValNat 2 (1 + x ^ n.factorization x)) h7m
      have hrest : (S''.erase 7).card ≤ ∑ x ∈ S''.erase 7, padicValNat 2 (1 + x ^ n.factorization x) := by
        calc (S''.erase 7).card = ∑ _x ∈ S''.erase 7, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun x hx => hS''_v1 x (Finset.mem_of_mem_erase hx)
      have her0 : (S''.erase 7).card = 0 := by omega
      have hS''_eq : S'' = {7} := by
        have h0 : S''.erase 7 = ∅ := Finset.card_eq_zero.mp her0
        rw [← Finset.insert_erase h7m, h0]; rfl
      have hQ''_eq : Q'' = {7} := by
        dsimp only [Q'']; rw [hS''_eq, Finset.image_singleton, h7e]; norm_num
      rw [hQ''_eq] at hlb
      norm_num at hlb
    · have hQ''_5_13 : ∀ q ∈ Q'', q = 5 ∨ 13 ≤ q := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rcases hQ''_prop (p ^ n.factorization p) hq with h5 | h7eq | h13
        · exact Or.inl h5
        · exfalso
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS''_sub hp)
          have he1 : 1 ≤ n.factorization p :=
            (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hS''_sub hp))
          have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp
            (h7eq ▸ dvd_pow_self p (by omega))
          subst hp7
          have he7 : n.factorization 7 = 1 := by
            by_contra hne1
            have : 7 ^ 2 ≤ 7 ^ n.factorization 7 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact h7 ⟨hp, he7⟩
        · exact Or.inr h13
      have hub := prod_ratio_le_of_five_thirteen hQ''_5_13
      have hpow : (14 / 13 : ℚ) ^ Q''.card ≤ (14 / 13 : ℚ) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hcomb : (88 : ℚ) / 61 ≤ (14 / 13 : ℚ) ^ 3 * (39 / 35) := by
        have := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ 39 / 35)
        linarith
      norm_num at hcomb
  · -- Case (2 ≤ e3, e11 = 1)
    have hv11 := hv11_eq2 h11_1
    have hsum3 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 3 := by omega
    have hcard3 : S''.card ≤ 3 := by omega
    have h3b := h3_le_10_9 (by omega)
    rw [h11_1] at hprod_rat
    have hlb : (8 : ℚ) / 5 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have hmul : (64 : ℚ) / 33 ≤ (10 / 9) * (12 / 11) * ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
        rw [← hprod_rat]
        have h11eq : ((1 + ((11 ^ 1 : ℕ) : ℚ)) / ((11 ^ 1 : ℕ) : ℚ)) = 12 / 11 := by norm_num
        rw [h11eq]
        nlinarith
      linarith
    have hub := prod_ratio_le_of_five_seven_thirteen hQ''_prop
    have hpow : (14 / 13 : ℚ) ^ Q''.card ≤ (14 / 13 : ℚ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcomb : (8 : ℚ) / 5 ≤ (14 / 13 : ℚ) ^ 3 * ((39 / 35) * (52 / 49)) := by
      have := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ (39 / 35) * (52 / 49))
      linarith
    norm_num at hcomb
  · -- Case (2 ≤ e3, 2 ≤ e11)
    have hsum4 : ∑ p ∈ S'', padicValNat 2 (1 + p ^ n.factorization p) ≤ 4 := by omega
    have hcard4 : S''.card ≤ 4 := by omega
    have h3b := h3_le_10_9 (by omega)
    have h11b := h11_le_122 (by omega)
    have h3pos : (0 : ℚ) < ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) := by
      positivity
    have hlb : (528 : ℚ) / 305 ≤ ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
      have hmul : (64 : ℚ) / 33 ≤ (10 / 9) * (122 / 121) * ∏ q ∈ Q'', ((1 + (q : ℚ)) / (q : ℚ)) := by
        rw [← hprod_rat]
        have h1 : ((1 + ((3 ^ n.factorization 3 : ℕ) : ℚ)) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) *
            ((1 + ((11 ^ n.factorization 11 : ℕ) : ℚ)) / ((11 ^ n.factorization 11 : ℕ) : ℚ)) ≤
            (10 / 9) * (122 / 121) :=
          mul_le_mul h3b h11b (by positivity) (by norm_num)
        nlinarith
      linarith
    have hub := prod_ratio_le_of_five_seven_thirteen hQ''_prop
    have hpow : (14 / 13 : ℚ) ^ Q''.card ≤ (14 / 13 : ℚ) ^ 4 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcomb : (528 : ℚ) / 305 ≤ (14 / 13 : ℚ) ^ 4 * ((39 / 35) * (52 / 49)) := by
      have := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ (39 / 35) * (52 / 49))
      linarith
    norm_num at hcomb

/-- Simple odd prime chain divisibility and 2-adic budget. -/
theorem simple_odd_prime_chain {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) (hp : p ∈ n.primeFactors.erase 2) (hfac : n.factorization p = 1) :
    1 + p ∣ 2 * n ∧
    padicValNat 2 (1 + p) + ((n.primeFactors.erase 2).erase p).card ≤ padicValNat 2 n + 1 := by
  have hbal := prod_eq_two_mul hn
  have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
  have hdvd : 1 + p ∣ 2 * n := by
    rw [← hbal, ← Finset.mul_prod_erase _ _ hpm, hfac, pow_one]
    exact dvd_mul_right _ _
  have hsum := sum_padicValNat_two_eq hn ha1
  rw [← Finset.add_sum_erase _ _ hp, hfac, pow_one] at hsum
  have hrest : ((n.primeFactors.erase 2).erase p).card ≤
      ∑ q ∈ (n.primeFactors.erase 2).erase p, padicValNat 2 (1 + q ^ n.factorization q) := by
    calc ((n.primeFactors.erase 2).erase p).card
        = ∑ _q ∈ (n.primeFactors.erase 2).erase p, 1 := by simp
      _ ≤ ∑ q ∈ (n.primeFactors.erase 2).erase p, padicValNat 2 (1 + q ^ n.factorization q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq2, hqm⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hq).2
          exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hqm) hq2
  exact ⟨hdvd, by omega⟩

lemma two_pow_even_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by ring
    rw [this, Nat.mul_mod, ih]

/-- Unconditional 3-coprime mod-6 rigidity: whenever `¬ 3 ∣ n`, `padicValNat 2 n` is even and
every odd prime power `q ^ e ∥ n` satisfies `7 ≤ q ^ e` and `q ^ e % 6 = 1`. -/
theorem not_three_dvd_rigidity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) (hn3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧
    ∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1 := by
  have hev : Even (padicValNat 2 n) := by
    rcases Nat.even_or_odd (padicValNat 2 n) with h | ⟨m, hm⟩
    · exact h
    · exfalso
      have h3f : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
        rw [hm, pow_succ', Nat.dvd_iff_mod_eq_zero]
        have := two_pow_even_mod_three m
        omega
      have h3n : 3 ∣ n :=
        h3f.trans ((two_pow_add_one_dvd_odd_part hn ha1).trans
          (Nat.div_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := n))))
      exact hn3 h3n
  refine ⟨hev, fun q hq => ?_⟩
  obtain ⟨hq2, hqm⟩ := Finset.mem_erase.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hqm
  have hq3 : q ≠ 3 := fun h => hn3 (h ▸ hqd)
  have he1 : 1 ≤ n.factorization q := (hqp.dvd_iff_one_le_factorization hn.2.ne').mp hqd
  have hq_odd : Odd (q ^ n.factorization q) := (hqp.odd_of_ne_two hq2).pow
  have hnot0 : q ^ n.factorization q % 3 ≠ 0 := fun h0 => by
    have h3pow : 3 ∣ q ^ n.factorization q := Nat.dvd_of_mod_eq_zero h0
    have h3q : 3 ∣ q := Nat.prime_three.dvd_of_dvd_pow h3pow
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h3q).symm
  have hnot2 : q ^ n.factorization q % 3 ≠ 2 := fun h2 => by
    have h3add : 3 ∣ 1 + q ^ n.factorization q := by omega
    have hbal := prod_eq_two_mul hn
    have h3_2n : 3 ∣ 2 * n := by
      rw [← hbal, ← Finset.mul_prod_erase _ _ hqm]
      exact h3add.trans (dvd_mul_right _ _)
    exact hn3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2n)
  have hmod3 : q ^ n.factorization q % 3 = 1 := by omega
  have hmod6 : q ^ n.factorization q % 6 = 1 := by
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hq5 : 5 ≤ q ^ n.factorization q := by
    have h4 : q ≠ 4 := fun h => by rw [h] at hqp; norm_num at hqp
    have hqge5 : 5 ≤ q := by have := hqp.two_le; omega
    exact le_trans hqge5 (Nat.le_self_pow (by omega) q)
  exact ⟨by omega, hmod6⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R9.H2 := by
  intro hfrei hdiv3 hcop3
  obtain ⟨A2, hA2⟩ := hdiv3
  obtain ⟨A3, hA3⟩ := hcop3
  refine ⟨max A2 A3, fun n hn h5 hegypt hclust hsimp => ?_⟩
  have hne5 : padicValNat 2 n ≠ 5 := no_unitary_perfect_v2_eq_five hn
  have h6 : 6 ≤ padicValNat 2 n := by omega
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hseed := two_pow_add_one_dvd_odd_part hn ha1
  have hbal := sum_padicValNat_two_eq hn ha1
  obtain ⟨p, hpm, hp2, hpfac, hple⟩ := hsimp
  have hp_er : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hpm⟩
  obtain ⟨hpdvd, hpbud⟩ := simple_odd_prime_chain hn ha1 hp_er hpfac
  by_cases h3 : 3 ∣ n
  · exact (hA2 n hn h3 h6 hseed hbal hegypt hclust ⟨p, hp_er, hpfac, hple, hpdvd, hpbud⟩).trans
      (le_max_left A2 A3)
  · obtain ⟨hev, hmod6⟩ := not_three_dvd_rigidity hn ha1 h3
    have h50 : 50 ≤ padicValNat 2 n := hfrei n hn h3 h6 hev hmod6
    have ⟨hp7, hp6⟩ := hmod6 p hp_er
    rw [hpfac, pow_one] at hp7 hp6
    exact (hA3 n hn h3 h50 hev hseed hbal hmod6 hegypt hclust
      ⟨p, hp_er, hpfac, hp7, hp6, hple, hpdvd, hpbud⟩).trans (le_max_right A2 A3)

end OMA.R_Erdos1052_erdos_1052_R9_H2_R1

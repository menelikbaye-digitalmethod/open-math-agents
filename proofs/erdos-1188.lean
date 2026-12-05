import OMAStatements.S_erdos_1188
import Mathlib

namespace OMA.P_erdos_1188

open Filter
open OMA.S_erdos_1188

/-! ### generalities -/

lemma finite_systems (x : ℕ) :
    {S : Finset (ℕ × ℕ) | IsDistinctSystem x S ∧ IsMinimalCovering S}.Finite := by
  apply Set.Finite.subset
    (Finset.finite_toSet ((Finset.range (x + 1) ×ˢ Finset.range (x + 1)).powerset))
  intro S hS
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hS.1.1 p hp
  simp only [Finset.mem_product, Finset.mem_range]
  omega

lemma exists_minimal_subcover (S : Finset (ℕ × ℕ)) (h : Covers S) :
    ∃ T, T ⊆ S ∧ IsMinimalCovering T := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hmin : ∀ T : Finset (ℕ × ℕ), T ⊂ S → ¬ Covers T
    · exact ⟨S, subset_rfl, h, hmin⟩
    · push Not at hmin
      obtain ⟨T, hTS, hT⟩ := hmin
      obtain ⟨U, hUT, hU⟩ := ih T hTS hT
      exact ⟨U, hUT.trans hTS.subset, hU⟩

lemma card_divisors_30_pow (k : ℕ) : (Nat.divisors (30 ^ k)).card = (k + 1) ^ 3 := by
  have h30 : (30 : ℕ) ^ k = 2 ^ k * 3 ^ k * 5 ^ k := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have c1 : Nat.Coprime (2 ^ k * 3 ^ k) (5 ^ k) := by
    rw [← mul_pow]; exact Nat.Coprime.pow _ _ (by norm_num)
  have c2 : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow _ _ (by norm_num)
  rw [h30, Nat.Coprime.card_divisors_mul c1, Nat.Coprime.card_divisors_mul c2,
    Nat.divisors_prime_pow (by norm_num : Nat.Prime 2), Nat.divisors_prime_pow (by norm_num : Nat.Prime 3),
    Nat.divisors_prime_pow (by norm_num : Nat.Prime 5)]
  simp
  ring

/-- the residue below `q * d` that is `0` modulo `d` and `s` modulo `q` -/
noncomputable def rho (q d s : ℕ) : ℕ :=
  if h : Nat.Coprime d q then (Nat.chineseRemainder h 0 s : ℕ) else 0

lemma rho_spec (q d s : ℕ) (h : Nat.Coprime d q) (hd : d ≠ 0) (hq : q ≠ 0) :
    rho q d s < q * d ∧ rho q d s ≡ s [MOD q] ∧
    ∀ z : ℤ, z ≡ (rho q d s : ℤ) [ZMOD ((q * d : ℕ) : ℤ)] ↔
      ((d : ℤ) ∣ z ∧ z ≡ (s : ℤ) [ZMOD (q : ℤ)]) := by
  have hr : rho q d s = (Nat.chineseRemainder h 0 s : ℕ) := by
    unfold rho; rw [dif_pos h]
  obtain ⟨h0, hs⟩ := (Nat.chineseRemainder h 0 s).2
  rw [← hr] at h0 hs
  refine ⟨?_, hs, fun z => ?_⟩
  · rw [hr, mul_comm]; exact Nat.chineseRemainder_lt_mul h 0 s hd hq
  · have h0' : (rho q d s : ℤ) ≡ 0 [ZMOD (d : ℤ)] := by exact_mod_cast (Int.natCast_modEq_iff.mpr h0)
    have hs' : (rho q d s : ℤ) ≡ (s : ℤ) [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hs
    have hco : ((d : ℤ)).natAbs.Coprime ((q : ℤ)).natAbs := by simpa using h
    rw [Nat.cast_mul, mul_comm (q : ℤ), ← Int.modEq_and_modEq_iff_modEq_mul hco]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨(Int.modEq_zero_iff_dvd).mp (a.trans h0'), b.trans hs'⟩
    · rintro ⟨a, b⟩
      exact ⟨((Int.modEq_zero_iff_dvd).mpr a).trans h0'.symm, b.trans hs'.symm⟩

lemma exp_le_factorial (q : ℕ) (hq : 6 ≤ q) : Real.exp q ≤ (q.factorial : ℝ) := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp ((6 : ℕ) : ℝ) = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have : Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 6
    refine this.trans ?_
    norm_num [Nat.factorial]
  | succ n hn ih =>
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.exp_add]
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) ≤ Real.exp n := (Real.exp_pos _).le
    calc Real.exp n * Real.exp 1 ≤ Real.exp n * ((n : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ hpos; linarith
      _ ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right ih; linarith
      _ = ((n : ℝ) + 1) * (n.factorial : ℝ) := by ring

lemma cube_le_pow (k : ℕ) (hk : 1 ≤ k) : (k + 1) ^ 3 ≤ 30 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : (n + 1 + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := by nlinarith [sq_nonneg (n : ℤ)]
    calc (n + 1 + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := this
      _ ≤ 30 * 30 ^ n := by omega
      _ = 30 ^ (n + 1) := by ring

/-! ### the upper bound -/

/-- a distinct system with moduli at most `x` is encoded by the function
`modulus ↦ residue + 1` (or `0` if the modulus is absent) -/
lemma F_le (x : ℕ) : F x ≤ (x + 2) ^ (x + 1) := by
  classical
  let enc : Finset (ℕ × ℕ) → (Fin (x + 1) → ℕ) := fun S n =>
    if h : ∃ a, ((n : ℕ), a) ∈ S then h.choose + 1 else 0
  have hcard : (Fintype.piFinset (fun _ : Fin (x + 1) => Finset.range (x + 2))).card
      = (x + 2) ^ (x + 1) := by
    simp [Fintype.card_piFinset]
  have key : ∀ S S' : Finset (ℕ × ℕ), IsDistinctSystem x S → IsDistinctSystem x S' →
      enc S = enc S' → S ⊆ S' := by
    intro S S' hS hS' heq p hp
    obtain ⟨n, a⟩ := p
    have hn := hS.1 _ hp
    simp only at hn
    have h : ∃ a, (n, a) ∈ S := ⟨a, hp⟩
    have e1 := congrFun heq ⟨n, by omega⟩
    simp only [enc] at e1
    rw [dif_pos h] at e1
    by_cases h' : ∃ a, (n, a) ∈ S'
    · rw [dif_pos h'] at e1
      have h1 : h.choose = a := by
        have := hS.2 h.choose_spec hp rfl
        exact congrArg Prod.snd this
      have h2 : h'.choose = a := by omega
      rw [← h2]; exact h'.choose_spec
    · rw [dif_neg h'] at e1; omega
  rw [← hcard, ← Set.ncard_coe_finset]
  unfold F
  apply Set.ncard_le_ncard_of_injOn enc
  · intro S hS
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro n
    by_cases h : ∃ a, ((n : ℕ), a) ∈ S
    · have := hS.1.1 _ h.choose_spec
      simp only [enc, dif_pos h]
      simp only at this
      omega
    · simp only [enc, dif_neg h]
      omega
  · intro S hS S' hS' heq
    exact Finset.Subset.antisymm (key S S' hS.1 hS'.1 heq) (key S' S hS'.1 hS.1 heq.symm)

/-! ### part A: a distinct system covering exactly the integers not divisible by `30 ^ k` -/

/-- the pairs `(P, c)`: prime `P` in `{2, 3, 5}` and multiplier `0 < c < P` -/
def atoms : Finset (ℕ × ℕ) := {(2, 1), (3, 1), (3, 2), (5, 1), (5, 2), (5, 3), (5, 4)}

/-- the congruences `c * P ^ (j - 1)` modulo `P ^ j * c`, for `1 ≤ j ≤ k` and `(P, c)` in `atoms` -/
def partA (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 k ×ˢ atoms).image
    (fun t => (t.2.1 ^ t.1 * t.2.2, t.2.2 * t.2.1 ^ (t.1 - 1)))

lemma mem_partA {k : ℕ} {p : ℕ × ℕ} : p ∈ partA k ↔
    ∃ j P c, 1 ≤ j ∧ j ≤ k ∧ (P, c) ∈ atoms ∧ p = (P ^ j * c, c * P ^ (j - 1)) := by
  unfold partA
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨j, P, c, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨j, P, c, h1, h2, h3, rfl⟩
  · rintro ⟨j, P, c, h1, h2, h3, rfl⟩
    exact ⟨j, P, c, ⟨⟨h1, h2⟩, h3⟩, rfl⟩

lemma atoms_prop {P c : ℕ} (h : (P, c) ∈ atoms) :
    P.Prime ∧ 0 < c ∧ c < P ∧ P * (30 / P) = 30 ∧ c ∣ (30 / P) ^ 2 := by
  simp only [atoms, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> norm_num

lemma atom_modEq (P c j : ℕ) (hj : 1 ≤ j) (z t : ℤ)
    (hz : z = (c : ℤ) * (P : ℤ) ^ (j - 1) * (1 + (P : ℤ) * t)) :
    z ≡ ((c * P ^ (j - 1) : ℕ) : ℤ) [ZMOD ((P ^ j * c : ℕ) : ℤ)] := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz ⊢
  rw [Int.modEq_iff_dvd]
  refine ⟨-t, ?_⟩
  rw [hz]; push_cast; ring

lemma atom_avoid (P c j : ℕ) (hP : P.Prime) (hc0 : 0 < c) (hcP : c < P) (hj : 1 ≤ j) (z : ℤ)
    (hz : (P : ℤ) ^ j ∣ z) :
    ¬ z ≡ ((c * P ^ (j - 1) : ℕ) : ℤ) [ZMOD ((P ^ j * c : ℕ) : ℤ)] := by
  intro h
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [Int.modEq_iff_dvd] at h
  have h1 : ((P ^ (i + 1) : ℕ) : ℤ) ∣ ((c * P ^ i : ℕ) : ℤ) - z :=
    dvd_trans (by push_cast; exact dvd_mul_right _ _) h
  have hz' : ((P ^ (i + 1) : ℕ) : ℤ) ∣ z := by push_cast; exact hz
  have h2 : ((P ^ (i + 1) : ℕ) : ℤ) ∣ ((c * P ^ i : ℕ) : ℤ) := by
    have := dvd_add h1 hz'
    simpa using this
  have h3 : P ^ (i + 1) ∣ c * P ^ i := Int.natCast_dvd_natCast.mp h2
  have h4 : P ∣ c := by
    rw [pow_succ, mul_comm c] at h3
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hP.pos i) h3
  exact absurd (Nat.le_of_dvd hc0 h4) (by omega)

lemma exists_val (P : ℤ) (k : ℕ) (z : ℤ) (hz : ¬ P ^ k ∣ z) :
    ∃ j m, 1 ≤ j ∧ j ≤ k ∧ z = P ^ (j - 1) * m ∧ ¬ P ∣ m := by
  classical
  have hex : ∃ j, ¬ P ^ j ∣ z := ⟨k, hz⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, ¬ P ^ j ∣ z ∧ ∀ i < j, P ^ i ∣ z :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by_contra fun h => Nat.find_min hex hi h⟩
  have hjk : j ≤ k := by
    by_contra h
    exact hz (hmin k (by omega))
  have hj1 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    subst h0
    simp at hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m, hm⟩ := hmin i (by omega)
  refine ⟨i + 1, m, hj1, hjk, by simpa using hm, ?_⟩
  rintro ⟨t, rfl⟩
  apply hj
  rw [hm, pow_succ]
  exact ⟨t, by ring⟩

/-- every integer not divisible by `30 ^ k` is covered by part A -/
lemma partA_covers (k : ℕ) (hk : 2 ≤ k) (z : ℤ) (hz : ¬ ((30 : ℤ) ^ k ∣ z)) :
    ∃ p ∈ partA k, z ≡ (p.2 : ℤ) [ZMOD (p.1 : ℤ)] := by
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have h25 : IsCoprime (2 : ℤ) 5 := ⟨-2, 1, by norm_num⟩
  have h35 : IsCoprime (3 : ℤ) 5 := ⟨2, -1, by norm_num⟩
  have h45 : IsCoprime (4 : ℤ) 5 := ⟨-1, 1, by norm_num⟩
  have h30 : (30 : ℤ) ^ k = 2 ^ k * 3 ^ k * 5 ^ k := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have use1 : ∀ (j P c : ℕ) (t : ℤ), 1 ≤ j → j ≤ k → (P, c) ∈ atoms →
      z = (c : ℤ) * (P : ℤ) ^ (j - 1) * (1 + (P : ℤ) * t) →
      ∃ p ∈ partA k, z ≡ (p.2 : ℤ) [ZMOD (p.1 : ℤ)] := by
    intro j P c t h1 h2 h3 h4
    exact ⟨(P ^ j * c, c * P ^ (j - 1)), mem_partA.mpr ⟨j, P, c, h1, h2, h3, rfl⟩,
      atom_modEq P c j h1 z t h4⟩
  by_cases h2 : (2 : ℤ) ^ k ∣ z
  · by_cases h3 : (3 : ℤ) ^ k ∣ z
    · have h5 : ¬ (5 : ℤ) ^ k ∣ z := by
        intro h5
        apply hz
        rw [h30]
        exact IsCoprime.mul_dvd (IsCoprime.mul_left h25.pow h35.pow)
          (IsCoprime.mul_dvd h23.pow h2 h3) h5
      obtain ⟨j, m, hj1, hjk, hzm, hm⟩ := exists_val 5 k z h5
      have hz4 : (4 : ℤ) ∣ z := by
        refine dvd_trans ?_ h2
        obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
        exact ⟨2 ^ i, by ring⟩
      have hz3 : (3 : ℤ) ∣ z := dvd_trans (dvd_pow_self 3 (by omega)) h3
      rw [hzm] at hz4 hz3
      have hm4 : (4 : ℤ) ∣ m := (h45.pow_right).dvd_of_dvd_mul_left hz4
      have hm3 : (3 : ℤ) ∣ m := (h35.pow_right).dvd_of_dvd_mul_left hz3
      have hcase : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      rcases hcase with hc | hc | hc | hc
      · obtain ⟨t, ht⟩ : ∃ t, m = 1 * (1 + 5 * t) := ⟨(m - 1) / 5, by omega⟩
        exact use1 j 5 1 t hj1 hjk (by simp [atoms]) (by rw [hzm, ht]; push_cast; ring)
      · obtain ⟨t, ht⟩ : ∃ t, m = 2 * (1 + 5 * t) := ⟨(m / 2 - 1) / 5, by omega⟩
        exact use1 j 5 2 t hj1 hjk (by simp [atoms]) (by rw [hzm, ht]; push_cast; ring)
      · obtain ⟨t, ht⟩ : ∃ t, m = 3 * (1 + 5 * t) := ⟨(m / 3 - 1) / 5, by omega⟩
        exact use1 j 5 3 t hj1 hjk (by simp [atoms]) (by rw [hzm, ht]; push_cast; ring)
      · obtain ⟨t, ht⟩ : ∃ t, m = 4 * (1 + 5 * t) := ⟨(m / 4 - 1) / 5, by omega⟩
        exact use1 j 5 4 t hj1 hjk (by simp [atoms]) (by rw [hzm, ht]; push_cast; ring)
    · obtain ⟨j, m, hj1, hjk, hzm, hm⟩ := exists_val 3 k z h3
      have hz2 : (2 : ℤ) ∣ z := dvd_trans (dvd_pow_self 2 (by omega)) h2
      rw [hzm] at hz2
      have hm2 : (2 : ℤ) ∣ m := (h23.pow_right).dvd_of_dvd_mul_left hz2
      have hcase : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hcase with hc | hc
      · obtain ⟨t, ht⟩ : ∃ t, m = 1 * (1 + 3 * t) := ⟨(m - 1) / 3, by omega⟩
        exact use1 j 3 1 t hj1 hjk (by simp [atoms]) (by rw [hzm, ht]; push_cast; ring)
      · obtain ⟨t, ht⟩ : ∃ t, m = 2 * (1 + 3 * t) := ⟨(m / 2 - 1) / 3, by omega⟩
        exact use1 j 3 2 t hj1 hjk (by simp [atoms]) (by rw [hzm, ht]; push_cast; ring)
  · obtain ⟨j, m, hj1, hjk, hzm, hm⟩ := exists_val 2 k z h2
    obtain ⟨t, ht⟩ : ∃ t, m = 1 * (1 + 2 * t) := ⟨(m - 1) / 2, by omega⟩
    exact use1 j 2 1 t hj1 hjk (by simp [atoms]) (by rw [hzm, ht]; push_cast; ring)

/-- no multiple of `30 ^ k` is covered by part A -/
lemma partA_avoids (k : ℕ) (z : ℤ) (hz : (30 : ℤ) ^ k ∣ z) (p : ℕ × ℕ) (hp : p ∈ partA k) :
    ¬ z ≡ (p.2 : ℤ) [ZMOD (p.1 : ℤ)] := by
  obtain ⟨j, P, c, hj1, hjk, hat, rfl⟩ := mem_partA.mp hp
  obtain ⟨hP, hc0, hcP, hP30, -⟩ := atoms_prop hat
  apply atom_avoid P c j hP hc0 hcP hj1 z
  have h1 : (P : ℤ) ^ j ∣ (P : ℤ) ^ k := pow_dvd_pow _ hjk
  have h2 : (P : ℤ) ^ k ∣ (30 : ℤ) ^ k := by
    apply pow_dvd_pow_of_dvd
    exact ⟨((30 / P : ℕ) : ℤ), by exact_mod_cast hP30.symm⟩
  exact dvd_trans h1 (dvd_trans h2 hz)

lemma partA_basic (k : ℕ) (hk : 2 ≤ k) (p : ℕ × ℕ) (hp : p ∈ partA k) :
    2 ≤ p.1 ∧ p.1 ∣ 30 ^ k ∧ p.2 < p.1 := by
  obtain ⟨j, P, c, hj1, hjk, hat, rfl⟩ := mem_partA.mp hp
  obtain ⟨hP, hc0, hcP, hP30, hc⟩ := atoms_prop hat
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hP2 := hP.two_le
  have hpos : 0 < c * P ^ i := Nat.mul_pos hc0 (pow_pos hP.pos i)
  have e : P ^ (i + 1) * c = P * (c * P ^ i) := by ring
  simp only [Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; nlinarith
  · have h1 : P ^ (i + 1) ∣ P ^ k := pow_dvd_pow _ hjk
    have h2 : c ∣ (30 / P) ^ k := dvd_trans hc (pow_dvd_pow _ hk)
    have h3 : P ^ k * (30 / P) ^ k = 30 ^ k := by rw [← mul_pow, hP30]
    rw [← h3]
    exact Nat.mul_dvd_mul h1 h2
  · rw [e]; nlinarith

lemma atom_le {P c j P' c' j' : ℕ} (h : (P, c) ∈ atoms) (h' : (P', c') ∈ atoms) (hj' : 1 ≤ j')
    (e : P ^ j * c = P' ^ j' * c') : P' ≤ P := by
  obtain ⟨hP, hc0, hcP, -, -⟩ := atoms_prop h
  obtain ⟨hP', hc0', hcP', -, -⟩ := atoms_prop h'
  have h1 : P' ∣ P ^ j * c := by
    rw [e]; exact dvd_mul_of_dvd_left (dvd_pow_self P' (by omega)) c'
  rcases (Nat.Prime.dvd_mul hP').mp h1 with h2 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hP' hP).mp (hP'.dvd_of_dvd_pow h2)
    omega
  · have := Nat.le_of_dvd hc0 h2
    omega

/-- the moduli of part A are pairwise distinct -/
lemma partA_injOn (k : ℕ) : Set.InjOn Prod.fst (partA k : Set (ℕ × ℕ)) := by
  intro p hp p' hp' hpp
  obtain ⟨j, P, c, hj1, hjk, hat, rfl⟩ := mem_partA.mp (Finset.mem_coe.mp hp)
  obtain ⟨j', P', c', hj1', hjk', hat', rfl⟩ := mem_partA.mp (Finset.mem_coe.mp hp')
  simp only at hpp
  have hPP : P = P' := le_antisymm (atom_le hat' hat hj1 hpp.symm) (atom_le hat hat' hj1' hpp)
  subst hPP
  obtain ⟨hP, -⟩ := atoms_prop hat
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : P * (c * P ^ i) = P * (c' * P ^ i') := by
    calc P * (c * P ^ i) = P ^ (i + 1) * c := by ring
      _ = P ^ (i' + 1) * c' := hpp
      _ = P * (c' * P ^ i') := by ring
  have e2 := Nat.eq_of_mul_eq_mul_left hP.pos e
  rw [Prod.mk.injEq]
  exact ⟨hpp, e2⟩

/-! ### the count: `q !` minimal distinct covering systems with moduli at most `q * 30 ^ k` -/

lemma factorial_le_F (k q x : ℕ) (hk : 2 ≤ k) (hq2 : 2 ≤ q) (hq : Nat.Coprime q 30)
    (hqk : q ≤ (k + 1) ^ 3) (hx : q * 30 ^ k ≤ x) : q.factorial ≤ F x := by
  classical
  have hcard : Fintype.card (Fin q) ≤ Fintype.card (Nat.divisors (30 ^ k)) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_divisors_30_pow]; exact hqk
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e : Fin q → ℕ := fun i => (f i : ℕ)
  have he_dvd : ∀ i, e i ∣ 30 ^ k := fun i => Nat.dvd_of_mem_divisors (f i).2
  have he_inj : Function.Injective e := Subtype.val_injective.comp f.injective
  have hMpos : 0 < 30 ^ k := by positivity
  have he_pos : ∀ i, 0 < e i := fun i => Nat.pos_of_dvd_of_pos (he_dvd i) hMpos
  have hq0 : q ≠ 0 := by omega
  have hqM : Nat.Coprime (30 ^ k) q := (Nat.Coprime.pow_right k hq).symm
  have hcop : ∀ i, Nat.Coprime (e i) q := fun i => Nat.Coprime.coprime_dvd_left (he_dvd i) hqM
  have hqndvd : ∀ n, q * n ∣ 30 ^ k → False := by
    intro n hn
    have h1 : q ∣ 30 ^ k := dvd_trans (dvd_mul_right q n) hn
    have h2 := Nat.Coprime.eq_one_of_dvd hqM.symm h1
    omega
  -- part B attached to a permutation `σ`, and the whole system
  let b : Equiv.Perm (Fin q) → Fin q → ℕ × ℕ := fun σ i => (q * e i, rho q (e i) (σ i))
  let Sys : Equiv.Perm (Fin q) → Finset (ℕ × ℕ) := fun σ => partA k ∪ Finset.univ.image (b σ)
  have hmemS : ∀ σ p, p ∈ Sys σ ↔ p ∈ partA k ∨ ∃ i, b σ i = p := by
    intro σ p
    simp only [Sys, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  -- on multiples of `30 ^ k`, the `i`-th congruence of part B is `z ≡ σ i (mod q)`
  have hbcov : ∀ σ i (z : ℤ), (30 : ℤ) ^ k ∣ z →
      (z ≡ ((b σ i).2 : ℤ) [ZMOD ((b σ i).1 : ℤ)] ↔
        z ≡ (((σ i : Fin q) : ℕ) : ℤ) [ZMOD (q : ℤ)]) := by
    intro σ i z hz
    have hdz : (e i : ℤ) ∣ z := by
      refine dvd_trans ?_ hz
      have := Int.natCast_dvd_natCast.mpr (he_dvd i)
      simpa using this
    rw [(rho_spec q (e i) (σ i) (hcop i) (he_pos i).ne' hq0).2.2 z]
    exact and_iff_right hdz
  have hcov : ∀ σ, Covers (Sys σ) := by
    intro σ z
    by_cases hz : (30 : ℤ) ^ k ∣ z
    · have hqpos : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
      have hnn : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hqpos.ne'
      have hlt : z % (q : ℤ) < q := Int.emod_lt_of_pos z hqpos
      let s : Fin q := ⟨(z % (q : ℤ)).toNat, by omega⟩
      refine ⟨b σ (σ.symm s), (hmemS σ _).mpr (Or.inr ⟨_, rfl⟩), ?_⟩
      rw [hbcov σ _ z hz, Equiv.apply_symm_apply]
      have hs : ((s : ℕ) : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hnn
      rw [hs]
      exact (Int.mod_modEq z q).symm
    · obtain ⟨p, hp, hpz⟩ := partA_covers k hk z hz
      exact ⟨p, (hmemS σ p).mpr (Or.inl hp), hpz⟩
  have hdist : ∀ σ, IsDistinctSystem x (Sys σ) := by
    intro σ
    constructor
    · intro p hp
      rcases (hmemS σ p).mp hp with hp | ⟨i, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := partA_basic k hk p hp
        have h4 := Nat.le_of_dvd hMpos h2
        have h5 : 30 ^ k ≤ q * 30 ^ k := Nat.le_mul_of_pos_left _ (by omega)
        exact ⟨h1, by omega, h3⟩
      · have h1 := (rho_spec q (e i) (σ i) (hcop i) (he_pos i).ne' hq0).1
        have h2 : e i ≤ 30 ^ k := Nat.le_of_dvd hMpos (he_dvd i)
        have h3 : q * e i ≤ q * 30 ^ k := Nat.mul_le_mul_left q h2
        have h4 : q * 1 ≤ q * e i := Nat.mul_le_mul_left q (he_pos i)
        refine ⟨?_, ?_, h1⟩
        · show 2 ≤ q * e i
          omega
        · show q * e i ≤ x
          omega
    · intro p hp p' hp' hpp
      rcases (hmemS σ p).mp (Finset.mem_coe.mp hp) with hp | ⟨i, rfl⟩ <;>
        rcases (hmemS σ p').mp (Finset.mem_coe.mp hp') with hp' | ⟨i', rfl⟩
      · exact partA_injOn k (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hp') hpp
      · exfalso
        have h1 := (partA_basic k hk p hp).2.1
        rw [hpp] at h1
        exact hqndvd _ h1
      · exfalso
        have h1 := (partA_basic k hk p' hp').2.1
        rw [← hpp] at h1
        exact hqndvd _ h1
      · have h1 : q * e i = q * e i' := hpp
        have h2 : i = i' := he_inj (Nat.eq_of_mul_eq_mul_left (by omega) h1)
        rw [h2]
  -- a minimal covering subsystem `T σ` of each system
  have hex : ∀ σ, ∃ T, T ⊆ Sys σ ∧ IsMinimalCovering T :=
    fun σ => exists_minimal_subcover _ (hcov σ)
  choose T hTsub hTmin using hex
  -- it contains all of part B
  have hbT : ∀ σ i, b σ i ∈ T σ := by
    intro σ i
    obtain ⟨-, -, hspec⟩ := rho_spec q (30 ^ k) (σ i) hqM hMpos.ne' hq0
    obtain ⟨hz1, hz2⟩ := (hspec (rho q (30 ^ k) (σ i) : ℤ)).mp (Int.ModEq.refl _)
    have hz30 : (30 : ℤ) ^ k ∣ (rho q (30 ^ k) (σ i) : ℤ) := by simpa using hz1
    obtain ⟨p, hpT, hpz⟩ := (hTmin σ).1 (rho q (30 ^ k) (σ i) : ℤ)
    rcases (hmemS σ p).mp (hTsub σ hpT) with hp | ⟨i', rfl⟩
    · exact absurd hpz (partA_avoids k _ hz30 p hp)
    · have h1 := (hbcov σ i' _ hz30).mp hpz
      have h2 : (((σ i : Fin q) : ℕ) : ℤ) ≡ (((σ i' : Fin q) : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
        hz2.symm.trans h1
      have h3 : ((σ i : Fin q) : ℕ) ≡ ((σ i' : Fin q) : ℕ) [MOD q] :=
        Int.natCast_modEq_iff.mp h2
      have h4 : ((σ i : Fin q) : ℕ) = ((σ i' : Fin q) : ℕ) :=
        Nat.ModEq.eq_of_lt_of_lt h3 (σ i).2 (σ i').2
      have h5 : i = i' := σ.injective (Fin.ext h4)
      rw [h5]; exact hpT
  -- so `σ` can be read off from `T σ`
  have hinj : Function.Injective T := by
    intro σ τ hστ
    apply Equiv.ext
    intro i
    apply Fin.ext
    have h1 := hbT σ i
    rw [hστ] at h1
    rcases (hmemS τ _).mp (hTsub τ h1) with hp | ⟨i', hi'⟩
    · exfalso
      exact hqndvd _ (partA_basic k hk _ hp).2.1
    · have h2 : q * e i' = q * e i := congrArg Prod.fst hi'
      have h3 : i' = i := he_inj (Nat.eq_of_mul_eq_mul_left (by omega) h2)
      subst h3
      have h4 : rho q (e i') (τ i') = rho q (e i') (σ i') := congrArg Prod.snd hi'
      have r1 := (rho_spec q (e i') (σ i') (hcop i') (he_pos i').ne' hq0).2.1
      have r2 := (rho_spec q (e i') (τ i') (hcop i') (he_pos i').ne' hq0).2.1
      rw [h4] at r2
      exact Nat.ModEq.eq_of_lt_of_lt (r1.symm.trans r2) (σ i').2 (τ i').2
  have hsub : Set.range T ⊆
      {S : Finset (ℕ × ℕ) | IsDistinctSystem x S ∧ IsMinimalCovering S} := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨⟨fun p hp => (hdist σ).1 p (hTsub σ hp), ?_⟩, hTmin σ⟩
    exact (hdist σ).2.mono (Finset.coe_subset.mpr (hTsub σ))
  calc q.factorial = Fintype.card (Equiv.Perm (Fin q)) := by
        rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Set.range T).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
          Nat.card_eq_fintype_card]
    _ ≤ F x := Set.ncard_le_ncard hsub (finite_systems x)

/-! ### the lower bound -/

lemma lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, Real.exp (Real.log x ^ (3 - ε)) ≤ (F x : ℝ) := by
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ x : ℕ in atTop, (1458000000 : ℝ) ≤ Real.log x ^ ε :=
    ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℕ in atTop, (3600 : ℝ) ≤ Real.log x := hL.eventually_ge_atTop 3600
  filter_upwards [h1, h2, eventually_ge_atTop (900 ^ 3)] with x hx1 hx2 hx3
  -- parameters: `900 ^ k ≤ x < 900 ^ (k + 1)` and `q ≡ 1 (mod 30)` just below `(k + 1) ^ 3`
  obtain ⟨k, hkdef⟩ : ∃ k, k = Nat.log 900 x := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hx3; norm_num at hx3
  have hk3 : 3 ≤ k := by
    rw [hkdef]; exact Nat.le_log_of_pow_le (by norm_num) hx3
  have hpow : 900 ^ k ≤ x := by rw [hkdef]; exact Nat.pow_log_le_self 900 hx0
  have hlt : x < 900 ^ (k + 1) := by
    rw [hkdef]; exact Nat.lt_pow_succ_log_self (by norm_num) x
  obtain ⟨N, hN⟩ : ∃ N, N = (k + 1) ^ 3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 30 * ((N - 1) / 30) + 1 := ⟨_, rfl⟩
  have hN64 : 64 ≤ N := by
    rw [hN]
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hqN : q ≤ N := by omega
  have hqN' : N ≤ q + 29 := by omega
  have hcop : Nat.Coprime q 30 := by
    rw [hq]
    exact (Nat.coprime_mul_left_add_left 1 30 ((N - 1) / 30)).mpr (Nat.coprime_one_left 30)
  have hNle : N ≤ 30 ^ k := by rw [hN]; exact cube_le_pow k (by omega)
  have hqk : q ≤ (k + 1) ^ 3 := by rw [← hN]; exact hqN
  have hx' : q * 30 ^ k ≤ x := by
    calc q * 30 ^ k ≤ 30 ^ k * 30 ^ k := Nat.mul_le_mul_right _ (hqN.trans hNle)
      _ = 900 ^ k := by rw [← mul_pow]; norm_num
      _ ≤ x := hpow
  have hF := factorial_le_F k q x (by omega) (by omega) hcop hqk hx'
  -- real estimates
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hlog : Real.log x < 900 * ((k : ℝ) + 1) := by
    have hxpos : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx0
    have h3 : (x : ℝ) < (900 : ℝ) ^ (k + 1) := by exact_mod_cast hlt
    have h4 : Real.log x < Real.log ((900 : ℝ) ^ (k + 1)) := Real.log_lt_log hxpos h3
    rw [Real.log_pow] at h4
    have h5 : Real.log 900 ≤ 900 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 900)
      linarith
    have h6 : ((k + 1 : ℕ) : ℝ) * Real.log 900 ≤ ((k + 1 : ℕ) : ℝ) * 900 :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    push_cast at h4 h6
    linarith
  have e1 : Real.log x ^ 3 < (900 * ((k : ℝ) + 1)) ^ 3 :=
    pow_lt_pow_left₀ hlog hLpos.le (by norm_num)
  have e2 : (N : ℝ) = ((k : ℝ) + 1) ^ 3 := by rw [hN]; push_cast; ring
  have e3 : (N : ℝ) ≤ (q : ℝ) + 29 := by exact_mod_cast hqN'
  have e4 : (3600 : ℝ) ^ 3 ≤ Real.log x ^ 3 := pow_le_pow_left₀ (by norm_num) hx2 3
  have e5 : (900 * ((k : ℝ) + 1)) ^ 3 = 729000000 * (N : ℝ) := by rw [e2]; ring
  rw [e5] at e1
  have hq_real : Real.log x ^ (3 - ε) ≤ (q : ℝ) := by
    rw [Real.rpow_sub hLpos]
    have e6 : Real.log x ^ (3 : ℝ) = Real.log x ^ 3 := by norm_cast
    rw [e6]
    have e7 : Real.log x ^ 3 / Real.log x ^ ε ≤ Real.log x ^ 3 / 1458000000 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hx1
    have e8 : Real.log x ^ 3 / 1458000000 ≤ (q : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      norm_num at e4
      linarith
    exact e7.trans e8
  calc Real.exp (Real.log x ^ (3 - ε)) ≤ Real.exp q := Real.exp_le_exp.mpr hq_real
    _ ≤ (q.factorial : ℝ) := exp_le_factorial q (by omega)
    _ ≤ (F x : ℝ) := by exact_mod_cast hF

lemma tendsto_F : Tendsto (fun x : ℕ => (F x : ℝ)) atTop atTop := by
  have h1 := lower 1 one_pos
  have h2 : Tendsto (fun x : ℕ => Real.exp (Real.log x ^ ((3 : ℝ) - 1))) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 - 1)).comp ?_
    exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop h1 h2

lemma upper : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, (F x : ℝ) ≤ Real.exp (C * x * Real.log x) := by
  refine ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hF : (F x : ℝ) ≤ ((x + 2 : ℕ) : ℝ) ^ (x + 1) := by exact_mod_cast F_le x
  refine hF.trans ?_
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hpos : (0 : ℝ) < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 : ((x + 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by push_cast; nlinarith
  have h2 : ((x + 2 : ℕ) : ℝ) ^ (x + 1) ≤ ((x : ℝ) ^ 2) ^ (x + 1) :=
    pow_le_pow_left₀ (by positivity) h1 _
  have h3 : ((x : ℝ) ^ 2) ^ (x + 1) = Real.exp (((2 * (x + 1) : ℕ) : ℝ) * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos, pow_mul]
  rw [h3] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') hlog]

end OMA.P_erdos_1188

theorem OMA.solution : type_of% @OMA.S_erdos_1188.main :=
  ⟨OMA.P_erdos_1188.tendsto_F, OMA.P_erdos_1188.lower, OMA.P_erdos_1188.upper⟩

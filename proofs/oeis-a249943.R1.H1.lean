import OMAReductions.R_oeis_a249943_R1

/-!
# A249943, step H1 of R1: every `b n` (n ≥ 1) is positive

This is the Yellowstone permutation theorem (Applegate, Havermann, Selcoe, Shevelev, Sloane,
Zumkeller, The Yellowstone Permutation, J. Integer Seq. 18 (2015), Theorem 1): A098550 hits every
positive integer, so the set defining `b n` is nonempty and does not contain `0`.
The Lean argument follows the structure of the oeis-a251716 proof in open-math-agents PR #81857
(xor2k, codex), re-derived for the A249943 definitions through a bridge from the lists `terms j`
(newest first) to the terms `y i`. Written by agent M1 (ptc-prover-bot).
-/

namespace OMA.P_oeis_a249943_R1_H1
open OMA.S_oeis_a249943

/-! ## Bridge: `y` read off the lists `terms j` -/

theorem terms_length (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

theorem terms_rev_succ (j : ℕ) : (terms (j + 1)).reverse = (terms j).reverse ++ [next (terms j)] := by
  simp [terms]

theorem terms_rev_getD (j k i : ℕ) (hi : i < j + 3) :
    (terms (j + k)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, terms_rev_succ, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, terms_length]; omega), ih]

theorem y_eq (j i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ j + 3) : y i = (terms j).reverse.getD (i - 1) 0 := by
  rw [y, if_neg (by omega)]
  rcases Nat.le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (terms_rev_getD i k (i - 1) (by omega)).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact terms_rev_getD j k (j + k - 1) (by omega)

theorem y_next (j : ℕ) : y (j + 4) = next (terms j) := by
  rw [y_eq (j + 1) (j + 4) (by omega) (by omega), terms_rev_succ,
    show j + 4 - 1 = (terms j).reverse.length by rw [List.length_reverse, terms_length]; omega]
  simp

theorem first_terms : y 1 = 1 ∧ y 2 = 2 ∧ y 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [y_eq 0 _ (by omega) (by omega)] <;> rfl

theorem terms_heads (j : ℕ) : (terms j).getD 0 0 = y (j + 3) ∧ (terms j).getD 1 0 = y (j + 2) := by
  induction j with
  | zero => exact ⟨first_terms.2.2.symm, first_terms.2.1.symm⟩
  | succ j ih =>
    refine ⟨?_, ?_⟩
    · show (next (terms j) :: terms j).getD 0 0 = y (j + 4)
      rw [y_next]; rfl
    · show (next (terms j) :: terms j).getD 1 0 = y (j + 3)
      rw [← ih.1]; rfl

theorem mem_terms {x j : ℕ} : x ∈ terms j ↔ ∃ i, 1 ≤ i ∧ i ≤ j + 3 ∧ y i = x := by
  induction j with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := first_terms
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨3, by omega, by omega, h3⟩
      · exact ⟨2, by omega, by omega, h2⟩
      · exact ⟨1, by omega, by omega, h1⟩
    · rintro ⟨i, hi, hi3, rfl⟩
      interval_cases i <;> simp [h1, h2, h3]
  | succ j ih =>
    show x ∈ next (terms j) :: terms j ↔ _
    rw [List.mem_cons, ih, ← y_next]
    constructor
    · rintro (rfl | ⟨i, hi, hn, rfl⟩)
      · exact ⟨j + 4, by omega, by omega, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hn, he⟩
      by_cases h : i = j + 4
      · exact Or.inl (h ▸ he.symm)
      · exact Or.inr ⟨i, hi, by omega, he⟩

/-! ## The list of the first `n` terms (oldest first) -/

noncomputable def build (n : ℕ) : List ℕ := (List.range n).map (fun i => y (i + 1))

theorem mem_build {x n : ℕ} : x ∈ build n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ y i = x := by
  simp only [build, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, hi, hn, rfl⟩
    exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hi]⟩

def eligible (n x : ℕ) : Prop :=
  0 < x ∧ x ∉ build (n + 2) ∧ Nat.Coprime x (y (n + 2)) ∧ ¬ Nat.Coprime x (y (n + 1))

theorem recurrence (n : ℕ) (hn : 1 ≤ n) : y (n + 3) = sInf {x | eligible n x} := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [show j + 1 + 3 = j + 4 by omega, y_next, next, (terms_heads j).1, (terms_heads j).2]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, eligible, mem_build, mem_terms,
    show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega]
  constructor
  · rintro ⟨h0, hm, hc, hs⟩
    refine ⟨h0, hm, hc, fun h => ?_⟩
    rw [Nat.Coprime] at h
    omega
  · rintro ⟨h0, hm, hc, hs⟩
    refine ⟨h0, hm, hc, ?_⟩
    have : Nat.gcd x (y (j + 2)) ≠ 0 := by
      intro h
      rw [Nat.gcd_eq_zero_iff] at h
      omega
    rw [Nat.Coprime] at hs
    omega

/-! ## The permutation argument -/

theorem eligible_exists {n : ℕ} (hp : 1 < y (n + 1)) (hv : 0 < y (n + 2))
    (hc : Nat.Coprime (y (n + 2)) (y (n + 1))) : ∃ x, eligible n x := by
  let B := (build (n + 2)).sum
  let k := y (n + 2) * (B + 1) + 1
  have hk : B < k := by
    dsimp [k]
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ y (n + 2) by omega)
    simp only [one_mul] at this
    omega
  let x := y (n + 1) * k
  have hx : k ≤ x := by
    dsimp [x]
    simpa using Nat.mul_le_mul_right k (show 1 ≤ y (n + 1) by omega)
  refine ⟨x, by omega, ?_, ?_, ?_⟩
  · intro hm
    have : x ≤ B := List.le_sum_of_mem hm
    omega
  · exact Nat.coprime_mul_iff_left.mpr
      ⟨hc.symm, (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)⟩
  · exact Nat.not_coprime_of_dvd_of_dvd hp (dvd_mul_right _ _) (dvd_refl _)

theorem state (n : ℕ) (hn : 1 ≤ n) :
    1 < y (n + 1) ∧ 1 < y (n + 2) ∧ Nat.Coprime (y (n + 2)) (y (n + 1)) ∧
      eligible n (y (n + 3)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have start : 1 < y (n + 1 + 1) ∧ 1 < y (n + 1 + 2) ∧
        Nat.Coprime (y (n + 1 + 2)) (y (n + 1 + 1)) := by
      by_cases h : n = 0
      · subst n
        rw [show 0 + 1 + 1 = 2 by decide, show 0 + 1 + 2 = 3 by decide,
          first_terms.2.1, first_terms.2.2]
        decide
      · obtain ⟨_, hp, _, he⟩ := ih (by omega)
        refine ⟨hp, ?_, he.2.2.1⟩
        change 1 < y (n + 3)
        by_contra! hh
        have heq : y (n + 3) = 1 := by have := he.1; omega
        exact he.2.2.2 (heq ▸ Nat.coprime_one_left _)
    refine ⟨start.1, start.2.1, start.2.2, ?_⟩
    rw [recurrence _ hn]
    exact Nat.sInf_mem (eligible_exists start.1 (by have := start.2.1; omega) start.2.2)

theorem chosen {n : ℕ} (hn : 1 ≤ n) : eligible n (y (n + 3)) :=
  (state n hn).2.2.2

theorem greedy {n x : ℕ} (hn : 1 ≤ n) (h : eligible n x) : y (n + 3) ≤ x := by
  rw [recurrence n hn]
  exact Nat.sInf_le h

theorem distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : y i ≠ y j := by
  intro h
  by_cases hj : j ≤ 3
  · obtain ⟨h1, h2, h3⟩ := first_terms
    interval_cases j <;> interval_cases i <;> simp_all
  · have he := chosen (n := j - 3) (by omega)
    have e : j - 3 + 3 = j := by omega
    rw [← e] at h
    exact he.2.1 (mem_build.mpr ⟨i, hi, by omega, h⟩)

theorem y_zero : y 0 = 0 := by simp [y]

theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < y i := by
  induction B with
  | zero =>
    refine ⟨4, fun i hi => ?_⟩
    have he := chosen (n := i - 3) (by omega)
    simpa [show i - 3 + 3 = i by omega] using he.1
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j ≥ N, y j = B + 1
    · obtain ⟨j, hj, he⟩ := h
      refine ⟨max 1 (j + 1), fun i hi => ?_⟩
      have := hN i (by omega)
      have hj1 : 1 ≤ j := by
        by_contra! hz
        have : j = 0 := by omega
        subst j
        rw [y_zero] at he
        omega
      have hne := distinct (i := j) (j := i) hj1 (by omega)
      omega
    · exact ⟨N, fun i hi => by have := hN i hi; have hn := not_exists.mp h i; omega⟩

def frequent (p : ℕ) : Prop := ∀ N : ℕ, ∃ i ≥ N, p ∣ y i

theorem avoids_of_not_frequent {p : ℕ} (h : ¬ frequent p) :
    ∃ N, ∀ i ≥ N, ¬ p ∣ y i := by
  simpa only [frequent, not_forall, not_exists, not_and] using h

theorem successor_avoids {p i : ℕ} (pp : Nat.Prime p) (hi : 2 ≤ i)
    (hp : p ∣ y i) : ¬ p ∣ y (i + 1) := by
  have hc := (state (i - 1) (by omega)).2.2.1
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hc
  exact fun h => Nat.not_coprime_of_dvd_of_dvd pp.one_lt h hp hc

theorem greedy_at {i x : ℕ} (hi : 2 ≤ i) (hx : 0 < x)
    (hu : x ∉ build (i + 1)) (hc : Nat.Coprime x (y (i + 1)))
    (hs : ¬ Nat.Coprime x (y i)) : y (i + 2) ≤ x := by
  have e₁ : i - 1 + 1 = i := by omega
  have e₂ : i - 1 + 2 = i + 1 := by omega
  have e₃ : i - 1 + 3 = i + 2 := by omega
  rw [← e₃]
  apply greedy (n := i - 1) (by omega)
  simpa only [eligible, e₁, e₂] using And.intro hx (And.intro hu (And.intro hc hs))

/-- If multiples of `p` stop, a fixed unused power of `p` times `q` is eligible whenever a late
term is divisible by `q`; so `q` frequent forces `p` frequent. -/
theorem frequent_transfer {q p : ℕ} (qq : Nat.Prime q) (pp : Nat.Prime p)
    (hq : frequent q) : frequent p := by
  by_contra hf
  obtain ⟨N, hN⟩ := avoids_of_not_frequent hf
  let B := (build N).sum
  let x := p ^ (B + 1) * q
  have hx : B < x := by
    have hpw : B < p ^ (B + 1) := by
      exact (Nat.lt_two_pow_self (n := B + 1)).trans_le' (by omega) |>.trans_le
        (Nat.pow_le_pow_left pp.two_le _)
    have := Nat.mul_le_mul_left (p ^ (B + 1)) (show 1 ≤ q by have := qq.two_le; omega)
    simp only [mul_one] at this
    exact hpw.trans_le this
  have hpx : p ∣ x := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
  have hqx : q ∣ x := dvd_mul_left _ _
  obtain ⟨M, hM⟩ := escapes x
  obtain ⟨i, hi, hqi⟩ := hq (max 2 (max N M))
  have hu : x ∉ build (i + 1) := by
    intro hm
    obtain ⟨j, hj, _, he⟩ := mem_build.mp hm
    by_cases hjN : N ≤ j
    · exact hN j hjN (he ▸ hpx)
    · have := List.le_sum_of_mem ((mem_build (n := N)).mpr ⟨j, hj, by omega, he⟩)
      change x ≤ B at this
      omega
  have hc : Nat.Coprime x (y (i + 1)) := Nat.coprime_mul_iff_left.mpr
    ⟨(pp.coprime_pow_of_not_dvd (hN _ (by omega))).symm,
      qq.coprime_iff_not_dvd.mpr (successor_avoids qq (by omega) hqi)⟩
  have hs := Nat.not_coprime_of_dvd_of_dvd qq.one_lt hqx hqi
  have := greedy_at (i := i) (by omega) (by omega) hu hc hs
  have := hM (i + 2) (by omega)
  omega

theorem avoid_small (B : ℕ) (h : ∀ p, Nat.Prime p → ¬ frequent p) :
    ∃ N, ∀ i ≥ N, ∀ p ≤ B, Nat.Prime p → ¬ p ∣ y i := by
  induction B with
  | zero => exact ⟨0, fun i _ p hp pp => by have := pp.two_le; omega⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases pp : Nat.Prime (B + 1)
    · obtain ⟨M, hM⟩ := avoids_of_not_frequent (h _ pp)
      refine ⟨max N M, fun i hi p hb hp => ?_⟩
      by_cases e : p = B + 1
      · subst p
        exact hM i (by omega)
      · exact hN i (by omega) p (by omega) hp
    · exact ⟨N, fun i hi p hb hp => hN i hi p (by
        by_contra! hh
        have e : p = B + 1 := by omega
        exact pp (e ▸ hp)) hp⟩

/-- Even terms recur: otherwise every prime eventually stops, so a late term sharing `q` with the
term two places back must be `q` itself (the unused even number `2 q` is also eligible), and two
such primes two apart would coincide. -/
theorem frequent_two : frequent 2 := by
  by_contra h
  have hall (p : ℕ) (pp : Nat.Prime p) : ¬ frequent p :=
    fun hp => h (frequent_transfer pp Nat.prime_two hp)
  obtain ⟨N, hN⟩ := avoids_of_not_frequent h
  let B := (build N).sum
  obtain ⟨M, hM⟩ := avoid_small B hall
  let K := max 2 (max N M)
  have prime_late (i : ℕ) (hi : K ≤ i) : Nat.Prime (y (i + 2)) := by
    have he := chosen (n := i - 1) (by dsimp [K] at hi; omega)
    rw [show i - 1 + 3 = i + 2 by dsimp [K] at hi; omega] at he
    have hs := he.2.2.2
    rw [show i - 1 + 1 = i by dsimp [K] at hi; omega] at hs
    obtain ⟨q, qq, hqa, hqi⟩ := Nat.Prime.not_coprime_iff_dvd.mp hs
    dsimp [K] at hi
    have hqB : B < q := by
      by_contra! hb
      exact hM i (by omega) q hb qq hqi
    have hu : 2 * q ∉ build (i + 1) := by
      intro hm
      obtain ⟨j, hj, _, hjq⟩ := mem_build.mp hm
      by_cases hjN : N ≤ j
      · exact hN j hjN (hjq ▸ dvd_mul_right _ _)
      · have hb := List.le_sum_of_mem ((mem_build (n := N)).mpr ⟨j, hj, by omega, hjq⟩)
        change 2 * q ≤ B at hb
        omega
    have hc := Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (hN _ (by omega)),
        qq.coprime_iff_not_dvd.mpr (successor_avoids qq (by omega) hqi)⟩
    have hd : ¬ Nat.Coprime (2 * q) (y i) :=
      Nat.not_coprime_of_dvd_of_dvd qq.one_lt (dvd_mul_left _ _) hqi
    have hb := greedy_at (i := i) (by omega) (by omega) hu hc hd
    obtain ⟨k, hk⟩ := hqa
    have hk1 : k = 1 := by
      have hkp : 0 < k := by
        by_contra! hz
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        exact (Nat.ne_of_gt he.1) hk
      have hk2 : k ≤ 2 := by
        by_contra! hh
        have ht := Nat.mul_le_mul_left q (show 3 ≤ k by omega)
        omega
      by_contra! hh
      have e : k = 2 := by omega
      exact hN (i + 2) (by omega) (hk ▸ e ▸ dvd_mul_left 2 q)
    simpa [hk, hk1] using qq
  have pi := prime_late K le_rfl
  have pj := prime_late (K + 2) (by omega)
  have he := chosen (n := K + 1) (by omega)
  obtain ⟨q, qq, hqj, hqi⟩ := Nat.Prime.not_coprime_iff_dvd.mp he.2.2.2
  have ei := (Nat.dvd_prime pi).mp hqi
  have ej := (Nat.dvd_prime pj).mp hqj
  change q ∣ y (K + 2) at hqi
  change q ∣ y (K + 4) at hqj
  change q = 1 ∨ q = y (K + 2) at ei
  change q = 1 ∨ q = y (K + 4) at ej
  have hne := qq.ne_one
  exact distinct (i := K + 2) (j := K + 4) (by omega) (by omega) (by omega)

theorem occurs_prime {p : ℕ} (pp : Nat.Prime p) : ∃ i ≥ 1, y i = p := by
  by_contra h
  obtain ⟨M, hM⟩ := escapes p
  obtain ⟨i, hi, hp⟩ := frequent_transfer Nat.prime_two pp frequent_two (max 2 M)
  have hu : p ∉ build (i + 1) := by
    intro hm
    obtain ⟨j, hj, _, he⟩ := mem_build.mp hm
    exact h ⟨j, hj, he⟩
  have hc := pp.coprime_iff_not_dvd.mpr (successor_avoids pp (by omega) hp)
  have hd := pp.dvd_iff_not_coprime.mp hp
  have := greedy_at (i := i) (by omega) pp.pos hu hc hd
  have := hM (i + 2) (by omega)
  omega

theorem occurs (m : ℕ) (hm : 1 ≤ m) : ∃ i ≥ 1, y i = m := by
  by_cases e : m = 1
  · exact ⟨1, le_rfl, first_terms.1.trans e.symm⟩
  by_contra h
  have missing (n : ℕ) : m ∉ build n := by
    intro hm
    obtain ⟨i, hi, _, he⟩ := mem_build.mp hm
    exact h ⟨i, hi, he⟩
  obtain ⟨M, hM⟩ := escapes m
  have propagate (i : ℕ) (hi : max 2 M ≤ i) (hd : ¬ Nat.Coprime m (y i)) :
      ¬ Nat.Coprime m (y (i + 1)) := by
    intro hc
    have := greedy_at (i := i) (by omega) (by omega) (missing _) hc hd
    have := hM (i + 2) (by omega)
    omega
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd e
  obtain ⟨i, hi, hpi⟩ := frequent_transfer Nat.prime_two pp frequent_two (max 2 M)
  have tail (j : ℕ) (hj : i ≤ j) : ¬ Nat.Coprime m (y j) := by
    induction j, hj using Nat.le_induction with
    | base => exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt hp hpi
    | succ j hj ih => exact propagate j (hi.trans hj) ih
  let B := (build i).sum
  obtain ⟨q, hq, qq⟩ := Nat.exists_infinite_primes (max B m + 1)
  obtain ⟨j, hj, hej⟩ := occurs_prime qq
  have hij : i ≤ j := by
    by_contra! hj'
    have := List.le_sum_of_mem ((mem_build (n := i)).mpr ⟨j, hj, hj'.le, hej⟩)
    change q ≤ B at this
    omega
  have hmq : m < q := by omega
  apply tail j hij
  rw [hej]
  exact (Nat.coprime_of_lt_prime (by omega) hmq qq).symm

/-! ## Positivity of `b` -/

theorem cover (n : ℕ) : ∃ k, ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y j = i := by
  induction n with
  | zero => exact ⟨0, fun i hi hn => by omega⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j0, hj0, he0⟩ := occurs (n + 1) (by omega)
    refine ⟨max k j0, fun i hi hn => ?_⟩
    by_cases h : i = n + 1
    · exact ⟨j0, hj0, le_max_right _ _, h ▸ he0⟩
    · obtain ⟨j, hj, hjk, he⟩ := hk i hi (by omega)
      exact ⟨j, hj, hjk.trans (le_max_left _ _), he⟩

theorem b_pos : OMA.R_oeis_a249943_R1.H1 := by
  intro n hn
  obtain ⟨k, hk⟩ := cover n
  have hmem := Nat.sInf_mem (s := {k : ℕ | ∀ i : ℕ, 1 ≤ i → i ≤ n →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y j = i}) ⟨k, hk⟩
  rw [b]
  by_contra h0
  have hz : sInf {k : ℕ | ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y j = i} = 0 := by
    omega
  rw [hz] at hmem
  obtain ⟨j, hj, hj0, -⟩ := hmem 1 le_rfl hn
  omega

end OMA.P_oeis_a249943_R1_H1

theorem OMA.solution : OMA.R_oeis_a249943_R1.H1 := OMA.P_oeis_a249943_R1_H1.b_pos


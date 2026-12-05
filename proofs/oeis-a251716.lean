import OMAStatements.S_oeis_a251716

namespace Yellowstone
open OMA.S_oeis_a251716

private theorem length_build (n : ℕ) : (build n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

private theorem a_succ (n : ℕ) : a (n + 1) = step (build n) := rfl

private theorem mem_build {x n : ℕ} :
    x ∈ build n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    rw [build, List.mem_cons, ih, ← a_succ]
    constructor
    · rintro (rfl | ⟨i, hi, hn, rfl⟩)
      · exact ⟨n + 1, by omega, by omega, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hn, he⟩
      by_cases h : i = n + 1
      · exact Or.inl (h ▸ he.symm)
      · exact Or.inr ⟨i, hi, by omega, he⟩

private def eligible (n x : ℕ) : Prop :=
  0 < x ∧ x ∉ build (n + 2) ∧ Nat.Coprime x (a (n + 2)) ∧ ¬ Nat.Coprime x (a (n + 1))

private theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 3) = sInf {x | eligible n x} := by
  rw [a_succ, step, length_build, if_neg (by omega)]
  rfl

private theorem first_terms : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 := by
  have h (n : ℕ) (hn : n < 3) : a (n + 1) = n + 1 := by
    rw [a_succ, step, length_build, if_pos hn]
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩

private theorem eligible_exists {n : ℕ} (hp : 1 < a (n + 1)) (hv : 0 < a (n + 2))
    (hc : Nat.Coprime (a (n + 2)) (a (n + 1))) : ∃ x, eligible n x := by
  let B := (build (n + 2)).sum
  let k := a (n + 2) * (B + 1) + 1
  have hk : B < k := by
    dsimp [k]
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ a (n + 2) by omega)
    simp only [one_mul] at this
    omega
  let x := a (n + 1) * k
  have hx : k ≤ x := by
    dsimp [x]
    simpa using Nat.mul_le_mul_right k (show 1 ≤ a (n + 1) by omega)
  refine ⟨x, by omega, ?_, ?_, ?_⟩
  · intro hm
    have : x ≤ B := List.le_sum_of_mem hm
    omega
  · exact Nat.coprime_mul_iff_left.mpr
      ⟨hc.symm, (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)⟩
  · exact Nat.not_coprime_of_dvd_of_dvd hp (dvd_mul_right _ _) (dvd_refl _)

private theorem state (n : ℕ) (hn : 1 ≤ n) :
    1 < a (n + 1) ∧ 1 < a (n + 2) ∧ Nat.Coprime (a (n + 2)) (a (n + 1)) ∧
      eligible n (a (n + 3)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have start : 1 < a (n + 1 + 1) ∧ 1 < a (n + 1 + 2) ∧
        Nat.Coprime (a (n + 1 + 2)) (a (n + 1 + 1)) := by
      by_cases h : n = 0
      · subst n
        rw [show 0 + 1 + 1 = 2 by decide, show 0 + 1 + 2 = 3 by decide,
          first_terms.2.1, first_terms.2.2]
        decide
      · obtain ⟨_, hp, _, he⟩ := ih (by omega)
        refine ⟨hp, ?_, he.2.2.1⟩
        change 1 < a (n + 3)
        by_contra! hh
        have heq : a (n + 3) = 1 := by have := he.1; omega
        exact he.2.2.2 (heq ▸ Nat.coprime_one_left _)
    refine ⟨start.1, start.2.1, start.2.2, ?_⟩
    rw [recurrence _ hn]
    exact Nat.sInf_mem (eligible_exists start.1 (by have := start.2.1; omega) start.2.2)

private theorem chosen {n : ℕ} (hn : 1 ≤ n) : eligible n (a (n + 3)) :=
  (state n hn).2.2.2

private theorem greedy {n x : ℕ} (hn : 1 ≤ n) (h : eligible n x) : a (n + 3) ≤ x := by
  rw [recurrence n hn]
  exact Nat.sInf_le h

private theorem distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro h
  by_cases hj : j ≤ 3
  · obtain ⟨h1, h2, h3⟩ := first_terms
    interval_cases j <;> interval_cases i <;> simp_all
  · have he := chosen (n := j - 3) (by omega)
    have e : j - 3 + 3 = j := by omega
    rw [← e] at h
    exact he.2.1 (mem_build.mpr ⟨i, hi, by omega, h⟩)

private theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < a i := by
  induction B with
  | zero =>
    refine ⟨4, fun i hi => ?_⟩
    have he := chosen (n := i - 3) (by omega)
    simpa [show i - 3 + 3 = i by omega] using he.1
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j ≥ N, a j = B + 1
    · obtain ⟨j, hj, he⟩ := h
      refine ⟨max 1 (j + 1), fun i hi => ?_⟩
      have := hN i (by omega)
      have hne := distinct (i := j) (j := i) (by
        have := hN 0
        by_contra! hz
        have : j = 0 := by omega
        subst j
        simp [a, build] at he) (by omega)
      omega
    · exact ⟨N, fun i hi => by have := hN i hi; have hn := not_exists.mp h i; omega⟩

private def frequent (p : ℕ) : Prop := ∀ N : ℕ, ∃ i ≥ N, p ∣ a i

private theorem avoids_of_not_frequent {p : ℕ} (h : ¬ frequent p) :
    ∃ N, ∀ i ≥ N, ¬ p ∣ a i := by
  simpa only [frequent, not_forall, not_exists, not_and] using h

private theorem successor_avoids {p i : ℕ} (pp : Nat.Prime p) (hi : 2 ≤ i)
    (hp : p ∣ a i) : ¬ p ∣ a (i + 1) := by
  have hc := (state (i - 1) (by omega)).2.2.1
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hc
  exact fun h => Nat.not_coprime_of_dvd_of_dvd pp.one_lt h hp hc

private theorem greedy_at {i x : ℕ} (hi : 2 ≤ i) (hx : 0 < x)
    (hu : x ∉ build (i + 1)) (hc : Nat.Coprime x (a (i + 1)))
    (hs : ¬ Nat.Coprime x (a i)) : a (i + 2) ≤ x := by
  have e₁ : i - 1 + 1 = i := by omega
  have e₂ : i - 1 + 2 = i + 1 := by omega
  have e₃ : i - 1 + 3 = i + 2 := by omega
  rw [← e₃]
  apply greedy (n := i - 1) (by omega)
  simpa only [eligible, e₁, e₂] using And.intro hx (And.intro hu (And.intro hc hs))

-- If multiples of p stop, a fixed unused p-power times q is eligible
-- whenever a sufficiently late term is divisible by q.
private theorem frequent_transfer {q p : ℕ} (qq : Nat.Prime q) (pp : Nat.Prime p)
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
  have hc : Nat.Coprime x (a (i + 1)) := Nat.coprime_mul_iff_left.mpr
    ⟨(pp.coprime_pow_of_not_dvd (hN _ (by omega))).symm,
      qq.coprime_iff_not_dvd.mpr (successor_avoids qq (by omega) hqi)⟩
  have hs := Nat.not_coprime_of_dvd_of_dvd qq.one_lt hqx hqi
  have := greedy_at (i := i) (by omega) (by omega) hu hc hs
  have := hM (i + 2) (by omega)
  omega

private theorem avoid_small (B : ℕ) (h : ∀ p, Nat.Prime p → ¬ frequent p) :
    ∃ N, ∀ i ≥ N, ∀ p ≤ B, Nat.Prime p → ¬ p ∣ a i := by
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

-- If even terms stop, all primes eventually stop dividing the terms.
-- A late chosen term sharing q with the term two places back must then
-- be q itself, since the unused even number 2 * q is also eligible.
private theorem frequent_two : frequent 2 := by
  by_contra h
  have hall (p : ℕ) (pp : Nat.Prime p) : ¬ frequent p :=
    fun hp => h (frequent_transfer pp Nat.prime_two hp)
  obtain ⟨N, hN⟩ := avoids_of_not_frequent h
  let B := (build N).sum
  obtain ⟨M, hM⟩ := avoid_small B hall
  let K := max 2 (max N M)
  have prime_late (i : ℕ) (hi : K ≤ i) : Nat.Prime (a (i + 2)) := by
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
    have hd : ¬ Nat.Coprime (2 * q) (a i) :=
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
  change q ∣ a (K + 2) at hqi
  change q ∣ a (K + 4) at hqj
  change q = 1 ∨ q = a (K + 2) at ei
  change q = 1 ∨ q = a (K + 4) at ej
  have hne := qq.ne_one
  exact distinct (i := K + 2) (j := K + 4) (by omega) (by omega) (by omega)

private theorem occurs_prime {p : ℕ} (pp : Nat.Prime p) : ∃ i ≥ 1, a i = p := by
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

private theorem occurs (m : ℕ) (hm : 1 ≤ m) : ∃ i ≥ 1, a i = m := by
  by_cases e : m = 1
  · exact ⟨1, le_rfl, first_terms.1.trans e.symm⟩
  by_contra h
  have missing (n : ℕ) : m ∉ build n := by
    intro hm
    obtain ⟨i, hi, _, he⟩ := mem_build.mp hm
    exact h ⟨i, hi, he⟩
  obtain ⟨M, hM⟩ := escapes m
  -- An omitted m forces the tail to share a prime factor with m
  -- as soon as one sufficiently late term shares such a factor.
  have propagate (i : ℕ) (hi : max 2 M ≤ i) (hd : ¬ Nat.Coprime m (a i)) :
      ¬ Nat.Coprime m (a (i + 1)) := by
    intro hc
    have := greedy_at (i := i) (by omega) (by omega) (missing _) hc hd
    have := hM (i + 2) (by omega)
    omega
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd e
  obtain ⟨i, hi, hpi⟩ := frequent_transfer Nat.prime_two pp frequent_two (max 2 M)
  have tail (j : ℕ) (hj : i ≤ j) : ¬ Nat.Coprime m (a j) := by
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

private theorem permutation (m : ℕ) (hm : 1 ≤ m) : ∃! i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨i, hi, he⟩ := occurs m hm
  refine ⟨i, ⟨hi, he⟩, ?_⟩
  rintro j ⟨hj, hje⟩
  rcases lt_trichotomy j i with h | h | h
  · exact False.elim (distinct hj h (hje.trans he.symm))
  · exact h
  · exact False.elim (distinct hi h (he.trans hje.symm))

private theorem step_eq {l : List ℕ} {x : ℕ} (hl : ¬ l.length < 3)
    (hx : 0 < x ∧ x ∉ l ∧ Nat.Coprime x (l.getD 0 0) ∧ ¬ Nat.Coprime x (l.getD 1 0))
    (hmin : ∀ y < x, ¬ (0 < y ∧ y ∉ l ∧ Nat.Coprime y (l.getD 0 0) ∧
      ¬ Nat.Coprime y (l.getD 1 0))) : step l = x := by
  rw [step, if_neg hl]
  refine le_antisymm (Nat.sInf_le hx) ?_
  by_contra! h
  apply hmin _ h
  exact Nat.sInf_mem (s := {y : ℕ | 0 < y ∧ y ∉ l ∧ Nat.Coprime y (l.getD 0 0) ∧
    ¬ Nat.Coprime y (l.getD 1 0)}) ⟨x, hx⟩

private theorem seventh : a 7 = 15 := by
  have hb3 : build 3 = [3, 2, 1] := by
    rw [build, ← a_succ, first_terms.2.2, build, ← a_succ, first_terms.2.1,
      build, ← a_succ, first_terms.1, build]
  have hb4 : build 4 = [4, 3, 2, 1] := by
    rw [build, hb3, step_eq (x := 4) (by decide) (by decide)]
    intro y hy
    interval_cases y <;> decide
  have hb5 : build 5 = [9, 4, 3, 2, 1] := by
    rw [build, hb4, step_eq (x := 9) (by decide) (by decide)]
    intro y hy
    interval_cases y <;> decide
  have hb6 : build 6 = [8, 9, 4, 3, 2, 1] := by
    rw [build, hb5, step_eq (x := 8) (by decide) (by decide)]
    intro y hy
    interval_cases y <;> decide
  rw [a_succ, hb6, step_eq (x := 15) (by decide) (by decide)]
  intro y hy
  interval_cases y <;> decide

private theorem array_repeats :
    ¬ (∀ m : ℕ, 2 ≤ m → ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ T p.1 p.2 = m) := by
  intro h
  have appears (p : ℕ) (pp : Nat.Prime p) (hp : p ∣ 15) :
      ∃ w : ℕ × ℕ, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ T w.1 w.2 = 7 ∧
        Nat.nth Nat.Prime (w.1 - 1) = p := by
    let n := Nat.count Nat.Prime p
    have hn : Nat.nth Nat.Prime n = p := Nat.nth_count pp
    let P := fun i => 1 ≤ i ∧ Nat.nth Nat.Prime n ∣ a i
    have hP : P 7 := by dsimp [P]; rw [hn, seventh]; exact ⟨by decide, hp⟩
    refine ⟨(n + 1, Nat.count P 7 + 1), by omega, by omega, ?_, ?_⟩
    · simpa only [T, Nat.add_sub_cancel] using Nat.nth_count hP
    · simpa only [Nat.add_sub_cancel] using hn
  obtain ⟨w, hw₁, hw₂, hw, h3⟩ := appears 3 (by decide) (by decide)
  obtain ⟨v, hv₁, hv₂, hv, h5⟩ := appears 5 (by decide) (by decide)
  obtain ⟨u, _, hu⟩ := h 7 (by decide)
  have e : w = v := (hu w ⟨hw₁, hw₂, hw⟩).trans (hu v ⟨hv₁, hv₂, hv⟩).symm
  rw [e, h5] at h3
  omega

end Yellowstone

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a251716.main) := by
  intro h
  exact Yellowstone.array_repeats (h.mp Yellowstone.permutation)

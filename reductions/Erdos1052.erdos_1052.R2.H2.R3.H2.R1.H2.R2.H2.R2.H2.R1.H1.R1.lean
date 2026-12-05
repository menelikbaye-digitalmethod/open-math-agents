import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1

open scoped BigOperators

-- The parent credits Denyven, PR 45259, for this factorization.
private theorem split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

private theorem reachable_iff {c u k : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (ord : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c)
    (bal : u * (∏ q ∈ S, (q + 1)) = 2 ^ k * c * (∏ q ∈ S, q)) :
    let P (q : ℕ) := q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c
    let E (x y : ℕ) := P y ∧ y ∣ x + 1
    ∀ q : ℕ, q ∈ S ↔ ∃ r, P r ∧ r ∣ u ∧ Relation.ReflTransGen E r q := by
  classical
  intro P E q
  have pair (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨(ord p hp).1, (ord p hp).2.1⟩
  have kernel (p : ℕ) (pp : p.Prime) (d : p ∣ c) : p ∈ c.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, d, hc.ne'⟩
  have eq : u * 1 * (∏ p ∈ S, (p + 1)) = 2 ^ k * c * (∏ p ∈ S, p) := by
    simpa only [mul_one] using bal
  obtain ⟨step, seed, _⟩ := OMA.LayerBudget.Generic.facts pair kernel eq
  have outside (p : ℕ) (hp : P p) : p ∉ c.primeFactors :=
    fun h => hp.2.2 (Nat.dvd_of_mem_primeFactors h)
  constructor
  · intro hq
    by_contra h
    let M := S.filter (fun x => ¬ ∃ r, P r ∧ r ∣ u ∧ Relation.ReflTransGen E r x)
    have mn : M.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
    let m := M.max' mn
    have mm : m ∈ M := Finset.max'_mem M mn
    obtain ⟨ms, missing⟩ := Finset.mem_filter.mp mm
    have incoming : m ∣ u * (∏ p ∈ S, (p + 1)) := by
      rw [bal]
      exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) ms).mul_left _
    apply missing
    rcases (ord m ms).1.dvd_mul.mp incoming with root | shifted
    · exact ⟨m, ord m ms, root, Relation.ReflTransGen.refl⟩
    · obtain ⟨p, ps, d⟩ := ((ord m ms).1.prime.dvd_finsetProd_iff _).mp shifted
      have twice := OMA.LayerBudget.two_mul_le
        (ord m ms).1 (ord m ms).2.1 (ord p ps).1 (ord p ps).2.1 d
      have lt : m < p := by
        have := (ord m ms).1.two_le
        omega
      have reached : ∃ r, P r ∧ r ∣ u ∧ Relation.ReflTransGen E r p := by
        by_contra no
        have pm : p ∈ M := Finset.mem_filter.mpr ⟨ps, no⟩
        exact lt.not_ge (Finset.le_max' M p pm)
      obtain ⟨r, rp, rd, path⟩ := reached
      exact ⟨r, rp, rd, path.tail (show E p m from ⟨ord m ms, d⟩)⟩
  · rintro ⟨r, rp, rd, path⟩
    have start : r ∈ S := seed r rp.1 rp.2.1 (outside r rp) rd
    induction path with
    | refl => exact start
    | tail prev edge ih =>
      obtain ⟨hp, hd⟩ := edge
      exact step _ hp.1 hp.2.1 (outside _ hp) _ ih hd

private theorem subset_ratio_lt {a c U : ℕ} {S T : Finset ℕ} (hc : 0 < c)
    (prime : ∀ q ∈ S, q.Prime) (sub : T ⊆ S)
    (flat : (2 ^ a + 1) * U * (∏ q ∈ S, (q + 1)) =
      2 ^ (a + 1) * c * (∏ q ∈ S, q)) :
    U * (∏ q ∈ T, (q + 1)) < 2 * c * (∏ q ∈ T, q) := by
  classical
  let R := S \ T
  have rp : 0 < ∏ q ∈ R, q :=
    Finset.prod_pos (fun q h => (prime q (Finset.mem_sdiff.mp h).1).pos)
  have tp : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q h => (prime q (sub h)).pos)
  have grow : (∏ q ∈ R, q) ≤ ∏ q ∈ R, (q + 1) :=
    Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  rw [← Finset.prod_sdiff sub (f := fun q : ℕ => q + 1),
      ← Finset.prod_sdiff sub (f := fun q : ℕ => q)] at flat
  change (2 ^ a + 1) * U * ((∏ q ∈ R, (q + 1)) * ∏ q ∈ T, (q + 1)) =
    2 ^ (a + 1) * c * ((∏ q ∈ R, q) * ∏ q ∈ T, q) at flat
  have scaled : (2 ^ a + 1) * (U * (∏ q ∈ T, (q + 1))) * (∏ q ∈ R, q) ≤
      (2 ^ (a + 1) * c * (∏ q ∈ T, q)) * (∏ q ∈ R, q) := calc
    _ = ((2 ^ a + 1) * U * (∏ q ∈ T, (q + 1))) * (∏ q ∈ R, q) := by ring
    _ ≤ ((2 ^ a + 1) * U * (∏ q ∈ T, (q + 1))) * (∏ q ∈ R, (q + 1)) :=
      Nat.mul_le_mul_left _ grow
    _ = _ := by linear_combination flat
  have upper := Nat.le_of_mul_le_mul_right scaled rp
  rw [pow_succ] at upper
  by_contra! lower
  have lower' := Nat.mul_le_mul_left (2 ^ a + 1) lower
  nlinarith only [upper, lower', Nat.mul_pos hc tp]

def H1 : Prop := by
  classical
  exact ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ∃ A : ℕ, ∀ n : ℕ,
      let a := 2 * n + 1
      let u := (2 ^ a + 1) * U
      let P (q : ℕ) := q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c
      let T := (Finset.Icc 3 u).filter fun q =>
        ∃ r, P r ∧ r ∣ u ∧
          Relation.ReflTransGen (fun x y => P y ∧ y ∣ x + 1) r q
      let N := u * (∏ q ∈ T, (q + 1))
      5 ≤ a → 4 ≤ T.card → U < 2 * c → (¬ 3 ∣ c → 2 * U < 3 * c) →
      (∀ r ∈ c.primeFactors, N.factorization r = c.factorization r) →
      (∀ r ∈ T, N.factorization r = 1) → N.factorization 2 = a + 1 → a ≤ A

def H2 : Prop := by
  classical
  exact ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ∃ A : ℕ, ∀ n : ℕ,
      let a := 4 * n
      let u := (2 ^ a + 1) * U
      let P (q : ℕ) := q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c
      let T := (Finset.Icc 3 u).filter fun q =>
        ∃ r, P r ∧ r ∣ u ∧
          Relation.ReflTransGen (fun x y => P y ∧ y ∣ x + 1) r q
      let N := u * (∏ q ∈ T, (q + 1))
      5 ≤ a → 4 ≤ T.card → U < 2 * c →
      (Odd n → ¬ 17 ∣ c → 9 * U < 17 * c) →
      (∀ r ∈ c.primeFactors, N.factorization r = c.factorization r) →
      (∀ r ∈ T, N.factorization r = 1) → N.factorization 2 = a + 1 → a ≤ A

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  classical
  intro h1 h2 c hc squareful
  obtain ⟨A, hA⟩ := h1 c hc squareful
  obtain ⟨B, hB⟩ := h2 c hc squareful
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨max A B, ?_⟩
  intro a S b u ar ha hs hsub hpr hbal
  let v := (2 ^ a + 1) * U
  have usplit : u = v := split_core (a := a) (by omega) hc
  have powb : 2 ^ (a + 1) * c = 2 * b := by
    dsimp only [b]
    rw [pow_succ]
    ac_rfl
  have flat : v * (∏ q ∈ S, (q + 1)) = 2 ^ (a + 1) * c * (∏ q ∈ S, q) := by
    rw [← usplit, powb]
    simpa only [Nat.add_comm 1] using hbal
  let P (q : ℕ) := q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c
  have ord (q : ℕ) (hq : q ∈ S) : P q :=
    ⟨(hpr q hq).1, by have := (Finset.mem_Icc.mp (hsub hq)).1; omega,
      fun d => (hpr q hq).2 (dvd_mul_of_dvd_right d _)⟩
  let T := (Finset.Icc 3 v).filter fun q =>
    ∃ r, P r ∧ r ∣ v ∧ Relation.ReflTransGen (fun x y => P y ∧ y ∣ x + 1) r q
  have reach := reachable_iff hc.pos ord flat
  have support : S = T := by
    ext q
    constructor
    · intro hq
      exact Finset.mem_filter.mpr ⟨usplit ▸ hsub hq, (reach q).mp hq⟩
    · intro hq
      exact (reach q).mpr (Finset.mem_filter.mp hq).2
  have seed_mem (q : ℕ) (pq : P q) (d : q ∣ 2 ^ a + 1) : q ∈ S :=
    (reach q).mpr ⟨q, pq, dvd_mul_of_dvd_left d U, Relation.ReflTransGen.refl⟩
  have prime (q : ℕ) (hq : q ∈ S) : q.Prime := (ord q hq).1
  have subset_bound (F : Finset ℕ) (sub : F ⊆ S) :
      U * (∏ q ∈ F, (q + 1)) < 2 * c * (∏ q ∈ F, q) :=
    subset_ratio_lt (a := a) hc.pos prime sub flat
  have plain : U < 2 * c := by
    simpa only [Finset.prod_empty, mul_one] using subset_bound ∅ (Finset.empty_subset S)
  have odd_core : ¬ 2 ∣ c := fun d =>
    (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr d)
  have p0 : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have two0 : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have prod_value (r : ℕ) :
      (∏ q ∈ S, q).factorization r = if r ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun q hq => (prime q hq).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q hq => by rw [(prime q hq).factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r _
  have value (r : ℕ) :
      (v * (∏ q ∈ S, (q + 1))).factorization r =
        ((2 : ℕ) ^ (a + 1)).factorization r + c.factorization r +
          (if r ∈ S then 1 else 0) := by
    rw [flat]
    simp only [Nat.factorization_mul (mul_ne_zero two0 hc.pos.ne') p0,
      Nat.factorization_mul two0 hc.pos.ne', Finsupp.add_apply, prod_value]
  have twos : (v * (∏ q ∈ S, (q + 1))).factorization 2 = a + 1 := by
    have off : 2 ∉ S := fun h => (ord 2 h).2.1 rfl
    simp only [value, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd odd_core, if_neg off, add_zero]
  have core (r : ℕ) (hr : r ∈ c.primeFactors) :
      (v * (∏ q ∈ S, (q + 1))).factorization r = c.factorization r := by
    obtain ⟨pr, rd, _⟩ := Nat.mem_primeFactors.mp hr
    have off : r ∉ S := fun h => (ord r h).2.2 rd
    have nd : ¬ r ∣ (2 : ℕ) ^ (a + 1) := by
      intro d
      have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)
      exact odd_core (e ▸ rd)
    simp only [value, Nat.factorization_eq_zero_of_not_dvd nd, if_neg off, zero_add, add_zero]
  have simple (r : ℕ) (hr : r ∈ S) : (v * (∏ q ∈ S, (q + 1))).factorization r = 1 := by
    have nd : ¬ r ∣ (2 : ℕ) ^ (a + 1) := fun d =>
      (ord r hr).2.1 ((Nat.prime_dvd_prime_iff_eq (prime r hr) Nat.prime_two).mp
        ((prime r hr).dvd_of_dvd_pow d))
    simp only [value, Nat.factorization_eq_zero_of_not_dvd nd,
      Nat.factorization_eq_zero_of_not_dvd (ord r hr).2.2, if_pos hr, zero_add]
  rw [support] at hs core simple twos
  by_cases parity : a % 2 = 1
  · have repr : 2 * (a / 2) + 1 = a := by omega
    have odd : Odd a := ⟨a / 2, by omega⟩
    have cut (off : ¬ 3 ∣ c) : 2 * U < 3 * c := by
      have d : 3 ∣ 2 ^ a + 1 := by
        simpa using odd.nat_add_dvd_pow_add_pow 2 1
      have mem := seed_mem 3 ⟨Nat.prime_three, by decide, off⟩ d
      have bound := subset_bound {3} (Finset.singleton_subset_iff.mpr mem)
      simp only [Finset.prod_singleton] at bound
      omega
    have test := hA (a / 2)
    dsimp only at test
    rw [repr] at test
    exact (test ha hs plain cut core simple twos).trans (le_max_left A B)
  · have repr : 4 * (a / 4) = a := by omega
    have cut (odd : Odd (a / 4)) (off : ¬ 17 ∣ c) : 9 * U < 17 * c := by
      have d : 17 ∣ 2 ^ a + 1 := by
        rw [← repr, pow_mul]
        simpa using odd.nat_add_dvd_pow_add_pow 16 1
      have mem := seed_mem 17 ⟨by decide, by decide, off⟩ d
      have bound := subset_bound {17} (Finset.singleton_subset_iff.mpr mem)
      simp only [Finset.prod_singleton] at bound
      omega
    have test := hB (a / 4)
    dsimp only at test
    rw [repr] at test
    exact (test ha hs plain cut core simple twos).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1

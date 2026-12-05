import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H2
-- Credit: @salesforceMekel
-- For the simple odd primes P of n = 2^a * 3^e * prod P, draw p → q when q divides p+1.
-- Unique supply makes this a forest whose top primes divide 2^a+1 or 3^e+1.
-- Let T be the primes joined to a divisor of 3^e+1. T and P \ T are closed under the
-- edge relation in both directions, so no edge crosses and the rank problem splits.
-- tree_split proves that each part balances on its own up to factors 2 and 3:
--   (3^e+1) * prod_{p in T} (p+1) = 2^x * 3^y * prod_{p in T} p,
--   (2^a+1) * prod_{p in P \ T} (p+1) = 2^x' * 3^y' * prod_{p in P \ T} p,
-- with x, x' ≤ a+1 and y, y' ≤ e. H1 asks for the rank bound on the part under 3^e+1
-- and H2 on the part under 2^a+1; each hypothesis receives its own balance identity.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_three_pow)

def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    ∀ T : Finset ℕ, T ⊆ P →
    (∀ p ∈ T, ∀ q ∈ P, q ∣ p + 1 → q ∈ T) → (∀ q ∈ T, ∀ p ∈ P, q ∣ p + 1 → p ∈ T) →
    (∀ c ∈ P, c ∣ 3 ^ n.factorization 3 + 1 → c ∈ T) →
    (∃ x y : ℕ, x ≤ n.factorization 2 + 1 ∧ y ≤ n.factorization 3 ∧
      (3 ^ n.factorization 3 + 1) * ∏ p ∈ T, (p + 1) = 2 ^ x * 3 ^ y * ∏ p ∈ T, p) →
    ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧ ∀ p ∈ T, ∀ q ∈ T, q ∣ p + 1 → rank q < rank p

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    ∀ T : Finset ℕ, T ⊆ P →
    (∀ p ∈ T, ∀ q ∈ P, q ∣ p + 1 → q ∈ T) → (∀ q ∈ T, ∀ p ∈ P, q ∣ p + 1 → p ∈ T) →
    (∀ c ∈ T, ¬ c ∣ 3 ^ n.factorization 3 + 1) →
    (∃ x y : ℕ, x ≤ n.factorization 2 + 1 ∧ y ≤ n.factorization 3 ∧
      (2 ^ n.factorization 2 + 1) * ∏ p ∈ T, (p + 1) = 2 ^ x * 3 ^ y * ∏ p ∈ T, p) →
    ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧ ∀ p ∈ T, ∀ q ∈ T, q ∣ p + 1 → rank q < rank p

/-- A divisor of `2^a * 3^e` is `2^x * 3^y` with smaller exponents. -/
theorem two_three_of_dvd {Z a e : ℕ} (h : Z ∣ 2 ^ a * 3 ^ e) :
    ∃ x ≤ a, ∃ y ≤ e, Z = 2 ^ x * 3 ^ y := by
  obtain ⟨u, v, hu, hv, rfl⟩ := (Nat.dvd_mul).mp h
  obtain ⟨x, hx, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨y, hy, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  exact ⟨x, hx, y, hy, rfl⟩

/-- The forest of simple primes splits into the part under `3^e+1` and the part under `2^a+1`,
and each part satisfies its own balance identity up to factors 2 and 3. -/
theorem tree_split {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hP3 : ∀ p ∈ P, p ∉ ({3} : Finset ℕ))
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ p ∈ T, ∀ q ∈ P, q ∣ p + 1 → q ∈ T) ∧
      (∀ q ∈ T, ∀ p ∈ P, q ∣ p + 1 → p ∈ T) ∧
      (∀ c ∈ P, c ∣ 3 ^ e + 1 → c ∈ T) ∧
      (∃ x ≤ a + 1, ∃ y ≤ e,
        (3 ^ e + 1) * ∏ p ∈ T, (p + 1) = 2 ^ x * 3 ^ y * ∏ p ∈ T, p) ∧
      (∃ x ≤ a + 1, ∃ y ≤ e,
        (2 ^ a + 1) * ∏ p ∈ P \ T, (p + 1) = 2 ^ x * 3 ^ y * ∏ p ∈ P \ T, p) := by
  classical
  obtain ⟨-, -, S3, -, -, -, -, S8⟩ := facts hP prime_dvd_three_pow E
  let R : ℕ → ℕ → Prop := fun c p => p ∈ P ∧ c ∣ p + 1
  let T : Finset ℕ := P.filter (fun c => ∃ r, r ∣ 1 + 3 ^ e ∧ Relation.ReflTransGen R c r)
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have down : ∀ p ∈ T, ∀ q ∈ P, q ∣ p + 1 → q ∈ T := by
    intro p hp q hq hd
    obtain ⟨hpP, r, hr, ch⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hq, r, hr, Relation.ReflTransGen.head ⟨hpP, hd⟩ ch⟩
  have up : ∀ q ∈ T, ∀ p ∈ P, q ∣ p + 1 → p ∈ T := by
    intro q hq p hp hd
    obtain ⟨hqP, r, hr, ch⟩ := Finset.mem_filter.mp hq
    have q1 := (hP q hqP).1
    have q2 := (hP q hqP).2
    have q3 := hP3 q hqP
    rcases Relation.ReflTransGen.cases_head ch with h | ⟨c, ⟨hc, hdc⟩, ch'⟩
    · rw [← h] at hr
      exact absurd hd (S8 q q1 q2 q3 hr p hp)
    · have hpc : p = c := S3 q q1 q2 q3 p hp c hc hd hdc
      rw [← hpc] at ch'
      exact Finset.mem_filter.mpr ⟨hp, r, hr, ch'⟩
  have root : ∀ c ∈ P, c ∣ 3 ^ e + 1 → c ∈ T := by
    intro c hc hd
    exact Finset.mem_filter.mpr ⟨hc, c, by rwa [add_comm], Relation.ReflTransGen.refl⟩
  have div1 : ∏ c ∈ T, c ∣ (1 + 3 ^ e) * ∏ p ∈ T, (p + 1) := by
    apply Finset.prod_primes_dvd
    · intro c hc
      exact (hP c (hTP hc)).1.prime
    · intro c hc
      obtain ⟨hcP, r, hr, ch⟩ := Finset.mem_filter.mp hc
      rcases Relation.ReflTransGen.cases_head ch with h | ⟨p, ⟨hp, hdp⟩, ch'⟩
      · rw [← h] at hr
        exact Dvd.dvd.mul_right hr _
      · have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hp, r, hr, ch'⟩
        exact Dvd.dvd.mul_left (hdp.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hpT)) _
  have div0 : ∏ c ∈ P \ T, c ∣ (2 ^ a + 1) * ∏ p ∈ P \ T, (p + 1) := by
    apply Finset.prod_primes_dvd
    · intro c hc
      exact (hP c (Finset.mem_sdiff.mp hc).1).1.prime
    · intro c hc
      obtain ⟨hcP, hcT⟩ := Finset.mem_sdiff.mp hc
      have c1 := (hP c hcP).1
      have hd : c ∣ (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
        rw [E]
        exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p => p) hcP) _
      rcases (Nat.Prime.dvd_mul c1).mp hd with h | h
      · rcases (Nat.Prime.dvd_mul c1).mp h with h | h
        · exact Dvd.dvd.mul_right h _
        · exact absurd (root c hcP (by rwa [add_comm])) hcT
      · obtain ⟨p, hp, hdp⟩ := (c1.prime.dvd_finsetProd_iff _).mp h
        have hpT : p ∉ T := fun hpT => hcT (down p hpT c hcP hdp)
        exact Dvd.dvd.mul_left (hdp.trans (Finset.dvd_prod_of_mem (fun p => p + 1)
          (Finset.mem_sdiff.mpr ⟨hp, hpT⟩))) _
  obtain ⟨Z1, hZ1⟩ := div1
  obtain ⟨Z0, hZ0⟩ := div0
  have pos1 : 0 < ∏ c ∈ T, c := Finset.prod_pos (fun c hc => (hP c (hTP hc)).1.pos)
  have pos0 : 0 < ∏ c ∈ P \ T, c :=
    Finset.prod_pos (fun c hc => (hP c (Finset.mem_sdiff.mp hc).1).1.pos)
  have e1 : (∏ p ∈ P \ T, (p + 1)) * ∏ p ∈ T, (p + 1) = ∏ p ∈ P, (p + 1) :=
    Finset.prod_sdiff hTP
  have e2 : (∏ p ∈ P \ T, p) * ∏ p ∈ T, p = ∏ p ∈ P, p := Finset.prod_sdiff hTP
  have key : Z0 * Z1 = 2 ^ (a + 1) * 3 ^ e := by
    have hmul : (Z0 * Z1) * ((∏ c ∈ P \ T, c) * ∏ c ∈ T, c) =
        (2 ^ (a + 1) * 3 ^ e) * ((∏ c ∈ P \ T, c) * ∏ c ∈ T, c) := by
      calc (Z0 * Z1) * ((∏ c ∈ P \ T, c) * ∏ c ∈ T, c)
          = ((∏ c ∈ P \ T, c) * Z0) * ((∏ c ∈ T, c) * Z1) := by ring
        _ = ((2 ^ a + 1) * ∏ p ∈ P \ T, (p + 1)) * ((1 + 3 ^ e) * ∏ p ∈ T, (p + 1)) := by
            rw [hZ0, hZ1]
        _ = (2 ^ a + 1) * (1 + 3 ^ e) * ((∏ p ∈ P \ T, (p + 1)) * ∏ p ∈ T, (p + 1)) := by ring
        _ = (2 ^ (a + 1) * 3 ^ e) * ((∏ c ∈ P \ T, c) * ∏ c ∈ T, c) := by rw [e1, e2, E]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pos0 pos1) hmul
  refine ⟨T, hTP, down, up, root, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, h⟩ := two_three_of_dvd (Dvd.intro_left Z0 key)
    refine ⟨x, hx, y, hy, ?_⟩
    rw [add_comm (3 ^ e) 1, hZ1, h]
    ring
  · obtain ⟨x, hx, y, hy, h⟩ := two_three_of_dvd (Dvd.intro Z1 key)
    refine ⟨x, hx, y, hy, ?_⟩
    rw [hZ0, h]
    ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3.H2 := by
  classical
  intro h1 h2
  obtain ⟨D1, r1⟩ := h1
  obtain ⟨D0, r0⟩ := h2
  refine ⟨max D1 D0, ?_⟩
  intro n h hiff he P
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hi =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hi⟩)
    omega
  have h3pf := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0), hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by decide) hs
  have hP3 : ∀ p ∈ P, p ∉ ({3} : Finset ℕ) := fun p hp => (Finset.mem_filter.mp hp).2
  obtain ⟨T, hTP, down, up, root, ⟨x, hx, y, hy, I1⟩, ⟨x', hx', y', hy', I0⟩⟩ :=
    tree_split (P := P) hP hP3 E
  obtain ⟨f1, b1, m1⟩ := r1 n h hiff he T hTP down up root ⟨x, y, hx, hy, I1⟩
  have down0 : ∀ p ∈ P \ T, ∀ q ∈ P, q ∣ p + 1 → q ∈ P \ T := by
    intro p hp q hq hd
    obtain ⟨hpP, hpT⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hq, fun hqT => hpT (up q hqT p hpP hd)⟩
  have up0 : ∀ q ∈ P \ T, ∀ p ∈ P, q ∣ p + 1 → p ∈ P \ T := by
    intro q hq p hp hd
    obtain ⟨hqP, hqT⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨hp, fun hpT => hqT (down p hpT q hqP hd)⟩
  have noroot : ∀ c ∈ P \ T, ¬ c ∣ 3 ^ n.factorization 3 + 1 := by
    intro c hc hd
    obtain ⟨hcP, hcT⟩ := Finset.mem_sdiff.mp hc
    exact hcT (root c hcP hd)
  obtain ⟨f0, b0, m0⟩ := r0 n h hiff he (P \ T) Finset.sdiff_subset down0 up0 noroot
    ⟨x', y', hx', hy', I0⟩
  refine ⟨fun p => if p ∈ T then f1 p else f0 p, ?_, ?_⟩
  · intro p hp
    by_cases hpT : p ∈ T
    · simp only [hpT, if_true]
      exact (b1 p hpT).trans (le_max_left _ _)
    · simp only [hpT, if_false]
      exact (b0 p (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)).trans (le_max_right _ _)
  · intro p hp q hq hd
    by_cases hpT : p ∈ T
    · have hqT : q ∈ T := down p hpT q hq hd
      simp only [hpT, hqT, if_true]
      exact m1 p hpT q hqT hd
    · have hqT : q ∉ T := fun hqT => hpT (up q hqT p hp hd)
      simp only [hpT, hqT, if_false]
      exact m0 p (Finset.mem_sdiff.mpr ⟨hp, hpT⟩) q (Finset.mem_sdiff.mpr ⟨hq, hqT⟩) hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1

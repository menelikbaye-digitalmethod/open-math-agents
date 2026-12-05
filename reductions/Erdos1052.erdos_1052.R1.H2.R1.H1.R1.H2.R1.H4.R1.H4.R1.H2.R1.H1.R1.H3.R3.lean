import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-! Each simple odd prime divisor of n is reached from a divisor of one of the
 two prime-power-plus-one factors, by repeatedly passing from p to an odd
 prime divisor of p + 1. Bound the number of starting primes and the number
 reachable from each, separately for the two factors. A bound on the total
 number of prime factors then gives a bound on the binary exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R3

private theorem odd_divisor_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hd : q ∣ p + 1) : q < p := by
  have hpodd := (hp.odd_of_ne_two hp2)
  have hqodd := (hq.odd_of_ne_two hq2)
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
  have hne : q ≠ p := by
    intro he
    subst q
    have h := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hd
    exact hp.not_dvd_one h
  obtain ⟨i, hi⟩ := hpodd
  obtain ⟨j, hj⟩ := hqodd
  omega

private theorem reaches_from_seed {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqz : q ≠ z) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧
      (p ∣ 2 ^ padicValNat 2 n + 1 ∨ p ∣ z ^ n.factorization z + 1) ∧
      Relation.ReflTransGen
        (fun u v => u ∈ n.primeFactors ∧ u ≠ 2 ∧ u ≠ z ∧ v ∣ u + 1) p q := by
  classical
  let R : ℕ → ℕ → Prop :=
    fun u v => u ∈ n.primeFactors ∧ u ≠ 2 ∧ u ≠ z ∧ v ∣ u + 1
  have hn0 : n ≠ 0 := hn.2.ne'
  have q_le_n {q : ℕ} (hq : q ∈ n.primeFactors) : q ≤ n :=
    Nat.le_of_dvd hn.2 (Nat.mem_primeFactors.mp hq).2.1
  suffices h : ∀ k, ∀ q, n - q ≤ k → q ∈ n.primeFactors → q ≠ 2 → q ≠ z →
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧
        (p ∣ 2 ^ padicValNat 2 n + 1 ∨ p ∣ z ^ n.factorization z + 1) ∧
        Relation.ReflTransGen R p q from h (n - q) q le_rfl hq hq2 hqz
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q hk hq hq2 hqz
    have hqprime := (Nat.mem_primeFactors.mp hq).1
    have hqd := (Nat.mem_primeFactors.mp hq).2.1
    have hprod : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact dvd_mul_of_dvd_right hqd 2
    obtain ⟨p, hp, hpd⟩ := ((Nat.prime_iff.mp hqprime).dvd_finsetProd_iff _).mp hprod
    by_cases hp2 : p = 2
    · subst p
      rw [Nat.factorization_def _ Nat.prime_two, add_comm] at hpd
      exact ⟨q, hq, hq2, hqz, Or.inl hpd, Relation.ReflTransGen.refl⟩
    by_cases hpz : p = z
    · subst p
      rw [add_comm] at hpd
      exact ⟨q, hq, hq2, hqz, Or.inr hpd, Relation.ReflTransGen.refl⟩
    obtain ⟨hpprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpprime.factorization_pos_of_dvd hn0 hdiv
    have hnot : ¬ 2 ≤ n.factorization p := by
      intro htwo
      exact hpz ((hsingle p).mp ⟨hpprime, hp2, (hpprime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    have hsimple : n.factorization p = 1 := by omega
    rw [hsimple, pow_one, add_comm] at hpd
    have hlt := odd_divisor_lt hpprime hqprime hp2 hq2 hpd
    have hparent : n - p < k := by have := q_le_n hp; omega
    obtain ⟨r, hr, hr2, hrz, hseed, hpath⟩ := ih (n - p) hparent p le_rfl hp hp2 hpz
    exact ⟨r, hr, hr2, hrz, hseed, hpath.tail ⟨hp, hp2, hpz, hpd⟩⟩

private theorem card_bound_of_covers (T U V : Finset ℕ) (R : ℕ → ℕ → Prop)
    (B₁ B₂ D₁ D₂ : ℕ) (hU : U.card ≤ B₁) (hV : V.card ≤ B₂)
    (hcover : ∀ q ∈ T, ∃ p, (p ∈ U ∨ p ∈ V) ∧ R p q)
    (h₁ : ∀ p ∈ U, ∃ S : Finset ℕ, S.card ≤ D₁ ∧ ∀ q ∈ T, R p q → q ∈ S)
    (h₂ : ∀ p ∈ V, ∃ S : Finset ℕ, S.card ≤ D₂ ∧ ∀ q ∈ T, R p q → q ∈ S) :
    T.card ≤ B₁ * D₁ + B₂ * D₂ := by
  classical
  have collect (W : Finset ℕ) (D : ℕ)
      (hW : ∀ p ∈ W, ∃ S : Finset ℕ, S.card ≤ D ∧ ∀ q ∈ T, R p q → q ∈ S) :
      ∃ S : Finset ℕ, S.card ≤ W.card * D ∧
        ∀ p ∈ W, ∀ q ∈ T, R p q → q ∈ S := by
    have h (p : W) := hW p.val p.property
    choose F hF using h
    refine ⟨W.attach.biUnion F, ?_, ?_⟩
    · calc
        (W.attach.biUnion F).card ≤ ∑ p ∈ W.attach, (F p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ W.attach, D := Finset.sum_le_sum fun p _ => (hF p).1
        _ = W.card * D := by simp [Nat.mul_comm]
    · intro p hp q hq hr
      exact Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, (hF ⟨p, hp⟩).2 q hq hr⟩
  obtain ⟨S₁, hS₁, cover₁⟩ := collect U D₁ h₁
  obtain ⟨S₂, hS₂, cover₂⟩ := collect V D₂ h₂
  have hsub : T ⊆ S₁ ∪ S₂ := by
    intro q hq
    obtain ⟨p, hp | hp, hr⟩ := hcover q hq
    · exact Finset.mem_union_left _ (cover₁ p hp q hq hr)
    · exact Finset.mem_union_right _ (cover₂ p hp q hq hr)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hS₁.trans (Nat.mul_le_mul_right _ hU)) (hS₂.trans (Nat.mul_le_mul_right _ hV))))

-- Number of prime divisors of the binary prime power plus one.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime →
    z ∈ ({11, 17, 19} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ B

-- Number of prime divisors of the repeated odd prime power plus one.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime →
    z ∈ ({11, 17, 19} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (z ^ n.factorization z + 1).primeFactors.card ≤ B

-- Number of simple odd prime divisors reached from one binary starting prime.
def H3 : Prop :=
  ∃ D : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime →
    z ∈ ({11, 17, 19} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → p ∣ 2 ^ padicValNat 2 n + 1 →
    ∃ S : Finset ℕ, S.card ≤ D ∧ ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ z →
      Relation.ReflTransGen
        (fun u v => u ∈ n.primeFactors ∧ u ≠ 2 ∧ u ≠ z ∧ v ∣ u + 1) p q →
      q ∈ S

-- Number of simple odd prime divisors reached from one odd-power starting prime.
def H4 : Prop :=
  ∃ D : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime →
    z ∈ ({11, 17, 19} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → p ∣ z ^ n.factorization z + 1 →
    ∃ S : Finset ℕ, S.card ≤ D ∧ ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ z →
      Relation.ReflTransGen
        (fun u v => u ∈ n.primeFactors ∧ u ≠ 2 ∧ u ≠ z ∧ v ∣ u + 1) p q →
      q ∈ S

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  classical
  intro h₁ h₂ h₃ h₄
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  obtain ⟨D₁, h₃⟩ := h₃
  obtain ⟨D₂, h₄⟩ := h₄
  let K := B₁ * D₁ + B₂ * D₂ + 2
  have hf := (Set.finite_Iic K).biUnion (fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn z hz hsmall hsingle he _ _ _ h20 h28 _ _ _ _ _ ha
  have hz29 : z ≠ 29 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
    omega
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ z)
  let U := (2 ^ padicValNat 2 n + 1).primeFactors.filter (fun p => p ∈ T)
  let V := (z ^ n.factorization z + 1).primeFactors.filter (fun p => p ∈ T)
  let R := Relation.ReflTransGen
    (fun u v => u ∈ n.primeFactors ∧ u ≠ 2 ∧ u ≠ z ∧ v ∣ u + 1)
  have hU : U.card ≤ B₁ := (Finset.card_filter_le _ _).trans
    (h₁ n z hn hz hsmall hsingle he ha h20 (h28 hz29))
  have hV : V.card ≤ B₂ := (Finset.card_filter_le _ _).trans
    (h₂ n z hn hz hsmall hsingle he ha h20 (h28 hz29))
  have hT := card_bound_of_covers T U V R B₁ B₂ D₁ D₂ hU hV
    (by
      intro q hq
      obtain ⟨hq, hq2, hqz⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hp, hp2, hpz, hseed, hpath⟩ := reaches_from_seed hn hsingle hq hq2 hqz
      have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hp, hp2, hpz⟩
      have hpprime := (Nat.mem_primeFactors.mp hp).1
      refine ⟨p, ?_, hpath⟩
      rcases hseed with hb | ho
      · exact Or.inl (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpprime, hb, by positivity⟩, hpT⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpprime, ho, by positivity⟩, hpT⟩))
    (by
      intro p hp
      obtain ⟨hpb, hpT⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hp2, hpz⟩ := Finset.mem_filter.mp hpT
      obtain ⟨S, hS, hmem⟩ := h₃ n z hn hz hsmall hsingle he ha h20 (h28 hz29)
        p hpn hp2 hpz (Nat.mem_primeFactors.mp hpb).2.1
      refine ⟨S, hS, fun q hq hpath => ?_⟩
      obtain ⟨hqn, hq2, hqz⟩ := Finset.mem_filter.mp hq
      exact hmem q hqn hq2 hqz hpath)
    (by
      intro p hp
      obtain ⟨hpo, hpT⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hp2, hpz⟩ := Finset.mem_filter.mp hpT
      obtain ⟨S, hS, hmem⟩ := h₄ n z hn hz hsmall hsingle he ha h20 (h28 hz29)
        p hpn hp2 hpz (Nat.mem_primeFactors.mp hpo).2.1
      refine ⟨S, hS, fun q hq hpath => ?_⟩
      obtain ⟨hqn, hq2, hqz⟩ := Finset.mem_filter.mp hq
      exact hmem q hqn hq2 hqz hpath)
  have hsub : n.primeFactors ⊆ insert 2 (insert z T) := by
    intro p hp
    by_cases hp2 : p = 2
    · simp [hp2]
    by_cases hpz : p = z
    · simp [hpz]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hp2, hpz⟩))
  have hcard : n.primeFactors.card ≤ K := by
    have hle := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le 2 (insert z T)
    have hz' := Finset.card_insert_le z T
    dsimp only [K]
    omega
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hcard) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R3

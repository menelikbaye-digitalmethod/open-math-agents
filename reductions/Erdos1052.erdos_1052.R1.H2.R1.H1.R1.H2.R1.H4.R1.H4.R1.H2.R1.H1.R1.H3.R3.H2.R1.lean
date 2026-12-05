import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R3

/-! Extract the prime-divisor closure and its product balance, then split
the odd-power starting primes using the dyadic part of the exponent. -/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R3_H2_R1

private theorem odd_divisor_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hd : q ∣ p + 1) : q < p := by
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
  have hne : q ≠ p := by
    intro he
    subst q
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd)
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two hp2
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two hq2
  omega

private theorem closure_balance {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) :
    let a := padicValNat 2 n
    let b := n.factorization z
    let M := (2 ^ a + 1) * (z ^ b + 1)
    ∃ C : Finset ℕ,
      (∀ q, q ∈ C ↔ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ M ∧
        Relation.ReflTransGen
          (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) p q) ∧
      M * (∏ q ∈ C, (q + 1)) = 2 ^ (a + 1) * z ^ b * (∏ q ∈ C, q) := by
  classical
  dsimp only
  let a := padicValNat 2 n
  let b := n.factorization z
  let M := (2 ^ a + 1) * (z ^ b + 1)
  let R : ℕ → ℕ → Prop := fun x y => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1
  let C := (n.primeFactors.erase 2).erase z
  have hn0 : n ≠ 0 := hn.2.ne'
  have hCmem {p : ℕ} : p ∈ C ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ z := by
    simp only [C, Finset.mem_erase]
    tauto
  obtain ⟨hz, hz2, hzd⟩ := (hsingle z).mpr rfl
  have hzmem : z ∈ n.primeFactors := by
    have hd : z ∣ z ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_right (dvd_refl z) z
    exact Nat.mem_primeFactors.mpr ⟨hz, hd.trans hzd, hn0⟩
  have hfa : n.factorization 2 = a := Nat.factorization_def _ Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    have hpos : 1 ≤ n.factorization 2 := by
      rw [hfa]
      change a % 4 = 2 at ha
      omega
    have hd : 2 ^ 1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr hpos
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by simpa only [pow_one] using hd, hn0⟩
  have hsimple {p : ℕ} (hp : p ∈ C) : n.factorization p = 1 := by
    obtain ⟨hpn, hp2, hpz⟩ := hCmem.mp hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hpn
    have hpos := hpp.factorization_pos_of_dvd hn0 hpd
    by_contra h
    have hle : 2 ≤ n.factorization p := by omega
    exact hpz ((hsingle p).mp
      ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
  have hz_erase : z ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hz2, hzmem⟩
  have hsplit (f : ℕ → ℕ) :
      (∏ p ∈ n.primeFactors, f p) = f 2 * f z * (∏ p ∈ C, f p) := by
    calc
      _ = (∏ p ∈ n.primeFactors.erase 2, f p) * f 2 :=
        (Finset.prod_erase_mul _ _ h2mem).symm
      _ = ((∏ p ∈ C, f p) * f z) * f 2 := by
        exact congrArg (fun x : ℕ => x * f 2)
          (Finset.prod_erase_mul _ _ hz_erase).symm
      _ = _ := by ac_rfl
  have hadd : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
      M * (∏ p ∈ C, (p + 1)) := by
    have hs : (∏ p ∈ C, (1 + p ^ n.factorization p)) = ∏ p ∈ C, (p + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hsimple hp, pow_one, add_comm]
    calc
      _ = (1 + 2 ^ n.factorization 2) * (1 + z ^ b) *
          (∏ p ∈ C, (1 + p ^ n.factorization p)) :=
        hsplit (fun p => 1 + p ^ n.factorization p)
      _ = _ := by
        rw [hfa, hs]
        simp only [M, Nat.add_comm 1]
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hbalanced : M * (∏ p ∈ C, (p + 1)) = 2 * n := hadd.symm.trans hprod
  have hread {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z)
      (hd : p ∣ M * (∏ q ∈ C, (q + 1))) : p ∈ C := by
    rw [hbalanced] at hd
    have hpn : p ∣ n := by
      rcases hp.dvd_mul.mp hd with h | h
      · have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
        have hge := hp.two_le
        omega
      · exact h
    exact hCmem.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hp2, hpz⟩
  have hnext {p q : ℕ} (hp : p ∈ C) (hr : R p q) : q ∈ C := by
    obtain ⟨hq, hq2, hqz, hqd⟩ := hr
    have hd : q ∣ ∏ r ∈ C, (r + 1) := by
      calc
        q ∣ (∏ r ∈ C.erase p, (r + 1)) * (p + 1) := dvd_mul_of_dvd_right hqd _
        _ = ∏ r ∈ C, (r + 1) := Finset.prod_erase_mul _ _ hp
    exact hread hq hq2 hqz (dvd_mul_of_dvd_right hd M)
  have hback : ∀ k q : ℕ, n - q ≤ k → q ∈ C →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ M ∧ Relation.ReflTransGen R p q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hk hq
      obtain ⟨hqn, hq2, hqz⟩ := hCmem.mp hq
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqn
      by_cases hseed : q ∣ M
      · exact ⟨q, hqp, hq2, hqz, hseed, Relation.ReflTransGen.refl⟩
      have hd : q ∣ M * (∏ p ∈ C, (p + 1)) := by
        rw [hbalanced]
        exact dvd_mul_of_dvd_right hqd 2
      have hqprod := (hqp.dvd_mul.mp hd).resolve_left hseed
      obtain ⟨p, hp, hpd⟩ := ((Nat.prime_iff.mp hqp).dvd_finsetProd_iff _).mp hqprod
      obtain ⟨hpn, hp2, _⟩ := hCmem.mp hp
      obtain ⟨hpp, hdiv, _⟩ := Nat.mem_primeFactors.mp hpn
      have hlt := odd_divisor_lt hpp hqp hp2 hq2 hpd
      have hle := Nat.le_of_dvd hn.2 hdiv
      have hdec : n - p < k := by omega
      obtain ⟨r, hr, hr2, hrz, hrd, hpath⟩ := ih (n - p) hdec p le_rfl hp
      exact ⟨r, hr, hr2, hrz, hrd, hpath.tail ⟨hqp, hq2, hqz, hpd⟩⟩
  refine ⟨C, ?_, ?_⟩
  · change ∀ q, q ∈ C ↔ ∃ p : ℕ,
      p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ M ∧ Relation.ReflTransGen R p q
    intro q
    constructor
    · exact hback (n - q) q le_rfl
    · rintro ⟨p, hp, hp2, hpz, hpd, hpath⟩
      have hpC := hread hp hp2 hpz (dvd_mul_of_dvd_left hpd _)
      induction hpath with
      | refl => exact hpC
      | tail _ hr ih => exact hnext ih hr
  · have hmul : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
      Nat.prod_factorization_pow_eq_self hn0
    have hs : (∏ p ∈ C, p ^ n.factorization p) = ∏ p ∈ C, p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hsimple hp, pow_one]
    have hnparts : n = 2 ^ a * z ^ b * (∏ p ∈ C, p) := by
      calc
        n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hmul.symm
        _ = _ := by rw [hsplit (fun p => p ^ n.factorization p), hfa, hs]
    change M * (∏ p ∈ C, (p + 1)) = 2 ^ (a + 1) * z ^ b * (∏ p ∈ C, p)
    calc
      _ = 2 * n := hbalanced
      _ = _ := by rw [hnparts, pow_succ]; ring

private theorem dyadic_part (m : ℕ) :
    0 < m → ∃ t u : ℕ, m = 2 ^ t * (2 * u + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hr : m % 2 = 0
    · have hpos : 0 < m / 2 := by omega
      have hlt : m / 2 < m := by omega
      obtain ⟨t, u, h⟩ := ih (m / 2) hlt hpos
      refine ⟨t + 1, u, ?_⟩
      calc
        m = 2 * (m / 2) := by omega
        _ = _ := by rw [h, pow_succ]; ring
    · refine ⟨0, m / 2, ?_⟩
      simp only [pow_zero, one_mul]
      omega

private theorem add_one_dvd_odd_pow_add_one (x u : ℕ) :
    x + 1 ∣ x ^ (2 * u + 1) + 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    have he : 2 * u.succ + 1 = (2 * u + 1) + 2 := by omega
    rw [he]
    have hx : x + 1 ∣ x * (x + 1) := dvd_mul_of_dvd_right (dvd_refl _) _
    apply (Nat.dvd_add_iff_right hx).mpr
    calc
      x + 1 ∣ x ^ 2 * (x ^ (2 * u + 1) + 1) + (x + 1) :=
        dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)
      _ = x * (x + 1) + (x ^ ((2 * u + 1) + 2) + 1) := by
        rw [pow_add x (2 * u + 1) 2]
        ring

def H1 : Prop :=
  ∃ B : ℕ, ∀ z a t u : ℕ, z ∈ ({11, 17, 19} : Finset ℕ) →
    a % 4 = 2 → a % 20 ≠ 10 → a % 28 ≠ 14 →
    ∀ C : Finset ℕ,
      (let b := 32 * 2 ^ t * (2 * u + 1)
       let M := (2 ^ a + 1) * (z ^ b + 1)
       (∀ q, q ∈ C ↔ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ M ∧
         Relation.ReflTransGen
           (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) p q) ∧
       M * (∏ q ∈ C, (q + 1)) = 2 ^ (a + 1) * z ^ b * (∏ q ∈ C, q)) →
      (z ^ (32 * 2 ^ t) + 1).primeFactors.card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ z a t u : ℕ, z ∈ ({11, 17, 19} : Finset ℕ) →
    a % 4 = 2 → a % 20 ≠ 10 → a % 28 ≠ 14 → 0 < u →
    ∀ C : Finset ℕ,
      (let b := 32 * 2 ^ t * (2 * u + 1)
       let M := (2 ^ a + 1) * (z ^ b + 1)
       (∀ q, q ∈ C ↔ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ M ∧
         Relation.ReflTransGen
           (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) p q) ∧
       M * (∏ q ∈ C, (q + 1)) = 2 ^ (a + 1) * z ^ b * (∏ q ∈ C, q)) →
      ((z ^ (32 * 2 ^ t * (2 * u + 1)) + 1).primeFactors \
        (z ^ (32 * 2 ^ t) + 1).primeFactors).card ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R3.H2 := by
  classical
  intro h₁ h₂
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  refine ⟨B₁ + B₂, ?_⟩
  intro n z hn hz hzset hsingle hb32 ha h20 h28
  have hzd := ((hsingle z).mpr rfl).2.2
  have hbpos := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hzd
  have hdivpos : 0 < n.factorization z / 32 := by omega
  obtain ⟨t, u, htu⟩ := dyadic_part _ hdivpos
  have hb : n.factorization z = 32 * 2 ^ t * (2 * u + 1) := by
    calc
      n.factorization z = 32 * (n.factorization z / 32) := by omega
      _ = _ := by rw [htu, Nat.mul_assoc]
  obtain ⟨C, hC, hbal⟩ := closure_balance hn hsingle ha
  rw [hb] at hC hbal ⊢
  let D := (z ^ (32 * 2 ^ t) + 1).primeFactors
  let F := (z ^ (32 * 2 ^ t * (2 * u + 1)) + 1).primeFactors
  have hD : D.card ≤ B₁ := h₁ z (padicValNat 2 n) t u hzset ha h20 h28 C ⟨hC, hbal⟩
  have hF : (F \ D).card ≤ B₂ := by
    by_cases hu : u = 0
    · simp [F, D, hu]
    · exact h₂ z (padicValNat 2 n) t u hzset ha h20 h28 (Nat.pos_of_ne_zero hu) C ⟨hC, hbal⟩
  have hdiv : z ^ (32 * 2 ^ t) + 1 ∣ z ^ (32 * 2 ^ t * (2 * u + 1)) + 1 := by
    rw [pow_mul z (32 * 2 ^ t) (2 * u + 1)]
    exact add_one_dvd_odd_pow_add_one _ _
  have hsub : D ⊆ F := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdiv, by positivity⟩
  have hpartition : D ∪ (F \ D) = F := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hsub hp
      · exact (Finset.mem_sdiff.mp hp).1
    · intro hp
      by_cases hpD : p ∈ D
      · exact Finset.mem_union_left _ hpD
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hpD⟩)
  change F.card ≤ B₁ + B₂
  calc
    F.card = (D ∪ (F \ D)).card := congrArg Finset.card hpartition.symm
    _ ≤ D.card + (F \ D).card := Finset.card_union_le _ _
    _ ≤ B₁ + B₂ := Nat.add_le_add hD hF

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R3_H2_R1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1_H2_R1

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1_H2_R1_H2_R1

private theorem prime_dvd_product {p : ℕ} (hp : p.Prime)
    (T : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ (∏ q ∈ T, f q) ↔ ∃ q ∈ T, p ∣ f q := by
  induction T using Finset.induction_on with
  | empty =>
      have hn : ¬ p ∣ 1 := by
        intro hd
        have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
        have htwo := hp.two_le
        omega
      constructor
      · intro hd
        exact (hn (by simpa only [Finset.prod_empty] using hd)).elim
      · rintro ⟨q, hq, _⟩
        have hf : False := by simpa using hq
        exact hf.elim
  | @insert q T hq ih =>
      rw [Finset.prod_insert hq, hp.dvd_mul, ih]
      simp only [Finset.mem_insert]
      constructor
      · rintro (hd | ⟨r, hr, hd⟩)
        · exact ⟨q, Or.inl rfl, hd⟩
        · exact ⟨r, Or.inr hr, hd⟩
      · rintro ⟨r, (rfl | hr), hd⟩
        · exact Or.inl hd
        · exact Or.inr ⟨r, hr, hd⟩

private theorem supplier_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : p ∣ 1 + q) : p < q := by
  have odd_mod {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) : r % 2 = 1 := by
    have hne : r % 2 ≠ 0 := by
      intro hz
      have hd' : 2 ∣ r := Nat.dvd_iff_mod_eq_zero.mpr hz
      rcases (Nat.dvd_prime hr).mp hd' with h | h <;> omega
    omega
  have hpm := odd_mod hp hp3
  have hqm := odd_mod hq hq3
  by_contra! hn
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hk
    omega
  have hk1 : k ≤ 1 := by
    by_contra! hlarge
    have hmul : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
    omega
  have hone : k = 1 := by omega
  have heq : 1 + q = p := by simpa only [hone, Nat.mul_one] using hk
  omega

private theorem factorization_two_pow (n : ℕ) :
    (2 ^ n : ℕ).factorization = Finsupp.single 2 n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have htwo : (2 : ℕ) ≠ 0 := by decide
      have hn : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero _ htwo
      rw [pow_succ, Nat.factorization_mul hn htwo, ih,
        Nat.prime_two.factorization, ← Finsupp.single_add]

private theorem factorization_prime_product (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p) ≠ 0 ∧
      (∏ p ∈ T, p).factorization = ∑ p ∈ T, Finsupp.single p 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
      have hpp := hT p (Finset.mem_insert_self p T)
      obtain ⟨hn, hf⟩ := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
      rw [Finset.prod_insert hp, Finset.sum_insert hp]
      refine ⟨mul_ne_zero hpp.ne_zero hn, ?_⟩
      rw [Nat.factorization_mul hpp.ne_zero hn, hpp.factorization, hf]

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let step := fun (i : ℕ) (T : Finset ℕ) =>
        let p := u - i
        if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
            (p ∣ u ∨ (T.filter (fun q => p ∣ 1 + q)).card ≠ 0)
        then insert p T else T
      let Q := Nat.rec (motive := fun _ => Finset ℕ) ∅ step (u + 1)
      5 ≤ a → a % 2 = 0 → 4 ≤ Q.card →
      (u * (∏ p ∈ Q, (1 + p))).factorization =
        Finsupp.single 2 (a + 1) + c.factorization +
          (∑ p ∈ Q, Finsupp.single p 1) →
      a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let step := fun (i : ℕ) (T : Finset ℕ) =>
        let p := u - i
        if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
            (p ∣ u ∨ (T.filter (fun q => p ∣ 1 + q)).card ≠ 0)
        then insert p T else T
      let Q := Nat.rec (motive := fun _ => Finset ℕ) ∅ step (u + 1)
      5 ≤ a → a % 2 = 1 → 4 ≤ Q.card →
      (u * (∏ p ∈ Q, (1 + p))).factorization =
        Finsupp.single 2 (a + 1) + c.factorization +
          (∑ p ∈ Q, Finsupp.single p 1) →
      a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1_H2_R1.H2 := by
  intro hEven hOdd
  unfold H1 at hEven
  unfold H2 at hOdd
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1_H2_R1.H2
  intro c hc hcf
  obtain ⟨Ae, hAe⟩ := hEven c hc hcf
  obtain ⟨Ao, hAo⟩ := hOdd c hc hcf
  refine ⟨max Ae Ao, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hsub hpr hprod
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  change S ⊆ Finset.Icc 3 u at hsub
  change (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) at hpr
  change u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) at hprod
  let step := fun (i : ℕ) (T : Finset ℕ) =>
    let p := u - i
    if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
        (p ∣ u ∨ (T.filter (fun q => p ∣ 1 + q)).card ≠ 0)
    then insert p T else T
  let run := fun k : ℕ => Nat.rec (motive := fun _ => Finset ℕ) ∅ step k
  let Q := run (u + 1)

  have hsupply {p : ℕ} (hp3 : 3 ≤ p) (hp : p.Prime) (hpb : ¬ p ∣ b) :
      p ∈ S ↔ p ∣ u ∨ ∃ q ∈ S, p ∣ 1 + q := by
    have hmem : p ∣ (∏ q ∈ S, q) ↔ p ∈ S := by
      rw [prime_dvd_product hp S (fun q => q)]
      constructor
      · rintro ⟨q, hq, hd⟩
        rcases (Nat.dvd_prime (hpr q hq).1).mp hd with hp1 | hpq
        · omega
        · simpa only [hpq] using hq
      · intro h
        exact ⟨p, h, dvd_rfl⟩
    have hn2 : ¬ p ∣ 2 := by
      intro hd
      have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
      omega
    calc
      p ∈ S ↔ p ∣ (∏ q ∈ S, q) := hmem.symm
      _ ↔ p ∣ (2 * b) * (∏ q ∈ S, q) := by
        simp only [hp.dvd_mul, hn2, hpb, false_or]
      _ ↔ p ∣ u * (∏ q ∈ S, (1 + q)) := by rw [hprod]
      _ ↔ p ∣ u ∨ ∃ q ∈ S, p ∣ 1 + q := by
        rw [hp.dvd_mul, prime_dvd_product hp S (fun q => 1 + q)]

  have hscan : ∀ k ≤ u + 1, ∀ r : ℕ,
      r ∈ run k ↔ r ∈ S ∧ u < r + k := by
    intro k
    induction k with
    | zero =>
        intro hk r
        change r ∈ (∅ : Finset ℕ) ↔ r ∈ S ∧ u < r + 0
        constructor
        · simp
        · rintro ⟨hr, hlt⟩
          have hle := (Finset.mem_Icc.mp (hsub hr)).2
          omega
    | succ k ih =>
        intro hk r
        have hku : k ≤ u := by omega
        have hk' : k ≤ u + 1 := by omega
        let p := u - k
        have hpk : p + k = u := Nat.sub_add_cancel hku
        have htest :
            (3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
              (p ∣ u ∨ ((run k).filter (fun q => p ∣ 1 + q)).card ≠ 0)) ↔
            p ∈ S := by
          constructor
          · rintro ⟨hp3, hpp, hpb, hd⟩
            apply (hsupply hp3 hpp hpb).mpr
            rcases hd with hd | hd
            · exact Or.inl hd
            · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hd)
              obtain ⟨hqrun, hqdiv⟩ := Finset.mem_filter.mp hq
              exact Or.inr ⟨q, ((ih hk' q).mp hqrun).1, hqdiv⟩
          · intro hpS
            have hp3 := (Finset.mem_Icc.mp (hsub hpS)).1
            obtain ⟨hpp, hpb⟩ := hpr p hpS
            refine ⟨hp3, hpp, hpb, ?_⟩
            rcases (hsupply hp3 hpp hpb).mp hpS with hd | ⟨q, hq, hd⟩
            · exact Or.inl hd
            · have hpq := supplier_lt hpp (hpr q hq).1 hp3
                (Finset.mem_Icc.mp (hsub hq)).1 hd
              have hqrun : q ∈ run k := (ih hk' q).mpr ⟨hq, by omega⟩
              exact Or.inr (ne_of_gt
                (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqrun, hd⟩⟩))
        change r ∈ (if 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b ∧
            (p ∣ u ∨ ((run k).filter (fun q => p ∣ 1 + q)).card ≠ 0)
          then insert p (run k) else run k) ↔ r ∈ S ∧ u < r + (k + 1)
        by_cases hpS : p ∈ S
        · rw [if_pos (htest.mpr hpS), Finset.mem_insert, ih hk' r]
          constructor
          · rintro (he | ⟨hrS, hlt⟩)
            · exact ⟨by simpa only [he] using hpS, by omega⟩
            · exact ⟨hrS, by omega⟩
          · rintro ⟨hrS, hlt⟩
            by_cases he : r = p
            · exact Or.inl he
            · exact Or.inr ⟨hrS, by omega⟩
        · rw [if_neg (fun h => hpS (htest.mp h)), ih hk' r]
          constructor
          · rintro ⟨hrS, hlt⟩
            exact ⟨hrS, by omega⟩
          · rintro ⟨hrS, hlt⟩
            have he : r ≠ p := fun h => hpS (by simpa only [h] using hrS)
            exact ⟨hrS, by omega⟩

  have hQS : Q = S := by
    apply Finset.ext
    intro r
    change r ∈ run (u + 1) ↔ r ∈ S
    rw [hscan (u + 1) le_rfl r]
    exact ⟨And.left, fun hr => ⟨hr, by omega⟩⟩
  have hcardQ : 4 ≤ Q.card := by simpa only [hQS] using hcard
  have hprimeQ : ∀ p ∈ Q, p.Prime := by
    rw [hQS]
    exact fun p hp => (hpr p hp).1
  have hb : 2 * b = 2 ^ (a + 1) * c := by
    dsimp only [b]
    rw [pow_succ]
    ac_rfl
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := hc
    omega
  have hval : (u * (∏ p ∈ Q, (1 + p))).factorization =
      Finsupp.single 2 (a + 1) + c.factorization +
        (∑ p ∈ Q, Finsupp.single p 1) := by
    have heq : u * (∏ p ∈ Q, (1 + p)) =
        (2 ^ (a + 1) * c) * (∏ p ∈ Q, p) := by
      rw [hQS, ← hb]
      exact hprod
    have hn : (2 ^ (a + 1) : ℕ) ≠ 0 :=
      pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
    obtain ⟨hprod0, hf⟩ := factorization_prime_product Q hprimeQ
    rw [heq, Nat.factorization_mul (mul_ne_zero hn hc0) hprod0,
      Nat.factorization_mul hn hc0, factorization_two_pow, hf]
  by_cases hpar : a % 2 = 0
  · exact le_trans (hAe a ha hpar hcardQ hval) (le_max_left Ae Ao)
  · have hpar' : a % 2 = 1 := by omega
    exact le_trans (hAo a ha hpar' hcardQ hval) (le_max_right Ae Ao)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1_H2_R1_H2_R1

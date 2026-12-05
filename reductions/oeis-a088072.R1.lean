import OMAStatements.S_oeis_a088072

namespace OMA.R_oeis_a088072_R1

open OMA.S_oeis_a088072

/-- Infinitely many sandwiches with one prime neighbor. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | InSeq n ∧ ((n - 1).Prime ∨ (n + 1).Prime)}

/-- The lower square case of the equation x² + 2 = yᵉ. -/
def H2 : Prop :=
  Set.Finite {n : ℕ | ∃ a b e : ℕ, 1 < a ∧ 1 < b ∧
    IsPrimePow a ∧ IsPrimePow b ∧ e.Prime ∧ 2 < e ∧
    n - 1 = a ^ 2 ∧ n + 1 = b ^ e}

/-- The upper square case of the equation y² - 2 = xᵉ. -/
def H3 : Prop :=
  Set.Finite {n : ℕ | ∃ a b e : ℕ, 1 < a ∧ 1 < b ∧
    IsPrimePow a ∧ IsPrimePow b ∧ e.Prime ∧ 2 < e ∧
    n - 1 = a ^ e ∧ n + 1 = b ^ 2}

/-- Both neighbors have distinct odd prime exponents. -/
def H4 : Prop :=
  Set.Finite {n : ℕ | ∃ a b e f : ℕ, 1 < a ∧ 1 < b ∧
    IsPrimePow a ∧ IsPrimePow b ∧ e.Prime ∧ f.Prime ∧
    2 < e ∧ 2 < f ∧ e ≠ f ∧ n - 1 = a ^ e ∧ n + 1 = b ^ f}

theorem exists_prime_exponent {t : ℕ} (ht : t.primeFactors.card = 1)
    (hn : ¬t.Prime) : ∃ a e : ℕ, 1 < a ∧ IsPrimePow a ∧ e.Prime ∧ t = a ^ e := by
  obtain ⟨p, k, hp, hk, hpow⟩ :=
    (isPrimePow_nat_iff t).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr ht)
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hn (by simpa [← hpow] using hp)
  obtain ⟨e, he, m, hm⟩ := Nat.exists_prime_and_dvd hk1
  have hmpos : 0 < m := by
    by_contra! hm0
    have : m = 0 := by omega
    simp [this] at hm
    omega
  refine ⟨p ^ m, e, Nat.one_lt_pow hmpos.ne' hp.one_lt,
    (isPrimePow_nat_iff (p ^ m)).mpr ⟨p, m, hp, hmpos, rfl⟩, he, ?_⟩
  rw [← pow_mul, mul_comm m e, ← hm, hpow]

theorem pow_gap {a b e : ℕ} (ha : 1 < a) (he : 2 ≤ e) :
    a ^ e + 2 ≠ b ^ e := by
  intro h
  have hab : a < b := by
    by_contra! hle
    have hpow := Nat.pow_le_pow_left hle e
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  have hsq : a ^ 2 + 3 ≤ b ^ 2 := by
    have hstep : a + 1 ≤ b := by omega
    have hstep2 := Nat.pow_le_pow_left hstep 2
    nlinarith
  have hk : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
  have hpow := Nat.pow_le_pow_left hab.le k
  have hgap : a ^ (2 + k) + 3 ≤ b ^ (2 + k) := calc
    a ^ (2 + k) + 3 ≤ (a ^ 2 + 3) * a ^ k := by
      rw [pow_add, add_mul]
      omega
    _ ≤ b ^ 2 * b ^ k := Nat.mul_le_mul hsq hpow
    _ = b ^ (2 + k) := (pow_add _ _ _).symm
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a088072.main := by
  intro hinf hlower hupper hodd
  refine ⟨hinf.mono (fun _ hn => hn.1), ?_⟩
  apply (hlower.union (hupper.union hodd)).subset
  rintro n ⟨⟨hn, hleft, hright, _⟩, hnl, hnr⟩
  obtain ⟨a, e, ha, hpa, he, hna⟩ := exists_prime_exponent hleft hnl
  obtain ⟨b, f, hb, hpb, hf, hnb⟩ := exists_prime_exponent hright hnr
  have hdiff : e ≠ f := by
    rintro rfl
    exact pow_gap (b := b) ha he.two_le (by omega)
  have helo := he.two_le
  have hflo := hf.two_le
  by_cases he2 : e = 2
  · subst e
    exact Or.inl ⟨a, b, f, ha, hb, hpa, hpb, hf, by omega, hna, hnb⟩
  · by_cases hf2 : f = 2
    · subst f
      exact Or.inr (Or.inl ⟨a, b, e, ha, hb, hpa, hpb, he, by omega, hna, hnb⟩)
    · exact Or.inr (Or.inr
        ⟨a, b, e, f, ha, hb, hpa, hpb, he, hf, by omega, by omega, hdiff, hna, hnb⟩)

end OMA.R_oeis_a088072_R1

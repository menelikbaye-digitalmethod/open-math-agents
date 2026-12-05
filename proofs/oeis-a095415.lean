import OMAStatements.S_oeis_a095415

open OMA.S_oeis_a095415


theorem existsLt {b : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, k < b ∧ p k) ↔ ∃ k : Fin b, p k := by
  constructor
  · rintro ⟨k, hk, hp⟩
    exact ⟨⟨k, hk⟩, hp⟩
  · rintro ⟨k, hp⟩
    exact ⟨k, k.isLt, hp⟩

theorem existsLe {b : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, k ≤ b ∧ p k) ↔ ∃ k : Fin (b + 1), p k := by
  simpa only [Nat.lt_succ_iff] using (existsLt (b := b + 1) (p := p))

theorem forallLt {b : ℕ} {p : ℕ → Prop} :
    (∀ k : ℕ, k < b → p k) ↔ ∀ k : Fin b, p k := by
  constructor
  · intro h k
    exact h k k.isLt
  · intro h k hk
    exact h ⟨k, hk⟩

theorem forallLe {b : ℕ} {p : ℕ → Prop} :
    (∀ k : ℕ, k ≤ b → p k) ↔ ∀ k : Fin (b + 1), p k := by
  simpa only [Nat.lt_succ_iff] using (forallLt (b := b + 1) (p := p))

theorem existsLtRight {b : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, p k ∧ k < b) ↔ ∃ k : Fin b, p k := by
  simpa only [and_comm] using (existsLt (b := b) (p := p))

theorem existsLeRight {b : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, p k ∧ k ≤ b) ↔ ∃ k : Fin (b + 1), p k := by
  simpa only [and_comm] using (existsLe (b := b) (p := p))

theorem existsInterval {lo hi : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, p k ∧ lo < k ∧ k < hi) ↔ ∃ i : Fin (hi - lo - 1), p (lo + 1 + i) := by
  constructor
  · rintro ⟨k, hp, hlo, hhi⟩
    let i := k - lo - 1
    have bound : i < hi - lo - 1 := by
      dsimp [i]
      omega
    refine ⟨⟨i, bound⟩, ?_⟩
    change p (lo + 1 + i)
    have eq : lo + 1 + i = k := by
      dsimp [i]
      omega
    rwa [eq]
  · rintro ⟨i, hp⟩
    have bound := i.isLt
    exact ⟨lo + 1 + i, hp, by omega, by omega⟩

theorem existsIntervalLeft {lo hi : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, lo < k ∧ k < hi ∧ p k) ↔ ∃ i : Fin (hi - lo - 1), p (lo + 1 + i) := by
  refine Iff.trans ?_ existsInterval
  constructor
  · rintro ⟨k, hlo, hhi, hp⟩
    exact ⟨k, hp, hlo, hhi⟩
  · rintro ⟨k, hp, hlo, hhi⟩
    exact ⟨k, hlo, hhi, hp⟩

theorem existsIntervalLeLtLeft {lo hi : ℕ} {p : ℕ → Prop} :
    (∃ k : ℕ, lo ≤ k ∧ k < hi ∧ p k) ↔ ∃ i : Fin (hi - lo), p (lo + i) := by
  constructor
  · rintro ⟨k, hlo, hhi, hp⟩
    let i := k - lo
    have bound : i < hi - lo := by
      dsimp [i]
      omega
    refine ⟨⟨i, bound⟩, ?_⟩
    change p (lo + i)
    have eq : lo + i = k := by
      dsimp [i]
      omega
    rwa [eq]
  · rintro ⟨i, hp⟩
    have bound := i.isLt
    exact ⟨lo + i, by omega, by omega, hp⟩

theorem existsChainPair {lo hi : ℕ} {p : ℕ → ℕ → Prop} :
    (∃ a b : ℕ, lo < a ∧ a < b ∧ b < hi ∧ p a b) ↔
      ∃ a b : Fin hi, lo < (a : ℕ) ∧ (a : ℕ) < (b : ℕ) ∧ p a b := by
  constructor
  · rintro ⟨a, b, h0, h1, hb, hp⟩
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, h0, h1, hp⟩
  · rintro ⟨a, b, h0, h1, hp⟩
    exact ⟨a, b, h0, h1, b.isLt, hp⟩

theorem existsChainTriple {lo hi : ℕ} {p : ℕ → ℕ → ℕ → Prop} :
    (∃ a b c : ℕ, lo < a ∧ a < b ∧ b < c ∧ c < hi ∧ p a b c) ↔
      ∃ a b c : Fin hi, lo < (a : ℕ) ∧ (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < (c : ℕ) ∧ p a b c := by
  constructor
  · rintro ⟨a, b, c, h0, h1, h2, hb, hp⟩
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, h0, h1, h2, hp⟩
  · rintro ⟨a, b, c, h0, h1, h2, hp⟩
    exact ⟨a, b, c, h0, h1, h2, c.isLt, hp⟩

theorem existsChainQuadruple {lo hi : ℕ} {p : ℕ → ℕ → ℕ → ℕ → Prop} :
    (∃ a b c d : ℕ, lo < a ∧ a < b ∧ b < c ∧ c < d ∧ d < hi ∧ p a b c d) ↔
      ∃ a b c d : Fin hi, lo < (a : ℕ) ∧ (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < (c : ℕ) ∧ (c : ℕ) < (d : ℕ) ∧ p a b c d := by
  constructor
  · rintro ⟨a, b, c, d, h0, h1, h2, h3, hb, hp⟩
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩, h0, h1, h2, h3, hp⟩
  · rintro ⟨a, b, c, d, h0, h1, h2, h3, hp⟩
    exact ⟨a, b, c, d, h0, h1, h2, h3, d.isLt, hp⟩



theorem ncardBelow {hi : ℕ} {p : ℕ → Prop} [DecidablePred p] :
    ({k : ℕ | k < hi ∧ p k} : Set ℕ).ncard = ((Finset.range hi).filter p).card := by
  have eq : {k : ℕ | k < hi ∧ p k} = ↑((Finset.range hi).filter p) := by
    ext k
    simp
  rw [eq, Set.ncard_coe_finset]

theorem ncardInterval {lo hi : ℕ} {p : ℕ → Prop} [DecidablePred p] :
    ({k : ℕ | lo ≤ k ∧ k < hi ∧ p k} : Set ℕ).ncard = ((Finset.Ico lo hi).filter p).card := by
  have eq : {k : ℕ | lo ≤ k ∧ k < hi ∧ p k} = ↑((Finset.Ico lo hi).filter p) := by
    ext k
    simp [and_assoc]
  rw [eq, Set.ncard_coe_finset]


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a095415.main) := by
  intro h
  have hw := h (0)
  try simp only [OMA.S_oeis_a095415.IsTerm, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at hw
  revert hw
  first | decide +kernel |
    (simp only [existsLt, existsLe,
      existsLtRight, existsLeRight,
      existsInterval, existsIntervalLeft,
      existsIntervalLeLtLeft, existsChainPair,
      existsChainTriple, existsChainQuadruple,
      ncardBelow, ncardInterval,
      Set.ncard_Icc_nat, Set.ncard_Ico_nat, Set.ncard_Iio_nat]; decide +kernel)
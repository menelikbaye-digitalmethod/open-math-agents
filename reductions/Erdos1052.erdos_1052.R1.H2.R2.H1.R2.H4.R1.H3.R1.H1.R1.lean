import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R1.H3.R1.H1
-- Credit: @Wrosoly

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1_H3_R1_H1_R1

/-- Uniformly bound the exponent of `3` when `3` is a repeated prime of `n`. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ,
    (Erdos1052.IsUnitaryPerfect n ∧
      ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
      Odd (padicValNat 2 n) ∧
      5 ≤ padicValNat 2 n ∧
      3 ∣ 2 ^ padicValNat 2 n + 1 ∧
      3 ∣ n ∧
      Odd (n.factorization 3) ∧
      2 ≤ (1 + 3 ^ n.factorization 3).factorization 2 ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) ∧
      (let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
       let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
       (padicValNat 2 n + 1 =
         ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) ∧
       ((S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1) ∧
       (1 ≤ R.card) ∧
       (2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n) ∧
       ((2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2))) →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ E

/-- For each fixed repeated odd exponent of `3`, uniformly bound the number of distinct prime
factors.  This is the fixed-seed closure problem: `1 + 3 ^ e` is a fixed integer. -/
def H2 : Prop :=
  ∀ e : ℕ, Odd e → 3 ≤ e → ∃ K : ℕ, ∀ n : ℕ,
    (Erdos1052.IsUnitaryPerfect n ∧
      ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
      Odd (padicValNat 2 n) ∧
      5 ≤ padicValNat 2 n ∧
      3 ∣ 2 ^ padicValNat 2 n + 1 ∧
      3 ∣ n ∧
      Odd (n.factorization 3) ∧
      2 ≤ (1 + 3 ^ n.factorization 3).factorization 2 ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) ∧
      (let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
       let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
       (padicValNat 2 n + 1 =
         ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) ∧
       ((S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1) ∧
       (1 ≤ R.card) ∧
       (2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n) ∧
       ((2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2))) →
    n.factorization 3 = e → n.primeFactors.card ≤ K

/-- Uniformly bound the number of distinct prime factors when `3` is simple. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    (Erdos1052.IsUnitaryPerfect n ∧
      ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
      Odd (padicValNat 2 n) ∧
      5 ≤ padicValNat 2 n ∧
      3 ∣ 2 ^ padicValNat 2 n + 1 ∧
      3 ∣ n ∧
      Odd (n.factorization 3) ∧
      2 ≤ (1 + 3 ^ n.factorization 3).factorization 2 ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) ∧
      (let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
       let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
       (padicValNat 2 n + 1 =
         ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) ∧
       ((S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1) ∧
       (1 ≤ R.card) ∧
       (2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n) ∧
       ((2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2))) →
    n.factorization 3 = 1 → n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨E, hE⟩ := h1
  obtain ⟨K3, hK3⟩ := h3
  classical
  let K : ℕ → ℕ := fun e =>
    if he : Odd e ∧ 3 ≤ e then Classical.choose (h2 e he.1 he.2) else 0
  let KE : ℕ := (Finset.range (E + 1)).sup K
  let Kmax : ℕ := max KE K3
  let U : Set ℕ := ⋃ k ∈ Set.Iic Kmax,
    {m : ℕ | Erdos1052.IsUnitaryPerfect m ∧ m.primeFactors.card = k}
  have hUfin : U.Finite := (Set.finite_Iic Kmax).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A0, hA0⟩ := (hUfin.image (padicValNat 2)).bddAbove
  refine ⟨A0, ?_⟩
  intro n hUP hnsq hodd ha5 h3pow h3n hodd3 hv3 hq8
  dsimp only
  intro hsum hcard hR1 hdvd hsub
  have hfinal :=
    And.intro hsum <| And.intro hcard <| And.intro hR1 <| And.intro hdvd hsub
  have hfm :=
    And.intro hUP <| And.intro hnsq <| And.intro hodd <| And.intro ha5 <|
      And.intro h3pow <| And.intro h3n <| And.intro hodd3 <| And.intro hv3 <|
        And.intro hq8 hfinal
  have hn0 : n ≠ 0 := hUP.2.ne'
  have hepos : 1 ≤ n.factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3n
  have hcardbound : n.primeFactors.card ≤ Kmax := by
    by_cases he1 : n.factorization 3 = 1
    · exact (hK3 n hfm he1).trans (le_max_right KE K3)
    · obtain ⟨t, ht⟩ := hodd3
      have hge3 : 3 ≤ n.factorization 3 := by omega
      have hele : n.factorization 3 ≤ E := hE n hfm hge3
      have hec : Odd (n.factorization 3) ∧ 3 ≤ n.factorization 3 := ⟨⟨t, ht⟩, hge3⟩
      have hle : n.primeFactors.card ≤
          Classical.choose (h2 (n.factorization 3) hec.1 hec.2) :=
        Classical.choose_spec (h2 (n.factorization 3) hec.1 hec.2) n hfm rfl
      have hleKe : n.primeFactors.card ≤ K (n.factorization 3) := by
        change n.primeFactors.card ≤
          (if he : Odd (n.factorization 3) ∧ 3 ≤ n.factorization 3 then
            Classical.choose (h2 (n.factorization 3) he.1 he.2) else 0)
        rw [dif_pos hec]
        exact hle
      have hKle : K (n.factorization 3) ≤ KE := by
        apply Finset.le_sup
        exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hele)
      exact (le_trans hleKe hKle).trans (le_max_left KE K3)
  apply hA0
  refine ⟨n, ?_, rfl⟩
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hcardbound) ⟨hUP, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R1_H3_R1_H1_R1

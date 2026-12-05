import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1

/-! Bound the number of rough shifts by combining dyadic interval concentration
with a packing bound for multiplicatively separated primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R1

/-- Uniform packing bound for primes spaced by factors of at least two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ T ⊆ S, (∀ p ∈ T, B < (ordCompl[2] (1+p)).minFac) →
      (∀ p ∈ T, ∀ q ∈ T, p < q → 2*p ≤ q) → T.card ≤ B

/-- Uniform concentration bound within a single multiplicative interval. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ m : ℕ, (S.filter (fun p => m ≤ p ∧ p < 2*m ∧
        B < (ordCompl[2] (1+p)).minFac)).card ≤ B

/-- Greedily taking the least remaining prime covers the set by intervals
whose left endpoints form a multiplicatively separated subset. -/
lemma packing (X : Finset ℕ) (D : ℕ) (pos : ∀ p ∈ X, 0 < p)
    (density : ∀ m, (X.filter (fun p => m ≤ p ∧ p < 2*m)).card ≤ D) :
    ∃ T ⊆ X, (∀ p ∈ T, ∀ q ∈ T, p < q → 2*p ≤ q) ∧ X.card ≤ T.card * D := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hx : X.Nonempty
    · let m := X.min' hx
      have hm : m ∈ X := X.min'_mem hx
      have hpos := pos m hm
      let Y := X.filter (fun p => ¬ p < 2*m)
      have sub : Y ⊆ X := Finset.filter_subset _ _
      have miss : m ∉ Y := by simp [Y, show m < 2*m by omega]
      have strict : Y ⊂ X := Finset.ssubset_iff_subset_ne.mpr
        ⟨sub, fun eq => miss (eq ▸ hm)⟩
      obtain ⟨T, hT, sep, count⟩ := ih Y strict (fun p hp => pos p (sub hp))
        (fun k => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (density k))
      have hi (p) (hp : p ∈ T) : 2*m ≤ p := by
        exact Nat.le_of_not_gt (Finset.mem_filter.mp (hT hp)).2
      have localBound : (X.filter (fun p => p < 2*m)).card ≤ D := by
        apply le_trans (Finset.card_le_card _) (density m)
        intro p hp
        obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨mem, X.min'_le p mem, lt⟩
      refine ⟨insert m T, Finset.insert_subset hm (hT.trans sub), ?_, ?_⟩
      · intro p hp q hq lt
        rcases Finset.mem_insert.mp hp with rfl | hp
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · omega
          · exact hi _ hq
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · have := hi _ hp
            omega
          · exact sep _ hp _ hq lt
      · have total := Finset.card_filter_add_card_filter_not (s := X) (fun p => p < 2*m)
        change _ + Y.card = X.card at total
        rw [Finset.card_insert_of_notMem (fun h => miss (hT h)), Nat.succ_mul]
        omega
    · simp_all [Finset.not_nonempty_iff_eq_empty]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1.H2 := by
  intro pack localDensity c hc powerful
  obtain ⟨A, hA⟩ := pack c hc powerful
  obtain ⟨D, hD⟩ := localDensity c hc powerful
  let B := A + D + A*D
  refine ⟨B, ?_⟩
  intro a odd restr ha S _ _ card sub primes balance
  let X := S.filter (fun p => B < (ordCompl[2] (1+p)).minFac)
  have leA : A ≤ B := by dsimp [B]; omega
  have leD : D ≤ B := by dsimp [B]; omega
  obtain ⟨T, hT, sep, count⟩ := packing X D
    (fun p hp => (primes p (Finset.mem_filter.mp hp).1).1.pos) (by
      intro m
      apply le_trans (Finset.card_le_card _) (hD a odd restr ha S card sub primes balance m)
      intro p hp
      obtain ⟨hx, lo, hi⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs, rough⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs, lo, hi, leD.trans_lt rough⟩)
  have bound := hA a odd restr ha S card sub primes balance T
    (hT.trans (Finset.filter_subset _ _))
    (fun p hp => leA.trans_lt (Finset.mem_filter.mp (hT hp)).2) sep
  exact count.trans ((Nat.mul_le_mul_right D bound).trans (Nat.le_add_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R1

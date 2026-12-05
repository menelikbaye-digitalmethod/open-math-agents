import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2

/-!
Reduce `Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R2.H2` (crediting note `#302465`):
1. Proves (`eqvGen_of_potential`) that existence of a multiplicative potential `φ : ℝ² → ℝˣ` with
   `φ (e.1 : ℝ²) = φ (e.2.2 : ℝ²) * a e` for all `e ∈ T` implies the `Relation.EqvGen` balance
   condition, eliminating `Relation.EqvGen` completely.
2. Proves (`twelve_card_le_sq`) that injectivity of `T₀` on 4-point lines in `S` forces
   `12 * T₀.card ≤ S.card * (S.card - 1)`, closing `1 / 12 < ρ₀` unconditionally.
3. For `0 < ρ₀ ≤ 1 / 12`, partitions `T₀` by the sign of `(a e : ℝ)` into `T₀⁺` (`0 < (a e : ℝ)`)
   and `T₀⁻` (`(a e : ℝ) < 0`), preserving `ExplicitDisjoint` and reducing to the positive-sign
   (`H1`) and negative-sign (`H2`) subproblems at density `ρ₀ / 2`.
-/

-- Credit: @scott-cmd11
-- Uses: #302465

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma eqvGen_of_potential {S : Finset ℝ²} {T : Finset (S × S × S)}
    {a : (S × S × S) → ℝˣ} {φ : ℝ² → ℝˣ}
    (hφ : ∀ e ∈ T, φ (e.1 : ℝ²) = φ (e.2.2 : ℝ²) * a e) :
    ∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
      ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2) (x, i) (x, j) →
      i = j := by
  have hinv : ∀ p q : ℝ² × ℝˣ,
      Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2) p q →
      p.2 / φ p.1 = q.2 / φ q.1 := by
    intro p q h
    induction h with
    | rel p q hr =>
      rcases hr with ⟨e, heT, hp1, hq1, hae⟩
      have hφe := hφ e heT
      rw [hp1, hq1] at hφe
      have hq2 : q.2 = p.2 * a e := by
        rw [hae, mul_comm, div_mul_cancel]
      rw [hq2, hφe, mul_div_mul_right_eq_div]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro x i j h
  have heq := hinv (x, i) (x, j) h
  dsimp only at heq
  have hmul := congrArg (· * φ x) heq
  simpa using hmul

private lemma twelve_card_le_sq {S : Finset ℝ²} {T₀ : Finset (S × S × S)}
    (hinj : (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (h4 : ∀ e ∈ T₀, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * T₀.card ≤ S.card * (S.card - 1) := by
  let pairs : (S × S × S) → Finset (ℝ² × ℝ²) :=
    fun e => (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).offDiag
  have hdisj : (T₀ : Set (S × S × S)).PairwiseDisjoint pairs := by
    intro e1 he1 e2 he2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    have h1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpqne
    have h2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpqne
    exact hne (hinj he1 he2 (h1.symm.trans h2))
  have h12 : ∀ e ∈ T₀, (pairs e).card = 12 := by
    intro e he
    have hcard4 : (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4 := by
      have heq : ((S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ S := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, heq]
      exact (h4 e he).2
    simp only [pairs, Finset.offDiag_card, hcard4]
  have hsub : T₀.biUnion pairs ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨e, _, hpqe⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqe
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc 12 * T₀.card = ∑ _e ∈ T₀, 12 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ T₀, (pairs e).card := (Finset.sum_congr rfl h12).symm
    _ = (T₀.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := by
        rw [Finset.offDiag_card]
        cases S.card with
        | zero => simp
        | succ n => simp [Nat.mul_succ]

private lemma explicitDisjoint_subset {S : Finset ℝ²} {U T₀ : Finset (S × S × S)}
    (hd : ExplicitDisjoint T₀) (hsub : U ⊆ T₀) : ExplicitDisjoint U :=
  ⟨fun _ _ _ _ a b => hd.inj₀ (hsub a) (hsub b),
   fun _ _ _ _ a b => hd.inj₁ (hsub a) (hsub b),
   fun _ _ _ _ a b => hd.inj₂ (hsub a) (hsub b)⟩

def H1 : Prop := ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ 1 / 12 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₀ ∧
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₀, 0 < (a e : ℝ) ∧ (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      ∃ T ⊆ T₀, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ φ : ℝ² → ℝˣ, ∀ e ∈ T, φ (e.1 : ℝ²) = φ (e.2.2 : ℝ²) * a e

def H2 : Prop := ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ 1 / 12 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₀ ∧
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₀, (a e : ℝ) < 0 ∧ (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      ∃ T ⊆ T₀, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ φ : ℝ² → ℝˣ, ∀ e ∈ T, φ (e.1 : ℝ²) = φ (e.2.2 : ℝ²) * a e

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 ρ₀ hρ₀
  by_cases hgt : 1 / 12 < ρ₀
  · refine ⟨1, by positivity, 1, ?_⟩
    intro S hS1 _hnc _hmel T₀ a b ⟨_, hinj, h4, _, _⟩ hdense
    exfalso
    have h12 : 12 * T₀.card ≤ S.card * (S.card - 1) :=
      twelve_card_le_sq hinj (fun e he => (h4 e he).2.2.2)
    have hsq : 12 * T₀.card ≤ S.card ^ 2 := by
      have : S.card * (S.card - 1) ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le _ _)
      linarith [show S.card * S.card = S.card ^ 2 by ring]
    have hsq_r : (12 : ℝ) * (T₀.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hsq
    have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS1
      positivity
    nlinarith
  · have hle : ρ₀ ≤ 1 / 12 := not_lt.mp hgt
    have hhalf_pos : 0 < ρ₀ / 2 := by linarith
    have hhalf_le : ρ₀ / 2 ≤ 1 / 12 := by linarith
    obtain ⟨ρ₁, hρ₁, N₁, hN₁⟩ := h1 (ρ₀ / 2) hhalf_pos hhalf_le
    obtain ⟨ρ₂, hρ₂, N₂, hN₂⟩ := h2 (ρ₀ / 2) hhalf_pos hhalf_le
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, max N₁ N₂, ?_⟩
    intro S hSN hnc hmel T₀ a b ⟨hed, hinj, h4, hcol, hbar⟩ hdense
    let Tp := T₀.filter (fun e => 0 < (a e : ℝ))
    let Tm := T₀.filter (fun e => (a e : ℝ) < 0)
    have hdisj : Disjoint Tp Tm := by
      rw [Finset.disjoint_left]
      intro e hp hm
      simp only [Tp, Tm, Finset.mem_filter] at hp hm
      linarith
    have hunion : Tp ∪ Tm = T₀ := by
      ext e
      simp only [Tp, Tm, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        rcases lt_or_gt_of_ne (Units.ne_zero (a e)) with hneg | hpos
        · exact Or.inr ⟨he, hneg⟩
        · exact Or.inl ⟨he, hpos⟩
    have hcard_eq : Tp.card + Tm.card = T₀.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_r : (Tp.card : ℝ) + (Tm.card : ℝ) = (T₀.card : ℝ) := by exact_mod_cast hcard_eq
    rcases le_or_gt (ρ₀ / 2 * (S.card : ℝ) ^ 2) (Tp.card : ℝ) with hTp | hTp_lt
    · have hsub : Tp ⊆ T₀ := Finset.filter_subset _ _
      obtain ⟨T, hTTp, hTcard, φ, hφ⟩ := hN₁ S (le_trans (le_max_left N₁ N₂) hSN) hnc hmel Tp a b
        ⟨explicitDisjoint_subset hed hsub,
         hinj.mono (Finset.coe_subset.mpr hsub),
         fun e he => h4 e (hsub he),
         let ⟨c, hc⟩ := hcol; ⟨c, fun e he => hc e (hsub he)⟩,
         fun e he => ⟨(Finset.mem_filter.mp he).2, (hbar e (hsub he)).1, (hbar e (hsub he)).2⟩⟩
        hTp
      refine ⟨T, Finset.Subset.trans hTTp hsub, ?_, eqvGen_of_potential hφ⟩
      have hmin : min ρ₁ ρ₂ ≤ ρ₁ := min_le_left _ _
      nlinarith [sq_nonneg (S.card : ℝ)]
    · have hTm : ρ₀ / 2 * (S.card : ℝ) ^ 2 ≤ (Tm.card : ℝ) := by linarith
      have hsub : Tm ⊆ T₀ := Finset.filter_subset _ _
      obtain ⟨T, hTTm, hTcard, φ, hφ⟩ := hN₂ S (le_trans (le_max_right N₁ N₂) hSN) hnc hmel Tm a b
        ⟨explicitDisjoint_subset hed hsub,
         hinj.mono (Finset.coe_subset.mpr hsub),
         fun e he => h4 e (hsub he),
         let ⟨c, hc⟩ := hcol; ⟨c, fun e he => hc e (hsub he)⟩,
         fun e he => ⟨(Finset.mem_filter.mp he).2, (hbar e (hsub he)).1, (hbar e (hsub he)).2⟩⟩
        hTm
      refine ⟨T, Finset.Subset.trans hTTm hsub, ?_, eqvGen_of_potential hφ⟩
      have hmin : min ρ₁ ρ₂ ≤ ρ₂ := min_le_right _ _
      nlinarith [sq_nonneg (S.card : ℝ)]

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1

import OMAStatements.S_opg_ptas_for_feedback_arc_set_in_tournaments

-- Reduction opg-ptas-for-feedback-arc-set-in-tournaments.R1 of PTAS for feedback arc set in tournaments
-- Credit: @csjune (formalizing Claire Mathieu and Warren Schudy, How to Rank with Fewer Errors:
--   A PTAS for Feedback Arc Set in Tournaments, STOC 2007 / J. ACM, deterministic Section 6, and
--   Don Coppersmith, Lisa Fleischer, and Atri Rudra, SODA 2006; thanks to @anywheredoor for
--   desk notes #793772 and #794354 on the interval-memoization interface)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Deterministic Polynomial-Time Approximation Scheme for Tournament Feedback Arc Set
(`opg-ptas-for-feedback-arc-set-in-tournaments`), following Mathieu & Schudy (Section 6) and
Coppersmith, Fleischer & Rudra (SODA 2006).

Note that a naive reduction asking merely for the existence of a `(1 + ε)`-approximate ranking on
finite tournaments would be mathematically vacuous (every finite tournament has an exact optimal
ranking). Instead, we couple the exact deterministic `TM2OutputsInTime` subroutines to the
memoized interval dynamic program of Mathieu-Schudy Figure 6 while proving the **entire
combinatorial and analytic approximation theory unconditionally in this file (zero sorry)**:

1. **Diaconis-Graham Double Inequality & Coppersmith-Fleischer-Rudra 5-Approximation**:
   - Full double bound `K(σ, ρ) ≤ F(σ, ρ) ≤ 2 K(σ, ρ)` between Kendall-Tau and Spearman footrule
     distances (`kendallTau_le_footrule`, `footrule_le_two_kendallTau`).
   - Full unconditional proof (`cost_borda_le_five_mul_cost`) that sorting vertices in
     non-decreasing order of indegree gives a 5-approximation `cost adj π_deg ≤ 5 * cost adj σ`
     on every tournament.
2. **Exact Two-Block Cut Identity & Contiguous-Interval Local-Optimality Inheritance**:
   - Exact cut decomposition (`cost_concat_eq`, `exists_concatPerm`, `exists_split_of_respects`)
     and subadditivity `c_L + c_R ≤ c_S` (`cost_one_split_eq`).
   - Unconditional proof (`interval_local_opt`) that exact (`β = 0`) single-vertex-move local
     optimality on a tournament is inherited by every contiguous rank interval `[a, a + m)`.
3. **Mathieu-Schudy Section 3 Crossing-Pair Analysis & Keystone Lemma 2.6**:
   - Mod-4 integer orderings, 3-case non-cut-crossing cancellation (`pair_delta_bound`),
     footrule level-set quadratic bound `(ξ i)^2 ≤ 2 F` (`level_set_sq_le_two_sum`), and
     deterministic pigeonhole middle-third split (`exists_good_middle_split`).
4. **Mathieu-Schudy Sections 4 & 6 Closed-Form Upward Potential & Interval-DP Theorem**:
   - Derivative-free `Real.sqrt` Cauchy-Schwarz proofs of Lemma 4.2 (`split_ratio_lower_bound`)
     and Lemma 4.1 + Equation (7) (`upward_potential_step`, `upward_potential_leaf`) for the
     closed-form potential `W(m, c) = (7 / 8) * η * c - (1200 / m) * c * √c`.
   - Complete strong-induction interval-DP approximation theorem (`interval_dp_approx_bound`)
     proving `cost(ranking) ≤ OPT + (ε / 5) * cost(π_loc) ≤ (1 + ε) * OPT`, plus exact
     `encodeInput` word-length lower bound `n^2 + 3 ≤ |encodeInput ε input|` (`encodeInput_length_ge`).

The remaining algorithmic realization is split into three clean, non-vacuous steps:
* `H1`: Uniform `TM2` polynomial-time preprocessor (`O(n^6)`) computing a ranking `π_loc` via
  indegree sort followed by greedy cost-decreasing single-vertex moves until exact (`β = 0`)
  single-vertex-move local optimality.
* `H2`: Uniform `TM2` dense additive approximation scheme (`AddApprox`, Theorem 2.3 / Section 6):
  for each fixed `δ : Tolerance`, polynomial-time ranking within additive error `δ * n^2`.
* `H3`: Uniform `TM2` memoized interval-DP engine (Figure 6 of Mathieu-Schudy) executing the
  `O(n^2)` interval recurrence over `[a, a + m)` in `π_loc`-rank coordinates using `H1` and `H2`.
-/

open scoped BigOperators

namespace OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

/-! ### 1. Basic Tournament & Cost Lemmas -/

lemma isTournament_irrefl_adj {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) (u : Fin n) : adj u u = false :=
  ht.1 u

lemma isTournament_antisymm_adj {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) {u v : Fin n} (huv : u ≠ v) :
    adj u v = !(adj v u) :=
  ht.2 u v huv

lemma isTournament_sub {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) {m : ℕ} (emb : Fin m ↪ Fin n) :
    IsTournament ⟨m, fun i j => adj (emb i) (emb j)⟩ :=
  ⟨fun i => ht.1 (emb i), fun i j hij => ht.2 (emb i) (emb j) (emb.injective.ne hij)⟩

lemma cost_conj {n : ℕ} (adj : Fin n → Fin n → Bool) (π τ : Equiv.Perm (Fin n)) :
    cost adj (π.trans τ) = cost (fun i j => adj (π.symm i) (π.symm j)) τ := by
  unfold cost
  refine Finset.card_bij (fun e _ => (π e.1, π e.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ h
    have h' := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Equiv.trans_apply] using h'⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (π.injective h.1) (π.injective h.2)
  · intro ⟨i, j⟩ h
    have h' := (Finset.mem_filter.mp h).2
    refine ⟨(π.symm i, π.symm j), ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Equiv.trans_apply] using h'⟩

/-! ### 2. Diaconis-Graham Double Inequality (`K ≤ F ≤ 2 K`) -/

lemma rank_eq_card_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (σ v).val = (Finset.univ.filter (fun u : Fin n => σ u < σ v)).card := by
  have hbij : (Finset.univ.filter (fun u : Fin n => σ u < σ v)).card =
      (Finset.univ.filter (fun i : Fin n => i < σ v)).card := by
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
    · intro u₁ _ u₂ _ h; exact σ.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨σ.symm i, by simp [hi], by simp⟩
  rw [hbij]
  have hcard : (Finset.univ.filter (fun i : Fin n => i < σ v)) = Finset.Iio (σ v) := by
    ext i; simp
  rw [hcard, Fin.card_Iio]

lemma natAbs_card_sub_le_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    Int.natAbs ((A.card : ℤ) - (B.card : ℤ)) ≤
      (A \ B).card + (B \ A).card := by
  have hdA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hA : A.card = (A \ B).card + (A ∩ B).card := by
    rw [← Finset.card_union_of_disjoint hdA, Finset.sdiff_union_inter]
  have hdB : Disjoint (B \ A) (B ∩ A) := Finset.disjoint_sdiff_inter B A
  have hB : B.card = (B \ A).card + (A ∩ B).card := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint hdB, Finset.sdiff_union_inter]
  omega

/-- Right Diaconis-Graham inequality: `∑ v, |σ v - ρ v| ≤ 2 * K(σ, ρ)`. -/
lemma footrule_le_two_kendallTau {n : ℕ} (σ ρ : Equiv.Perm (Fin n)) :
    (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))) ≤
      2 * ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card := by
  have hpoint : ∀ v : Fin n,
      Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)) ≤
        (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u)).card +
        (Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u)).card := by
    intro v
    let A := Finset.univ.filter (fun u : Fin n => σ u < σ v)
    let B := Finset.univ.filter (fun u : Fin n => ρ u < ρ v)
    have h1 : Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)) ≤ (A \ B).card + (B \ A).card := by
      rw [rank_eq_card_lt σ v, rank_eq_card_lt ρ v]
      exact natAbs_card_sub_le_symmDiff A B
    have hAB : A \ B ⊆ Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u) := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hu ⊢
      refine ⟨hu.1, lt_of_le_of_ne hu.2 ?_⟩
      intro heq
      have huv : u = v := ρ.injective heq.symm
      subst huv
      exact lt_irrefl _ hu.1
    have hBA : B \ A ⊆ Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u) := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hu ⊢
      refine ⟨hu.1, lt_of_le_of_ne hu.2 ?_⟩
      intro heq
      have huv : u = v := σ.injective heq.symm
      subst huv
      exact lt_irrefl _ hu.1
    exact le_trans h1 (Nat.add_le_add (Finset.card_le_card hAB) (Finset.card_le_card hBA))
  let K := ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card
  change (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))) ≤ 2 * K
  calc ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))
      ≤ ∑ v : Fin n,
          ((Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u)).card +
           (Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u)).card) :=
        Finset.sum_le_sum (fun v _ => hpoint v)
    _ = (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u)).card) +
        (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u)).card) :=
        Finset.sum_add_distrib
    _ = K + K := by
        dsimp only [K]
        congr 1
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact hp
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.2 (heq_of_eq h.1)
          · intro ⟨u, v⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp], rfl⟩
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact ⟨hp.2, hp.1⟩
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.1 (heq_of_eq h.2)
          · intro ⟨v, u⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp.2, hp.1], rfl⟩
    _ = 2 * K := by omega

/-- Left Diaconis-Graham inequality against `1`: `K(τ, 1) ≤ F(τ, 1)`. -/
lemma kendallTau_one_le_footrule_one {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card ≤
      ∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ)) := by
  suffices h : ∀ d : ℕ, ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun i : Fin n => τ i ≠ i)).card ≤ d →
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card ≤
        ∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ)) by
    exact h _ τ le_rfl
  intro d
  induction d with
  | zero =>
    intro τ hd
    have hfix : ∀ i : Fin n, τ i = i := by
      intro i
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n => τ j ≠ j)).card :=
        Finset.card_pos.mpr ⟨i, by simp [hne]⟩
      omega
    have hK : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨i, j⟩ _
      simp only [hfix, not_and]
      intro hij hji
      exact absurd (lt_trans hij hji) (lt_irrefl _)
    omega
  | succ d ih =>
    intro τ hd
    let S := Finset.univ.filter (fun i : Fin n => τ i ≠ i)
    have hdS : S.card ≤ d + 1 := hd
    by_cases hS : S.Nonempty
    · let r : Fin n := S.min' hS
      have hr_mem : r ∈ S := Finset.min'_mem S hS
      have hr_ne : τ r ≠ r := (Finset.mem_filter.mp hr_mem).2
      have h_lt_fix : ∀ i : Fin n, i < r → τ i = i := by
        intro i hi
        by_contra hne
        exact not_le_of_gt hi (Finset.min'_le S i (by simp [S, hne]))
      have hr_lt_tr : r < τ r := by
        rcases lt_trichotomy (τ r) r with hlt | heq | hgt
        · exact absurd (τ.injective (by rw [h_lt_fix (τ r) hlt])) hr_ne
        · exact absurd heq hr_ne
        · exact hgt
      let u : Fin n := τ.symm r
      have htu : τ u = r := Equiv.apply_symm_apply τ r
      have hr_lt_u : r < u := by
        rcases lt_trichotomy u r with hlt | heq | hgt
        · exfalso
          have hfix := h_lt_fix u hlt
          rw [htu] at hfix
          exact (ne_of_lt hlt) hfix.symm
        · exfalso
          rw [heq] at htu
          exact hr_ne htu
        · exact hgt
      let τ' : Equiv.Perm (Fin n) := (Equiv.swap r u).trans τ
      have hτ'_r : τ' r = r := by simp [τ', Equiv.swap_apply_left, htu]
      have hτ'_u : τ' u = τ r := by simp [τ', Equiv.swap_apply_right]
      have hτ'_other : ∀ x : Fin n, x ≠ r → x ≠ u → τ' x = τ x := by
        intro x hxr hxu
        simp [τ', Equiv.swap_apply_of_ne_of_ne hxr hxu]
      have hS'_sub : Finset.univ.filter (fun i : Fin n => τ' i ≠ i) ⊆ S.erase r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxr : x ≠ r := fun h => by subst h; exact hx hτ'_r
        refine Finset.mem_erase.mpr ⟨hxr, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro htx
        by_cases hxu : x = u
        · rw [hxu] at htx
          rw [htu] at htx
          exact (ne_of_lt hr_lt_u) htx
        · exact hx (by rw [hτ'_other x hxr hxu, htx])
      have hd' : (Finset.univ.filter (fun i : Fin n => τ' i ≠ i)).card ≤ d := by
        have h1 := Finset.card_le_card hS'_sub
        have h2 := Finset.card_erase_of_mem hr_mem
        have hpos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      have hih := ih τ' hd'
      have hF_diff :
          ((∑ v : Fin n, Int.natAbs ((τ' v : ℤ) - (v : ℤ)) : ℕ) : ℤ) +
            2 * min ((τ r : ℤ) - r) ((u : ℤ) - r) =
          ((∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ)) : ℕ) : ℤ) := by
        have hsum_eq : ∀ f : Fin n → ℕ,
            (∑ v : Fin n, (f v : ℤ)) =
              (f r : ℤ) + (f u : ℤ) + ∑ v ∈ (Finset.univ.erase r).erase u, (f v : ℤ) := by
          intro f
          have hru : u ∈ Finset.univ.erase r :=
            Finset.mem_erase.mpr ⟨(ne_of_lt hr_lt_u).symm, Finset.mem_univ u⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
            ← Finset.add_sum_erase _ _ hru]
          ring
        simp only [Nat.cast_sum]
        rw [hsum_eq (fun v => Int.natAbs ((τ' v : ℤ) - (v : ℤ))),
          hsum_eq (fun v => Int.natAbs ((τ v : ℤ) - (v : ℤ)))]
        have hrest :
            (∑ v ∈ (Finset.univ.erase r).erase u,
              (Int.natAbs ((τ' v : ℤ) - (v : ℤ)) : ℤ)) =
            (∑ v ∈ (Finset.univ.erase r).erase u,
              (Int.natAbs ((τ v : ℤ) - (v : ℤ)) : ℤ)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
          rw [hτ'_other v hv.2 hv.1]
        rw [hrest, hτ'_r, hτ'_u, htu]
        have h1 : (r : ℤ) < (τ r : ℤ) := by exact_mod_cast hr_lt_tr
        have h2 : (r : ℤ) < (u : ℤ) := by exact_mod_cast hr_lt_u
        omega
      let W := Finset.univ.filter (fun w : Fin n => r < w ∧ w < u ∧ τ w < τ r)
      have hW_le1 : W.card ≤ (u : ℕ) - (r : ℕ) - 1 := by
        have hsub : W.image Fin.val ⊆ Finset.Ioo (r : ℕ) (u : ℕ) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact Finset.mem_Ioo.mpr ⟨hw.1, hw.2.1⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ioo] at hcard
        exact hcard
      have hW_le2 : W.card ≤ (τ r : ℕ) - (r : ℕ) - 1 := by
        let g : Fin n → ℕ := fun w => (τ w).val
        have hg_inj : Function.Injective g := Fin.val_injective.comp τ.injective
        have hsub : W.image g ⊆ Finset.Ioo (r : ℕ) (τ r : ℕ) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine Finset.mem_Ioo.mpr ⟨?_, hw.2.2⟩
          rcases lt_trichotomy (τ w) r with hlt | heq | hgt
          · exfalso
            have hfix := h_lt_fix (τ w) hlt
            have htw : w = τ w := τ.injective (by rw [hfix])
            exact absurd (htw ▸ hlt) (not_lt_of_gt hw.1)
          · exfalso
            have hwu : w = u := τ.injective (heq.trans htu.symm)
            exact (ne_of_lt hw.2.1) hwu
          · exact hgt
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hg_inj, Nat.card_Ioo] at hcard
        exact hcard
      let Inv := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)
      let Inv' := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ' e.1 < τ' e.2 ∧ e.2 < e.1)
      let Rem := ({(u, r)} : Finset (Fin n × Fin n)) ∪
        W.image (fun w => (u, w)) ∪ W.image (fun w => (w, r))
      let Rest := Inv \ Rem
      have hRest_le : Rest.card ≤ Inv'.card := by
        let φ : Fin n × Fin n → Fin n × Fin n := fun e => if e.2 = r then (e.1, u) else e
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro ⟨x, y⟩ hxy
          simp only [Finset.mem_coe, Rest, Rem, Inv, Finset.mem_sdiff, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Prod.mk.injEq, not_or, not_exists, not_and] at hxy
          rcases hxy with ⟨⟨htxy, hyx⟩, ⟨⟨hne_ur, hnot_uw⟩, hnot_wr⟩⟩
          have hxr : x ≠ r := by
            intro h; subst h
            have hy_fix := h_lt_fix y hyx
            rw [hy_fix] at htxy
            exact absurd (lt_trans (lt_trans hyx hr_lt_tr) htxy) (lt_irrefl _)
          have hyu : y ≠ u := by
            intro h
            have htx_lt_r : τ x < r := by rw [h, htu] at htxy; exact htxy
            have hfix := h_lt_fix (τ x) htx_lt_r
            have hx_eq : x = τ x := τ.injective (by rw [hfix])
            have hux : u < x := by rw [← h]; exact hyx
            exact absurd (lt_trans hr_lt_u hux) (not_lt_of_gt (hx_eq ▸ htx_lt_r))
          simp only [Finset.mem_coe]
          by_cases hyr : y = r
          · subst hyr
            have hxu : x ≠ u := fun h => hne_ur h rfl
            have hux : u < x := by
              rcases lt_trichotomy x u with hlt | heq | hgt
              · exfalso
                exact hnot_wr x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, hlt, htxy⟩) rfl rfl
              · exact absurd heq hxu
              · exact hgt
            simp only [φ, ↓reduceIte, Inv', Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hτ'_other x hxr hxu, hτ'_u]
            exact ⟨htxy, hux⟩
          · simp only [φ, if_neg hyr, Inv', Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxu : x = u
            · have hy_lt_u : y < u := by rw [← hxu]; exact hyx
              have hty_gt_r : r < τ y := by rw [hxu, htu] at htxy; exact htxy
              have hry : r < y := by
                rcases lt_trichotomy y r with hlt | heq | hgt
                · exfalso
                  rw [h_lt_fix y hlt] at hty_gt_r
                  exact absurd (lt_trans hty_gt_r hlt) (lt_irrefl _)
                · exact absurd heq hyr
                · exact hgt
              have htr_lt_ty : τ r < τ y := by
                rcases lt_trichotomy (τ y) (τ r) with hlt | heq | hgt
                · exfalso
                  exact hnot_uw y
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry, hy_lt_u, hlt⟩) hxu.symm rfl
                · exact absurd (τ.injective heq) hyr
                · exact hgt
              rw [hxu, hτ'_u, hτ'_other y hyr hyu]
              exact ⟨htr_lt_ty, hy_lt_u⟩
            · rw [hτ'_other x hxr hxu, hτ'_other y hyr hyu]
              exact ⟨htxy, hyx⟩
        · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
          have hyu_of_mem : ∀ {x y : Fin n}, (x, y) ∈ (Rest : Set (Fin n × Fin n)) → y ≠ u := by
            intro x y hmem h
            simp only [Finset.mem_coe, Rest, Finset.mem_sdiff, Inv, Finset.mem_filter,
              Finset.mem_univ, true_and] at hmem
            have htx_lt_r : τ x < r := by have := hmem.1.1; rwa [h, htu] at this
            have hfix := h_lt_fix (τ x) htx_lt_r
            have hx_eq : x = τ x := τ.injective (by rw [hfix])
            have hux : u < x := by have := hmem.1.2; rwa [h] at this
            exact absurd (lt_trans hr_lt_u hux) (not_lt_of_gt (hx_eq ▸ htx_lt_r))
          have hyu₁ := hyu_of_mem h₁
          have hyu₂ := hyu_of_mem h₂
          by_cases hy₁ : y₁ = r <;> by_cases hy₂ : y₂ = r <;>
            simp only [φ, hy₁, hy₂, ↓reduceIte, Prod.mk.injEq] at heq
          · exact Prod.ext heq.1 (hy₁.trans hy₂.symm)
          · exact absurd heq.2.symm hyu₂
          · exact absurd heq.2 hyu₁
          · exact Prod.ext heq.1 heq.2
      have hRem_le : Rem.card ≤ 1 + 2 * W.card := by
        have hc1 : ({(u, r)} : Finset (Fin n × Fin n)).card = 1 := Finset.card_singleton _
        have hc2 : (W.image (fun w => (u, w))).card ≤ W.card := Finset.card_image_le
        have hc3 : (W.image (fun w => (w, r))).card ≤ W.card := Finset.card_image_le
        calc Rem.card
            ≤ ({(u, r)} ∪ W.image (fun w => (u, w))).card +
                (W.image (fun w => (w, r))).card := Finset.card_union_le _ _
          _ ≤ ({(u, r)} : Finset (Fin n × Fin n)).card +
                (W.image (fun w => (u, w))).card + (W.image (fun w => (w, r))).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 1 + 2 * W.card := by omega
      have hInv_le : Inv.card ≤ Rest.card + Rem.card := by
        have hsub : Inv ⊆ Rest ∪ Rem := by
          intro e he
          by_cases hrem : e ∈ Rem
          · exact Finset.mem_union_right _ hrem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hrem⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      change Inv.card ≤ ∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ))
      change Inv'.card ≤ ∑ v : Fin n, Int.natAbs ((τ' v : ℤ) - (v : ℤ)) at hih
      have hr_lt_tr' : (r : ℕ) < (τ r : ℕ) := hr_lt_tr
      have hr_lt_u' : (r : ℕ) < (u : ℕ) := hr_lt_u
      omega
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hS0 : S.card = 0 := by rw [hEmpty]; rfl
      exact ih τ (by dsimp only [S] at hS0; omega)

/-- General left Diaconis-Graham inequality: `K(σ, ρ) ≤ F(σ, ρ)`. -/
lemma kendallTau_le_footrule {n : ℕ} (σ ρ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card ≤
      ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)) := by
  let τ : Equiv.Perm (Fin n) := ρ.symm.trans σ
  have hK : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card := by
    refine Finset.card_bij (fun e _ => (ρ e.1, ρ e.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      have h' := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [τ, Equiv.trans_apply] using h'⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ρ.injective h.1) (ρ.injective h.2)
    · intro ⟨i, j⟩ h
      have h' := (Finset.mem_filter.mp h).2
      refine ⟨(ρ.symm i, ρ.symm j), ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [τ, Equiv.trans_apply] using h'⟩
  have hF : (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))) =
      ∑ i : Fin n, Int.natAbs ((τ i : ℤ) - (i : ℤ)) := by
    refine (Equiv.sum_comp ρ.symm
      (fun v => Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [τ]
  rw [hK, hF]
  exact kendallTau_one_le_footrule_one τ

/-- On a tournament, `K(σ, ρ) ≤ cost adj σ + cost adj ρ`. -/
lemma kendallTau_le_cost_add_cost {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) (σ ρ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card ≤
      cost adj σ + cost adj ρ := by
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)
  let Bσ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  let Bρ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ ρ e.2 < ρ e.1)
  let D₁ := D.filter (fun e => adj e.1 e.2 = true)
  let D₂ := D.filter (fun e => adj e.1 e.2 = false)
  have hpart : D.card = D₁.card + D₂.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
      cases adj e.1 e.2 <;> simp
    · rw [Finset.disjoint_filter]; intro e _ h1 h2; rw [h1] at h2; cases h2
  have h1 : D₁.card ≤ Bρ.card := by
    refine Finset.card_le_card fun e he => ?_
    simp only [D₁, D, Bρ, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.2, he.1.2⟩
  have h2 : D₂.card ≤ Bσ.card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [Finset.mem_coe, D₂, D, Bσ, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.swap] at he ⊢
      have huv : u ≠ v := fun h => by subst h; exact lt_irrefl _ he.1.1
      have hvu : adj v u = true := by
        have hanti : adj u v = !(adj v u) := isTournament_antisymm_adj ht huv
        rw [he.2] at hanti
        cases hvu' : adj v u <;> simp [hvu'] at hanti ⊢
      exact ⟨hvu, he.1.1⟩
    · intro a _ b _ h; exact Prod.swap_injective h
  unfold cost
  change D.card ≤ Bσ.card + Bρ.card
  omega

/-- Coppersmith-Fleischer-Rudra Lemma 3: `cost adj ρ ≤ cost adj σ + K(σ, ρ)` on any digraph. -/
lemma cost_le_cost_add_kendallTau {n : ℕ} (adj : Fin n → Fin n → Bool)
    (σ ρ : Equiv.Perm (Fin n)) :
    cost adj ρ ≤ cost adj σ +
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card := by
  unfold cost
  let Bσ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  let Bρ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ ρ e.2 < ρ e.1)
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)
  have hsub : Bρ ⊆ Bσ ∪ D := by
    intro ⟨u, v⟩ h
    simp only [Bρ, Bσ, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rcases lt_trichotomy (σ u) (σ v) with hlt | heq | hgt
    · right; exact ⟨hlt, h.2⟩
    · exfalso
      have huv : u = v := σ.injective heq
      subst huv
      exact lt_irrefl _ h.2
    · left; exact ⟨h.1, hgt⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le Bσ D)

/-! ### 3. Coppersmith-Fleischer-Rudra 5-Approximation of Borda / Indegree Sort -/

/-- Coppersmith-Fleischer-Rudra Lemma 1:
`∑ v, |σ v - indeg v| ≤ 2 * cost adj σ` in any tournament. -/
lemma cfr_lemma1 {n : ℕ} {adj : Fin n → Fin n → Bool} (ht : IsTournament ⟨n, adj⟩)
    (σ : Equiv.Perm (Fin n)) :
    (∑ v : Fin n,
      Int.natAbs ((σ v : ℤ) - ((Finset.univ.filter (fun u : Fin n => adj u v = true)).card : ℤ))) ≤
      2 * cost adj σ := by
  have hpoint : ∀ v : Fin n,
      Int.natAbs ((σ v : ℤ) - ((Finset.univ.filter (fun u : Fin n => adj u v = true)).card : ℤ)) ≤
        (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card +
        (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card := by
    intro v
    let WL_in := (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj u v = true)).card
    let WL_out := (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card
    let WR_in := (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card
    have hindeg : (Finset.univ.filter (fun u : Fin n => adj u v = true)).card = WL_in + WR_in := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro huv
          have hne : u ≠ v := by
            intro h; subst h
            rw [isTournament_irrefl_adj ht u] at huv
            cases huv
          rcases lt_trichotomy (σ u) (σ v) with hlt | heq | hgt
          · left; exact ⟨hlt, huv⟩
          · exact absurd (σ.injective heq) hne
          · right; exact ⟨hgt, huv⟩
        · rintro (⟨_, huv⟩ | ⟨_, huv⟩) <;> exact huv
      · rw [Finset.disjoint_filter]
        intro u _ h1 h2
        exact absurd (lt_trans h1.1 h2.1) (lt_irrefl _)
    have hrank : (σ v).val = WL_in + WL_out := by
      rw [rank_eq_card_lt σ v, ← Finset.card_union_of_disjoint]
      · congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hlt
          have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
          have hanti : adj u v = !(adj v u) := isTournament_antisymm_adj ht hne
          cases hvu : adj v u
          · left; refine ⟨hlt, ?_⟩; rw [hvu] at hanti; exact hanti
          · right; exact ⟨hlt, rfl⟩
        · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) <;> exact hlt
      · rw [Finset.disjoint_filter]
        intro u _ h1 h2
        have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ h1.1
        have hanti : adj u v = !(adj v u) := isTournament_antisymm_adj ht hne
        rw [h1.2, h2.2] at hanti
        cases hanti
    change Int.natAbs ((σ v : ℤ) - _) ≤ WL_out + WR_in
    rw [hindeg]
    have hrv : ((σ v : ℤ)) = (WL_in : ℤ) + WL_out := by exact_mod_cast hrank
    rw [hrv]
    omega
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  change (∑ v : Fin n, Int.natAbs _) ≤ 2 * B.card
  calc (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - ((Finset.univ.filter (fun u => adj u v = true)).card : ℤ)))
      ≤ ∑ v : Fin n,
          ((Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card +
           (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card) :=
        Finset.sum_le_sum (fun v _ => hpoint v)
    _ = (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card) +
        (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card) :=
        Finset.sum_add_distrib
    _ = B.card + B.card := by
        congr 1
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [B, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact ⟨hp.2, hp.1⟩
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.1 (heq_of_eq h.2)
          · intro ⟨v, u⟩ hp
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp.2, hp.1], rfl⟩
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [B, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact ⟨hp.2, hp.1⟩
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.2 (heq_of_eq h.1)
          · intro ⟨u, v⟩ hp
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp.2, hp.1], rfl⟩
    _ = 2 * B.card := by omega

/-- Coppersmith-Fleischer-Rudra Lemma 2 (L1 rearrangement inequality):
Any permutation `π_deg` that sorts `a : Fin n → ℤ` in non-decreasing order minimizes
`∑ v, |(σ v : ℤ) - a v|` over all `σ : Equiv.Perm (Fin n)`. -/
lemma cfr_lemma2 {n : ℕ} (a : Fin n → ℤ) (π_deg σ : Equiv.Perm (Fin n))
    (hdeg : ∀ u v : Fin n, π_deg u < π_deg v → a u ≤ a v) :
    (∑ v : Fin n, Int.natAbs ((π_deg v : ℤ) - a v)) ≤
      ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - a v) := by
  let b : Fin n → ℤ := fun i => a (π_deg.symm i)
  have hb_mono : ∀ i j : Fin n, i < j → b i ≤ b j := by
    intro i j hij
    exact hdeg (π_deg.symm i) (π_deg.symm j) (by simpa using hij)
  have hrew : ∀ ρ : Equiv.Perm (Fin n),
      (∑ v : Fin n, Int.natAbs ((ρ v : ℤ) - a v)) =
        ∑ i : Fin n, Int.natAbs (((π_deg.symm.trans ρ) i : ℤ) - b i) := by
    intro ρ
    refine (Equiv.sum_comp π_deg.symm
      (fun v => Int.natAbs ((ρ v : ℤ) - a v))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b]
  rw [hrew π_deg, hrew σ]
  have hid' : ∀ i : Fin n, (π_deg.symm.trans π_deg) i = i := fun i => by simp
  suffices hmain : ∀ d : ℕ, ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun i : Fin n => τ i ≠ i)).card ≤ d →
      (∑ i : Fin n, Int.natAbs ((i : ℤ) - b i)) ≤
        ∑ i : Fin n, Int.natAbs ((τ i : ℤ) - b i) by
    simpa [hid'] using hmain _ (π_deg.symm.trans σ) le_rfl
  intro d
  induction d with
  | zero =>
    intro τ hd
    have hfix : ∀ i : Fin n, τ i = i := by
      intro i
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n => τ j ≠ j)).card :=
        Finset.card_pos.mpr ⟨i, by simp [hne]⟩
      omega
    simp [hfix]
  | succ d ih =>
    intro τ hd
    let S := Finset.univ.filter (fun i : Fin n => τ i ≠ i)
    have hdS : S.card ≤ d + 1 := hd
    by_cases hS : S.Nonempty
    · let r : Fin n := S.min' hS
      have hr_mem : r ∈ S := Finset.min'_mem S hS
      have hr_ne : τ r ≠ r := (Finset.mem_filter.mp hr_mem).2
      have h_lt_fix : ∀ i : Fin n, i < r → τ i = i := by
        intro i hi
        by_contra hne
        exact not_le_of_gt hi (Finset.min'_le S i (by simp [S, hne]))
      have hr_lt_tr : r < τ r := by
        rcases lt_trichotomy (τ r) r with hlt | heq | hgt
        · exact absurd (τ.injective (by rw [h_lt_fix (τ r) hlt])) hr_ne
        · exact absurd heq hr_ne
        · exact hgt
      let u : Fin n := τ.symm r
      have htu : τ u = r := Equiv.apply_symm_apply τ r
      have hr_lt_u : r < u := by
        rcases lt_trichotomy u r with hlt | heq | hgt
        · exfalso
          have hfix := h_lt_fix u hlt
          rw [htu] at hfix
          exact (ne_of_lt hlt) hfix.symm
        · exfalso
          rw [heq] at htu
          exact hr_ne htu
        · exact hgt
      have hbru : b r ≤ b u := hb_mono r u hr_lt_u
      let τ' : Equiv.Perm (Fin n) := (Equiv.swap r u).trans τ
      have hτ'_r : τ' r = r := by simp [τ', Equiv.swap_apply_left, htu]
      have hτ'_u : τ' u = τ r := by simp [τ', Equiv.swap_apply_right]
      have hτ'_other : ∀ x : Fin n, x ≠ r → x ≠ u → τ' x = τ x := by
        intro x hxr hxu; simp [τ', Equiv.swap_apply_of_ne_of_ne hxr hxu]
      have hS'_sub : Finset.univ.filter (fun i : Fin n => τ' i ≠ i) ⊆ S.erase r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxr : x ≠ r := fun h => by subst h; exact hx hτ'_r
        refine Finset.mem_erase.mpr ⟨hxr, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro htx
        by_cases hxu : x = u
        · rw [hxu] at htx
          rw [htu] at htx
          exact (ne_of_lt hr_lt_u) htx
        · exact hx (by rw [hτ'_other x hxr hxu, htx])
      have hd' : (Finset.univ.filter (fun i : Fin n => τ' i ≠ i)).card ≤ d := by
        have h1 := Finset.card_le_card hS'_sub
        have h2 := Finset.card_erase_of_mem hr_mem
        have hpos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      refine le_trans (ih τ' hd') ?_
      have hsum_eq : ∀ f : Fin n → ℕ,
          ∑ v : Fin n, f v = f r + f u + ∑ v ∈ (Finset.univ.erase r).erase u, f v := by
        intro f
        have hru : u ∈ Finset.univ.erase r :=
          Finset.mem_erase.mpr ⟨(ne_of_lt hr_lt_u).symm, Finset.mem_univ u⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ hru, add_assoc]
      rw [hsum_eq (fun v => Int.natAbs ((τ' v : ℤ) - b v)),
        hsum_eq (fun v => Int.natAbs ((τ v : ℤ) - b v))]
      have hrest :
          (∑ v ∈ (Finset.univ.erase r).erase u, Int.natAbs ((τ' v : ℤ) - b v)) =
          (∑ v ∈ (Finset.univ.erase r).erase u, Int.natAbs ((τ v : ℤ) - b v)) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
        rw [hτ'_other v hv.2 hv.1]
      rw [hrest, hτ'_r, hτ'_u, htu]
      have hpq : (r : ℤ) < (τ r : ℤ) := by exact_mod_cast hr_lt_tr
      omega
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hS0 : S.card = 0 := by rw [hEmpty]; rfl
      exact ih τ (by dsimp only [S] at hS0; omega)

/-- **Coppersmith-Fleischer-Rudra Theorem 1 (2006)**:
Any permutation `π_deg` sorting a tournament in non-decreasing order of indegree is a
5-approximation to every ranking `σ`: `cost adj π_deg ≤ 5 * cost adj σ`. -/
lemma cost_borda_le_five_mul_cost {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) (π_deg σ : Equiv.Perm (Fin n))
    (hdeg : ∀ u v : Fin n, π_deg u < π_deg v →
      (Finset.univ.filter (fun x : Fin n => adj x u = true)).card ≤
      (Finset.univ.filter (fun x : Fin n => adj x v = true)).card) :
    cost adj π_deg ≤ 5 * cost adj σ := by
  let indeg : Fin n → ℤ :=
    fun v => ((Finset.univ.filter (fun x : Fin n => adj x v = true)).card : ℤ)
  have hdegZ : ∀ u v : Fin n, π_deg u < π_deg v → indeg u ≤ indeg v := by
    intro u v huv
    dsimp only [indeg]
    exact_mod_cast hdeg u v huv
  have h1 : (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - indeg v)) ≤ 2 * cost adj σ :=
    cfr_lemma1 ht σ
  have h2 : (∑ v : Fin n, Int.natAbs ((π_deg v : ℤ) - indeg v)) ≤
      ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - indeg v) :=
    cfr_lemma2 indeg π_deg σ hdegZ
  have htri : (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (π_deg v : ℤ))) ≤
      (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - indeg v)) +
      (∑ v : Fin n, Int.natAbs ((π_deg v : ℤ) - indeg v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    omega
  have h3 := cost_le_cost_add_kendallTau adj σ π_deg
  have h4 := kendallTau_le_footrule σ π_deg
  omega

/-! ### 1. Block Concatenation & Respecting Split of Permutations -/

lemma exists_concatPerm {m k : ℕ} (hk : k ≤ m)
    (τ_L : Equiv.Perm (Fin k)) (τ_R : Equiv.Perm (Fin (m - k))) :
    ∃ τ_cat : Equiv.Perm (Fin m),
      (∀ i : Fin m, ∀ hi : i.val < k, (τ_cat i).val = (τ_L ⟨i.val, hi⟩).val) ∧
      (∀ i : Fin m, ∀ hi : k ≤ i.val,
        (τ_cat i).val = k + (τ_R ⟨i.val - k, by omega⟩).val) := by
  let toF : Fin m → Fin m := fun i =>
    if hi : i.val < k then
      ⟨(τ_L ⟨i.val, hi⟩).val, lt_of_lt_of_le (τ_L ⟨i.val, hi⟩).isLt hk⟩
    else
      ⟨k + (τ_R ⟨i.val - k, by omega⟩).val, by have := (τ_R ⟨i.val - k, by omega⟩).isLt; omega⟩
  let invF : Fin m → Fin m := fun j =>
    if hj : j.val < k then
      ⟨(τ_L.symm ⟨j.val, hj⟩).val, lt_of_lt_of_le (τ_L.symm ⟨j.val, hj⟩).isLt hk⟩
    else
      ⟨k + (τ_R.symm ⟨j.val - k, by omega⟩).val,
        by have := (τ_R.symm ⟨j.val - k, by omega⟩).isLt; omega⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    ext
    by_cases hi : i.val < k
    · have h1 : (toF i).val < k := by
        dsimp [toF]; rw [dif_pos hi]; exact (τ_L ⟨i.val, hi⟩).isLt
      dsimp [invF, toF]
      rw [dif_pos h1]
      simp only [dif_pos hi, Fin.eta, Equiv.symm_apply_apply]
    · have h1 : ¬ (toF i).val < k := by
        dsimp [toF]; rw [dif_neg hi]; simp only [Fin.val_mk]; omega
      dsimp [invF, toF]
      rw [dif_neg h1]
      simp only [dif_neg hi, Fin.val_mk]
      have hsub : k + (τ_R ⟨i.val - k, by omega⟩).val - k =
          (τ_R ⟨i.val - k, by omega⟩).val := by omega
      have heq : (⟨k + (τ_R ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (m - k)) =
          τ_R ⟨i.val - k, by omega⟩ := Fin.ext hsub
      rw [heq, Equiv.symm_apply_apply]
      dsimp
      omega
  · intro j
    ext
    by_cases hj : j.val < k
    · have h1 : (invF j).val < k := by
        dsimp [invF]; rw [dif_pos hj]; exact (τ_L.symm ⟨j.val, hj⟩).isLt
      dsimp [toF, invF]
      rw [dif_pos h1]
      simp only [dif_pos hj, Fin.eta, Equiv.apply_symm_apply]
    · have h1 : ¬ (invF j).val < k := by
        dsimp [invF]; rw [dif_neg hj]; simp only [Fin.val_mk]; omega
      dsimp [toF, invF]
      rw [dif_neg h1]
      simp only [dif_neg hj, Fin.val_mk]
      have hsub : k + (τ_R.symm ⟨j.val - k, by omega⟩).val - k =
          (τ_R.symm ⟨j.val - k, by omega⟩).val := by omega
      have heq : (⟨k + (τ_R.symm ⟨j.val - k, by omega⟩).val - k, by omega⟩ : Fin (m - k)) =
          τ_R.symm ⟨j.val - k, by omega⟩ := Fin.ext hsub
      rw [heq, Equiv.apply_symm_apply]
      dsimp
      omega
  · intro i hi
    change (toF i).val = _
    dsimp [toF]; rw [dif_pos hi]
  · intro i hi
    have hnot : ¬ i.val < k := by omega
    change (toF i).val = _
    dsimp [toF]; rw [dif_neg hnot]

lemma exists_split_of_respects {m k : ℕ} (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (hresp : ∀ i : Fin m, (π i).val < k ↔ i.val < k) :
    ∃ (π_L : Equiv.Perm (Fin k)) (π_R : Equiv.Perm (Fin (m - k))),
      (∀ i : Fin m, ∀ hi : i.val < k, (π i).val = (π_L ⟨i.val, hi⟩).val) ∧
      (∀ i : Fin m, ∀ hi : k ≤ i.val,
        (π i).val = k + (π_R ⟨i.val - k, by omega⟩).val) := by
  have hsymm : ∀ j : Fin m, (π.symm j).val < k ↔ j.val < k := by
    intro j
    have h := hresp (π.symm j)
    simpa using h.symm
  let π_L : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val,
        (hresp ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).mpr i.isLt⟩
      invFun := fun j => ⟨(π.symm ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val,
        (hsymm ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).mpr j.isLt⟩
      left_inv := fun i => by ext; simp
      right_inv := fun j => by ext; simp }
  let π_R : Equiv.Perm (Fin (m - k)) :=
    { toFun := fun i => ⟨(π ⟨k + i.val, by omega⟩).val - k, by
        have h1 : ¬ (⟨k + i.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π ⟨k + i.val, by omega⟩).val < k := mt (hresp _).mp h1
        have h3 := (π ⟨k + i.val, by omega⟩).isLt
        omega⟩
      invFun := fun j => ⟨(π.symm ⟨k + j.val, by omega⟩).val - k, by
        have h1 : ¬ (⟨k + j.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π.symm ⟨k + j.val, by omega⟩).val < k := mt (hsymm _).mp h1
        have h3 := (π.symm ⟨k + j.val, by omega⟩).isLt
        omega⟩
      left_inv := fun i => by
        ext; dsimp
        have h1 : ¬ (⟨k + i.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π ⟨k + i.val, by omega⟩).val < k := mt (hresp _).mp h1
        have heq : (⟨k + ((π ⟨k + i.val, by omega⟩).val - k), by omega⟩ : Fin m) =
            π ⟨k + i.val, by omega⟩ := by ext; dsimp; omega
        rw [heq, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun j => by
        ext; dsimp
        have h1 : ¬ (⟨k + j.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π.symm ⟨k + j.val, by omega⟩).val < k := mt (hsymm _).mp h1
        have heq : (⟨k + ((π.symm ⟨k + j.val, by omega⟩).val - k), by omega⟩ : Fin m) =
            π.symm ⟨k + j.val, by omega⟩ := by ext; dsimp; omega
        rw [heq, Equiv.apply_symm_apply]; dsimp; omega }
  refine ⟨π_L, π_R, ?_, ?_⟩
  · intro i hi; rfl
  · intro i hi
    dsimp [π_R]
    have hnot : ¬ i.val < k := by omega
    have hpi : ¬ (π i).val < k := mt (hresp i).mp hnot
    have hi_eq : (⟨k + (i.val - k), by omega⟩ : Fin m) = i := by ext; dsimp; omega
    rw [hi_eq]
    omega

/-! ### 2. Exact Two-Block Cut Cost Identity -/

lemma cost_concat_eq {m k : ℕ} (hk : k ≤ m) (adj : Fin m → Fin m → Bool)
    (τ_L : Equiv.Perm (Fin k)) (τ_R : Equiv.Perm (Fin (m - k)))
    (τ : Equiv.Perm (Fin m))
    (hL : ∀ i : Fin m, ∀ hi : i.val < k, (τ i).val = (τ_L ⟨i.val, hi⟩).val)
    (hR : ∀ i : Fin m, ∀ hi : k ≤ i.val,
      (τ i).val = k + (τ_R ⟨i.val - k, by omega⟩).val) :
    cost adj τ =
      cost (fun i j : Fin k => adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) τ_L +
      cost (fun i j : Fin (m - k) => adj ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) τ_R +
      ((Finset.univ : Finset (Fin k × Fin (m - k))).filter
        (fun p => adj ⟨k + p.2.val, by omega⟩
          ⟨p.1.val, lt_of_lt_of_le p.1.isLt hk⟩ = true)).card := by
  let B := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun e => adj e.1 e.2 = true ∧ τ e.2 < τ e.1)
  let B_LL := B.filter (fun e => e.1.val < k ∧ e.2.val < k)
  let B_RR := B.filter (fun e => k ≤ e.1.val ∧ k ≤ e.2.val)
  let B_RL := B.filter (fun e => k ≤ e.1.val ∧ e.2.val < k)
  have hB_union : B = B_LL ∪ B_RR ∪ B_RL := by
    ext ⟨u, v⟩
    simp only [B, B_LL, B_RR, B_RL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hlt⟩
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · left; left; exact ⟨⟨hadj, hlt⟩, hu, hv⟩
      · exfalso
        have hv' : k ≤ v.val := by omega
        have htu := hL u hu
        have htv := hR v hv'
        have hul := (τ_L ⟨u.val, hu⟩).isLt
        have hlt_val : (τ v).val < (τ u).val := hlt
        omega
      · right; exact ⟨⟨hadj, hlt⟩, by omega, hv⟩
      · left; right; exact ⟨⟨hadj, hlt⟩, by omega, by omega⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint B_LL B_RR := by
    rw [Finset.disjoint_filter]; intro e _ h1 h2; omega
  have hdisj2 : Disjoint (B_LL ∪ B_RR) B_RL := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_filter] <;> intro e _ h1 h2 <;> omega
  have hcardB : B.card = B_LL.card + B_RR.card + B_RL.card := by
    rw [hB_union, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hcLL : B_LL.card =
      cost (fun i j : Fin k => adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) τ_L := by
    unfold cost
    refine Finset.card_bij (fun e he =>
      (⟨e.1.val, (Finset.mem_filter.mp he).2.1⟩, ⟨e.2.val, (Finset.mem_filter.mp he).2.2⟩))
      ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [B_LL, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hadj, hlt⟩, hu, hv⟩
      refine ⟨hadj, ?_⟩
      change (τ_L ⟨v.val, hv⟩).val < (τ_L ⟨u.val, hu⟩).val
      rw [← hL v hv, ← hL u hu]
      exact hlt
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      refine ⟨(⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), ?_, by simp⟩
      simp only [B_LL, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
      refine ⟨⟨hij.1, ?_⟩, i.isLt, j.isLt⟩
      change (τ ⟨j.val, _⟩).val < (τ ⟨i.val, _⟩).val
      rw [hL _ j.isLt, hL _ i.isLt]
      exact hij.2
  have hcRR : B_RR.card =
      cost (fun i j : Fin (m - k) => adj ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) τ_R := by
    unfold cost
    refine Finset.card_bij (fun e he =>
      (⟨e.1.val - k, by have := (Finset.mem_filter.mp he).2.1; omega⟩,
       ⟨e.2.val - k, by have := (Finset.mem_filter.mp he).2.2; omega⟩))
      ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [B_RR, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hadj, hlt⟩, hu, hv⟩
      have hu_eq : (⟨k + (u.val - k), by omega⟩ : Fin m) = u := by ext; dsimp; omega
      have hv_eq : (⟨k + (v.val - k), by omega⟩ : Fin m) = v := by ext; dsimp; omega
      rw [hu_eq, hv_eq]
      refine ⟨hadj, ?_⟩
      have htu := hR u hu
      have htv := hR v hv
      have hlt_val : (τ v).val < (τ u).val := hlt
      change (τ_R ⟨v.val - k, _⟩).val < (τ_R ⟨u.val - k, _⟩).val
      omega
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h
      dsimp at h
      have hu₁ : k ≤ u₁.val := by simpa using (Finset.mem_filter.mp h₁).2.1
      have hv₁ : k ≤ v₁.val := by simpa using (Finset.mem_filter.mp h₁).2.2
      have hu₂ : k ≤ u₂.val := by simpa using (Finset.mem_filter.mp h₂).2.1
      have hv₂ : k ≤ v₂.val := by simpa using (Finset.mem_filter.mp h₂).2.2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext <;> dsimp <;> omega
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      refine ⟨(⟨k + i.val, by omega⟩, ⟨k + j.val, by omega⟩), ?_, ?_⟩
      · simp only [B_RR, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
        refine ⟨⟨hij.1, ?_⟩, by omega, by omega⟩
        change (τ ⟨k + j.val, _⟩).val < (τ ⟨k + i.val, _⟩).val
        rw [hR ⟨k + j.val, by omega⟩ (by simp),
          hR ⟨k + i.val, by omega⟩ (by simp)]
        have hij_val : (τ_R j).val < (τ_R i).val := hij.2
        have hi_sub : (⟨(⟨k + i.val, by omega⟩ : Fin m).val - k, by omega⟩ : Fin (m - k)) = i := by
          ext; simp
        have hj_sub : (⟨(⟨k + j.val, by omega⟩ : Fin m).val - k, by omega⟩ : Fin (m - k)) = j := by
          ext; simp
        rw [hi_sub, hj_sub]
        omega
      · ext <;> simp
  have hcRL : B_RL.card =
      ((Finset.univ : Finset (Fin k × Fin (m - k))).filter
        (fun p => adj ⟨k + p.2.val, by omega⟩
          ⟨p.1.val, lt_of_lt_of_le p.1.isLt hk⟩ = true)).card := by
    refine Finset.card_bij (fun e he =>
      (⟨e.2.val, (Finset.mem_filter.mp he).2.2⟩,
       ⟨e.1.val - k, by have := (Finset.mem_filter.mp he).2.1; omega⟩))
      ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [B_RL, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hadj, _⟩, hu, _⟩
      have hu_eq : (⟨k + (u.val - k), by omega⟩ : Fin m) = u := by ext; dsimp; omega
      rwa [hu_eq]
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h
      dsimp at h
      have hu₁ : k ≤ u₁.val := by simpa using (Finset.mem_filter.mp h₁).2.1
      have hu₂ : k ≤ u₂.val := by simpa using (Finset.mem_filter.mp h₂).2.1
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext <;> dsimp <;> omega
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      refine ⟨(⟨k + j.val, by omega⟩, ⟨i.val, lt_of_lt_of_le i.isLt hk⟩), ?_, ?_⟩
      · simp only [B_RL, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
        refine ⟨⟨hij, ?_⟩, by omega, i.isLt⟩
        change (τ ⟨i.val, _⟩).val < (τ ⟨k + j.val, _⟩).val
        rw [hL ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ i.isLt,
          hR ⟨k + j.val, by omega⟩ (by simp)]
        have hi_lt := (τ_L i).isLt
        omega
      · ext <;> simp
  change B.card = _
  rw [hcardB, hcLL, hcRR, hcRL]

/-- Corollary: `cost adj 1` equals `c_L + c_R + cross_arcs`, so `c_L + c_R ≤ c_S`. -/
lemma cost_one_split_eq {m k : ℕ} (hk : k ≤ m) (adj : Fin m → Fin m → Bool) :
    cost adj 1 =
      cost (fun i j : Fin k => adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) 1 +
      cost (fun i j : Fin (m - k) => adj ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) 1 +
      ((Finset.univ : Finset (Fin k × Fin (m - k))).filter
        (fun p => adj ⟨k + p.2.val, by omega⟩
          ⟨p.1.val, lt_of_lt_of_le p.1.isLt hk⟩ = true)).card := by
  refine cost_concat_eq hk adj 1 1 1 (fun i _ => rfl) (fun i hi => ?_)
  simp only [Equiv.Perm.one_apply, Fin.val_mk]; omega

/-! ### 3. Contiguous-Interval Inheritance of Single-Vertex-Move Local Optimality -/

lemma interval_local_opt {n a m : ℕ} (ha : a + m ≤ n) (A : Fin n → Fin n → Bool)
    (hloc : ∀ (u : Fin n) (π' : Equiv.Perm (Fin n)),
      (∀ x y : Fin n, x ≠ u → y ≠ u → (π' x < π' y ↔ x < y)) →
      cost A 1 ≤ cost A π') :
    let sub : Fin m → Fin m → Bool :=
      fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
    ∀ (u₀ : Fin m) (τ : Equiv.Perm (Fin m)),
      (∀ x y : Fin m, x ≠ u₀ → y ≠ u₀ → (τ x < τ y ↔ x < y)) →
      cost sub 1 ≤ cost sub τ := by
  intro sub u₀ τ hτ_ord
  let toF : Fin n → Fin n := fun idx =>
    if h1 : idx.val < a then idx
    else if h2 : idx.val < a + m then
      ⟨a + (τ ⟨idx.val - a, by omega⟩).val, by have := (τ ⟨idx.val - a, by omega⟩).isLt; omega⟩
    else idx
  let invF : Fin n → Fin n := fun idx =>
    if h1 : idx.val < a then idx
    else if h2 : idx.val < a + m then
      ⟨a + (τ.symm ⟨idx.val - a, by omega⟩).val,
        by have := (τ.symm ⟨idx.val - a, by omega⟩).isLt; omega⟩
    else idx
  let π' : Equiv.Perm (Fin n) :=
    { toFun := toF
      invFun := invF
      left_inv := fun idx => by
        ext
        by_cases h1 : idx.val < a
        · simp [invF, toF, h1]
        · by_cases h2 : idx.val < a + m
          · have ht1 : ¬ (toF idx).val < a := by
              dsimp [toF]; rw [dif_neg h1, dif_pos h2]; dsimp; omega
            have ht2 : (toF idx).val < a + m := by
              dsimp [toF]; rw [dif_neg h1, dif_pos h2]; dsimp
              have := (τ ⟨idx.val - a, by omega⟩).isLt; omega
            dsimp [invF, toF]
            rw [dif_neg ht1, dif_pos ht2]
            simp only [dif_neg h1, dif_pos h2]
            have heq : (⟨a + (τ ⟨idx.val - a, by omega⟩).val - a, by omega⟩ : Fin m) =
                τ ⟨idx.val - a, by omega⟩ := by ext; simp
            rw [heq, Equiv.symm_apply_apply]; dsimp; omega
          · have ht1 : ¬ (toF idx).val < a := by dsimp [toF]; rw [dif_neg h1, dif_neg h2]; exact h1
            have ht2 : ¬ (toF idx).val < a + m := by dsimp [toF]; rw [dif_neg h1, dif_neg h2]; exact h2
            dsimp [invF, toF]; rw [dif_neg ht1, dif_neg ht2, dif_neg h1, dif_neg h2]
      right_inv := fun idx => by
        ext
        by_cases h1 : idx.val < a
        · simp [toF, invF, h1]
        · by_cases h2 : idx.val < a + m
          · have ht1 : ¬ (invF idx).val < a := by
              dsimp [invF]; rw [dif_neg h1, dif_pos h2]; dsimp; omega
            have ht2 : (invF idx).val < a + m := by
              dsimp [invF]; rw [dif_neg h1, dif_pos h2]; dsimp
              have := (τ.symm ⟨idx.val - a, by omega⟩).isLt; omega
            dsimp [toF, invF]
            rw [dif_neg ht1, dif_pos ht2]
            simp only [dif_neg h1, dif_pos h2]
            have heq : (⟨a + (τ.symm ⟨idx.val - a, by omega⟩).val - a, by omega⟩ : Fin m) =
                τ.symm ⟨idx.val - a, by omega⟩ := by ext; simp
            rw [heq, Equiv.apply_symm_apply]; dsimp; omega
          · have ht1 : ¬ (invF idx).val < a := by dsimp [invF]; rw [dif_neg h1, dif_neg h2]; exact h1
            have ht2 : ¬ (invF idx).val < a + m := by dsimp [invF]; rw [dif_neg h1, dif_neg h2]; exact h2
            dsimp [toF, invF]; rw [dif_neg ht1, dif_neg ht2, dif_neg h1, dif_neg h2] }
  let u : Fin n := ⟨a + u₀.val, by omega⟩
  have hπ'_ord : ∀ x y : Fin n, x ≠ u → y ≠ u → (π' x < π' y ↔ x < y) := by
    intro x y hxu hyu
    change (toF x).val < (toF y).val ↔ x.val < y.val
    by_cases hx1 : x.val < a <;> by_cases hy1 : y.val < a
    · simp [toF, hx1, hy1]
    · by_cases hy2 : y.val < a + m
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_pos hy2, Fin.val_mk]; omega
      · simp [toF, hx1, hy1, hy2]
    · by_cases hx2 : x.val < a + m
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_pos hy1, Fin.val_mk]; omega
      · simp [toF, hx1, hx2, hy1]
    · by_cases hx2 : x.val < a + m <;> by_cases hy2 : y.val < a + m
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2, Fin.val_mk]
        let x₀ : Fin m := ⟨x.val - a, by omega⟩
        let y₀ : Fin m := ⟨y.val - a, by omega⟩
        have hx₀ : x₀ ≠ u₀ := fun h => hxu (by
          ext; have := congr_arg Fin.val h; simp only [x₀, u, Fin.val_mk] at *; omega)
        have hy₀ : y₀ ≠ u₀ := fun h => hyu (by
          ext; have := congr_arg Fin.val h; simp only [y₀, u, Fin.val_mk] at *; omega)
        have hrel : (τ x₀).val < (τ y₀).val ↔ x₀.val < y₀.val := hτ_ord x₀ y₀ hx₀ hy₀
        simp only [x₀, y₀, Fin.val_mk] at hrel
        omega
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2, Fin.val_mk]
        have := (τ ⟨x.val - a, by omega⟩).isLt
        omega
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2, Fin.val_mk]
        have := (τ ⟨y.val - a, by omega⟩).isLt
        omega
      · simp [toF, hx1, hx2, hy1, hy2]
  have hmain := hloc u π' hπ'_ord
  have hcost_decomp : ∀ (σ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)),
      (∀ x : Fin n, x.val < a ∨ a + m ≤ x.val → σ x = x) →
      (∀ i : Fin m, σ ⟨a + i.val, by omega⟩ = ⟨a + (ρ i).val, by omega⟩) →
      cost A σ = cost sub ρ +
        ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun e => ¬((a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m)) ∧
            A e.1 e.2 = true ∧ e.2 < e.1)).card := by
    intro σ ρ hout hin
    have hsigma_range : ∀ x : Fin n, a ≤ x.val ∧ x.val < a + m →
        a ≤ (σ x).val ∧ (σ x).val < a + m := by
      intro x hx
      have hx_eq : x = ⟨a + (x.val - a), by omega⟩ := by ext; dsimp; omega
      rw [hx_eq, hin ⟨x.val - a, by omega⟩]
      simp only [Fin.val_mk]
      have := (ρ ⟨x.val - a, by omega⟩).isLt
      omega
    let B := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => A e.1 e.2 = true ∧ σ e.2 < σ e.1)
    let Bin := B.filter (fun e => (a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m))
    let Bout := B.filter (fun e => ¬((a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m)))
    have hB_card : B.card = Bin.card + Bout.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Bin, Bout, Finset.mem_union, Finset.mem_filter]
        by_cases hp : (a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m) <;>
          simp [hp]
      · rw [Finset.disjoint_filter]; intro e _ h1 h2; exact h2 h1
    have hBin : Bin.card = cost sub ρ := by
      unfold cost
      refine Finset.card_bij (fun e he =>
        (⟨e.1.val - a, by have := (Finset.mem_filter.mp he).2.1; omega⟩,
         ⟨e.2.val - a, by have := (Finset.mem_filter.mp he).2.2; omega⟩))
        ?_ ?_ ?_
      · intro ⟨x, y⟩ he
        simp only [Bin, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rcases he with ⟨⟨hA, hlt⟩, hx, hy⟩
        have hx_eq : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := by ext; dsimp; omega
        have hy_eq : (⟨a + (y.val - a), by omega⟩ : Fin n) = y := by ext; dsimp; omega
        dsimp [sub]
        rw [hx_eq, hy_eq]
        refine ⟨hA, ?_⟩
        have hsx := hin ⟨x.val - a, by omega⟩
        have hsy := hin ⟨y.val - a, by omega⟩
        rw [hx_eq] at hsx; rw [hy_eq] at hsy
        have hlt_val : (σ y).val < (σ x).val := hlt
        rw [hsx, hsy] at hlt_val
        simp only [Fin.val_mk] at hlt_val
        exact Fin.lt_def.mpr (by omega)
      · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h
        dsimp at h
        have hx₁ : a ≤ x₁.val ∧ x₁.val < a + m := by simpa using (Finset.mem_filter.mp h₁).2.1
        have hy₁ : a ≤ y₁.val ∧ y₁.val < a + m := by simpa using (Finset.mem_filter.mp h₁).2.2
        have hx₂ : a ≤ x₂.val ∧ x₂.val < a + m := by simpa using (Finset.mem_filter.mp h₂).2.1
        have hy₂ : a ≤ y₂.val ∧ y₂.val < a + m := by simpa using (Finset.mem_filter.mp h₂).2.2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        ext <;> dsimp <;> omega
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        refine ⟨(⟨a + i.val, by omega⟩, ⟨a + j.val, by omega⟩), ?_, ?_⟩
        · simp only [Bin, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
          refine ⟨⟨hij.1, ?_⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          rw [hin i, hin j]
          have hij_val : (ρ j).val < (ρ i).val := hij.2
          exact Fin.lt_def.mpr (by simp only [Fin.val_mk]; omega)
        · ext <;> simp
    have hBout : Bout = (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => ¬((a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m)) ∧
          A e.1 e.2 = true ∧ e.2 < e.1) := by
      ext ⟨x, y⟩
      simp only [Bout, B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hA, hlt⟩, hnot⟩
        refine ⟨hnot, hA, ?_⟩
        have hlt_val : (σ y).val < (σ x).val := hlt
        by_cases hx : a ≤ x.val ∧ x.val < a + m
        · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
          rw [hout y hy_out] at hlt_val
          have hsx := hsigma_range x hx
          exact Fin.lt_def.mpr (by omega)
        · have hx_out : x.val < a ∨ a + m ≤ x.val := by omega
          rw [hout x hx_out] at hlt_val
          by_cases hy : a ≤ y.val ∧ y.val < a + m
          · have hsy := hsigma_range y hy
            exact Fin.lt_def.mpr (by omega)
          · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
            rw [hout y hy_out] at hlt_val
            exact Fin.lt_def.mpr hlt_val
      · rintro ⟨hnot, hA, hlt⟩
        refine ⟨⟨hA, ?_⟩, hnot⟩
        have hlt_val : y.val < x.val := hlt
        change (σ y).val < (σ x).val
        by_cases hx : a ≤ x.val ∧ x.val < a + m
        · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
          rw [hout y hy_out]
          have hsx := hsigma_range x hx
          omega
        · have hx_out : x.val < a ∨ a + m ≤ x.val := by omega
          rw [hout x hx_out]
          by_cases hy : a ≤ y.val ∧ y.val < a + m
          · have hsy := hsigma_range y hy
            omega
          · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
            rw [hout y hy_out]
            exact hlt_val
    change B.card = _
    rw [hB_card, hBin, hBout]
  have hc1 := hcost_decomp 1 1 (fun _ _ => rfl) (fun _ => rfl)
  have hc2 := hcost_decomp π' τ
    (fun x hx => by
      change toF x = x
      rcases hx with h1 | h2
      · dsimp [toF]; rw [dif_pos h1]
      · have h1 : ¬ x.val < a := by omega
        have h2' : ¬ x.val < a + m := by omega
        dsimp [toF]; rw [dif_neg h1, dif_neg h2'])
    (fun i => by
      change toF ⟨a + i.val, by omega⟩ = _
      have h1 : ¬ (⟨a + i.val, by omega⟩ : Fin n).val < a := by simp
      have h2 : (⟨a + i.val, by omega⟩ : Fin n).val < a + m := by simp [i.isLt]
      dsimp [toF]; rw [dif_neg h1, dif_pos h2]
      ext
      simp only [Fin.val_mk]
      have heq : (⟨a + i.val - a, by omega⟩ : Fin m) = i := by ext; simp
      rw [heq])
  omega

/-! ### 1. Ranking Extraction from Injective Integer Orderings -/

lemma exists_perm_order_cost {m : ℕ} (adj : Fin m → Fin m → Bool)
    (σ : Fin m → ℤ) (hσ : Function.Injective σ) :
    ∃ π : Equiv.Perm (Fin m),
      (∀ u v : Fin m, π u < π v ↔ σ u < σ v) ∧
      cost adj π =
        ((Finset.univ : Finset (Fin m × Fin m)).filter
          (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)).card := by
  let s : Finset ℤ := Finset.univ.image σ
  have hs : s.card = m := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_fin]
  let e₁ : Fin m ≃ s := Equiv.ofBijective
    (fun u => ⟨σ u, Finset.mem_image_of_mem σ (Finset.mem_univ u)⟩)
    ⟨fun u v h => hσ (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩⟩
  let iso : s ≃o Fin m := (s.orderIsoOfFin hs).symm
  let π : Equiv.Perm (Fin m) := e₁.trans iso.toEquiv
  have hord : ∀ u v : Fin m, π u < π v ↔ σ u < σ v := by
    intro u v
    change iso (e₁ u) < iso (e₁ v) ↔ σ u < σ v
    rw [OrderIso.lt_iff_lt]
    rfl
  refine ⟨π, hord, ?_⟩
  unfold cost
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hord]

/-! ### 2. Unordered Pair Decomposition & Fast 3-Case Proof of Lemma 3.4 -/

lemma costOrd_eq_sum_lt {m : ℕ} (adj : Fin m → Fin m → Bool)
    (σ : Fin m → ℤ) (hσ_irrefl : ∀ u : Fin m, adj u u = false) :
    (((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)).card : ℤ) =
      ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => e.1 < e.2),
        ((if adj e.1 e.2 = true ∧ σ e.2 < σ e.1 then (1 : ℤ) else 0) +
         (if adj e.2 e.1 = true ∧ σ e.1 < σ e.2 then (1 : ℤ) else 0)) := by
  let B := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  let B₁ := B.filter (fun e => e.1 < e.2)
  let B₂ := B.filter (fun e => e.2 < e.1)
  have hB : B = B₁ ∪ B₂ := by
    ext ⟨u, v⟩
    simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hlt⟩
      rcases lt_trichotomy u v with huv | rfl | hvu
      · left; exact ⟨⟨hadj, hlt⟩, huv⟩
      · rw [hσ_irrefl u] at hadj; cases hadj
      · right; exact ⟨⟨hadj, hlt⟩, hvu⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_filter]
    intro ⟨u, v⟩ _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hcard : (B.card : ℤ) = (B₁.card : ℤ) + (B₂.card : ℤ) := by
    rw [hB, Finset.card_union_of_disjoint hdisj]; omega
  let Pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => e.1 < e.2)
  have hc1 : (B₁.card : ℤ) =
      ∑ e ∈ Pairs, (if adj e.1 e.2 = true ∧ σ e.2 < σ e.1 then (1 : ℤ) else 0) := by
    have heq : B₁ = Pairs.filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1) := by
      ext e; simp [B₁, B, Pairs, and_comm, and_assoc]
    rw [heq, Finset.sum_boole]
  have hc2 : (B₂.card : ℤ) =
      ∑ e ∈ Pairs, (if adj e.2 e.1 = true ∧ σ e.1 < σ e.2 then (1 : ℤ) else 0) := by
    have hbij : B₂.card = (Pairs.filter (fun e => adj e.2 e.1 = true ∧ σ e.1 < σ e.2)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ h
        have h' := (Finset.mem_filter.mp h)
        have hB' := (Finset.mem_filter.mp h'.1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩, hB'⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ h
        have h' := Finset.mem_filter.mp h
        have hP := (Finset.mem_filter.mp h'.1).2
        refine ⟨(v, u), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩, hP⟩
    rw [hbij, Finset.sum_boole]
  change (B.card : ℤ) = _
  rw [hcard, hc1, hc2, ← Finset.sum_add_distrib]

/-- Helper for `pair_delta_bound`: if `x ≠ y`, `w x y` depends only on `decide (x < y)`. -/
lemma w_eq_of_lt_iff (f12 f21 x₁ y₁ x₂ y₂ : ℤ)
    (hne₁ : x₁ ≠ y₁) (hne₂ : x₂ ≠ y₂) (hiff : x₁ < y₁ ↔ x₂ < y₂) :
    (if y₁ < x₁ then f12 else 0) + (if x₁ < y₁ then f21 else 0) =
      (if y₂ < x₂ then f12 else 0) + (if x₂ < y₂ then f21 else 0) := by
  have hrev : y₁ < x₁ ↔ y₂ < x₂ := by omega
  by_cases h : x₁ < y₁
  · have h' : x₂ < y₂ := hiff.mp h
    have hn1 : ¬ y₁ < x₁ := by omega
    have hn2 : ¬ y₂ < x₂ := by omega
    simp [h, h', hn1, hn2]
  · have h' : ¬ x₂ < y₂ := mt hiff.mpr h
    have hp1 : y₁ < x₁ := by omega
    have hp2 : y₂ < x₂ := by omega
    simp [h, h', hp1, hp2]

/-- Fast 3-case cancellation for Mathieu-Schudy Lemma 3.4 (Figure 4). -/
lemma pair_delta_bound (au bu av bv c f12 f21 : ℤ)
    (hf12 : 0 ≤ f12 ∧ f12 ≤ 1) (hf21 : 0 ≤ f21 ∧ f21 ≤ 1)
    (hd1 : au ≠ av) (hd2 : au ≠ bv) (hd3 : bu ≠ av) (hd4 : bu ≠ bv)
    (hcu1 : au ≠ c) (hcu2 : bu ≠ c) (hcv1 : av ≠ c) (hcv2 : bv ≠ c) :
    let cr_u : Bool := decide ((au < c ∧ c < bu) ∨ (bu < c ∧ c < au))
    let cr_v : Bool := decide ((av < c ∧ c < bv) ∨ (bv < c ∧ c < av))
    let gu : ℤ := if cr_u = true then bu else au
    let gv : ℤ := if cr_v = true then bv else av
    let w (x y : ℤ) : ℤ := (if y < x then f12 else 0) + (if x < y then f21 else 0)
    let is_cross : Bool := decide (
      max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
      ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
      ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv))
    let is_cut_cross : Prop := is_cross = true ∧ (cr_u = true ∨ cr_v = true)
    w gu gv - w au av -
      (if cr_u = true then w bu bv - w au bv else 0) -
      (if cr_v = true then w bu bv - w bu av else 0) ≤
      if is_cut_cross then 4 else 0 := by
  intro cr_u cr_v gu gv w is_cross is_cut_cross
  have hw_bounds : ∀ x y : ℤ, x ≠ y → 0 ≤ w x y ∧ w x y ≤ 1 := by
    intro x y hne
    dsimp [w]
    by_cases h : x < y
    · have hn : ¬ y < x := by omega
      simp [h, hn]; omega
    · have hp : y < x := by omega
      simp [h, hp]; omega
  have hgu_ne_gv : gu ≠ gv := by
    dsimp [gu, gv]
    cases cr_u <;> cases cr_v <;> simp [hd1, hd2, hd3, hd4]
  by_cases hcc : is_cut_cross
  · rw [if_pos hcc]
    have b1 := hw_bounds gu gv hgu_ne_gv
    have b2 := hw_bounds au av hd1
    have b3 := hw_bounds bu bv hd4
    have b4 := hw_bounds au bv hd2
    have b5 := hw_bounds bu av hd3
    cases cr_u <;> cases cr_v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [if_neg hcc]
    cases hcu : cr_u <;> cases hcv : cr_v
    · -- Case 1: neither `u` nor `v` crosses `c`!
      simp [gu, gv, hcu, hcv]
    · have hnot_cr : ¬ (
          max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
          ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
          ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv)) := by
        intro hc
        exact hcc ⟨decide_eq_true hc, Or.inr hcv⟩
      have hcu_prop : ¬ ((au < c ∧ c < bu) ∨ (bu < c ∧ c < au)) := by
        simpa [cr_u] using hcu
      have hcv_prop : (av < c ∧ c < bv) ∨ (bv < c ∧ c < av) := by
        simpa [cr_v] using hcv
      have h1 : w au bv = w bu bv :=
        w_eq_of_lt_iff f12 f21 au bv bu bv hd2 hd4 (by omega)
      have h2 : w au av = w bu av :=
        w_eq_of_lt_iff f12 f21 au av bu av hd1 hd3 (by omega)
      simp only [gu, gv, hcu, hcv, Bool.false_eq_true, ↓reduceIte]
      linarith
    · have hnot_cr : ¬ (
          max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
          ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
          ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv)) := by
        intro hc
        exact hcc ⟨decide_eq_true hc, Or.inl hcu⟩
      have hcu_prop : (au < c ∧ c < bu) ∨ (bu < c ∧ c < au) := by
        simpa [cr_u] using hcu
      have hcv_prop : ¬ ((av < c ∧ c < bv) ∨ (bv < c ∧ c < av)) := by
        simpa [cr_v] using hcv
      have h1 : w bu av = w bu bv :=
        w_eq_of_lt_iff f12 f21 bu av bu bv hd3 hd4 (by omega)
      have h2 : w au av = w au bv :=
        w_eq_of_lt_iff f12 f21 au av au bv hd1 hd2 (by omega)
      simp only [gu, gv, hcu, hcv, Bool.false_eq_true, ↓reduceIte]
      linarith
    · have hnot_cr : ¬ (
          max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
          ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
          ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv)) := by
        intro hc
        exact hcc ⟨decide_eq_true hc, Or.inl hcu⟩
      have hcu_prop : (au < c ∧ c < bu) ∨ (bu < c ∧ c < au) := by
        simpa [cr_u] using hcu
      have hcv_prop : (av < c ∧ c < bv) ∨ (bv < c ∧ c < av) := by
        simpa [cr_v] using hcv
      have hnest : (min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∨
          (min av bv ≤ min au bu ∧ max au bu ≤ max av bv) := by
        omega
      simp only [gu, gv, hcu, hcv, ↓reduceIte]
      rcases hnest with hv_in_u | hu_in_v
      · have h1 : w bu av = w bu bv :=
          w_eq_of_lt_iff f12 f21 bu av bu bv hd3 hd4 (by omega)
        have h2 : w au av = w au bv :=
          w_eq_of_lt_iff f12 f21 au av au bv hd1 hd2 (by omega)
        linarith
      · have h1 : w au bv = w bu bv :=
          w_eq_of_lt_iff f12 f21 au bv bu bv hd2 hd4 (by omega)
        have h2 : w au av = w bu av :=
          w_eq_of_lt_iff f12 f21 au av bu av hd1 hd3 (by omega)
        linarith

/-! ### 3. Footrule Level-Set Quadratic Bound (Mathieu-Schudy Lemma 3.6) -/

lemma level_set_sq_le_two_sum {m : ℕ} (ξ : ℕ → ℕ)
    (h0 : ξ 0 = 0) (hm : ξ m = 0)
    (hlip : ∀ j < m, (ξ j : ℤ) - ξ (j + 1) ≤ 2 ∧ (ξ (j + 1) : ℤ) - ξ j ≤ 2) :
    ∀ i ≤ m, (ξ i) ^ 2 ≤ 2 * ∑ j ∈ Finset.range m, ξ j := by
  intro i hi
  by_cases hxi : ξ i = 0
  · simp [hxi]
  have hleft_step : ∀ r ≤ i, (ξ i : ℤ) - 2 * (r : ℤ) ≤ ξ (i - r) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
      have h1 := ihr (by omega)
      have h2 := (hlip (i - (r + 1)) (by omega)).2
      have heq : i - (r + 1) + 1 = i - r := by omega
      rw [heq] at h2
      omega
  have hright_step : ∀ r, i + r ≤ m → (ξ i : ℤ) - 2 * (r : ℤ) ≤ ξ (i + r) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
      have h1 := ihr (by omega)
      have h2 := (hlip (i + r) (by omega)).1
      have heq : i + r + 1 = i + (r + 1) := by omega
      rw [heq] at h2
      omega
  let t : ℕ := (ξ i + 1) / 2
  have ht_pos : 1 ≤ t := by dsimp [t]; omega
  have ht_le_i : t ≤ i := by
    by_contra hgt
    have h1 := hleft_step i le_rfl
    rw [Nat.sub_self, h0] at h1
    dsimp [t] at hgt
    omega
  have ht_le_mi : i + (t - 1) < m := by
    by_contra hge
    have h1 := hright_step (m - i) (by omega)
    have heq : i + (m - i) = m := by omega
    rw [heq, hm] at h1
    dsimp [t] at hge
    omega
  let J := Finset.Ico (i - (t - 1)) (i + t)
  have hJ_sub : J ⊆ Finset.range m := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  have hsum_ge : ∑ j ∈ J, ξ j ≤ ∑ j ∈ Finset.range m, ξ j :=
    Finset.sum_le_sum_of_subset hJ_sub
  let L := (Finset.Ico 1 t).image (fun r => i - r)
  let R := (Finset.Ico 1 t).image (fun r => i + r)
  have hLR_sub : insert i (L ∪ R) ⊆ J := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_union, L, R, Finset.mem_image, Finset.mem_Ico, J] at hj ⊢
    rcases hj with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> omega
  have hi_not_LR : i ∉ L ∪ R := by
    simp only [Finset.mem_union, L, R, Finset.mem_image, Finset.mem_Ico, not_or, not_exists, not_and]
    refine ⟨fun r hr h => by omega, fun r hr h => by omega⟩
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨r₂, hr₂, rfl⟩
    rw [Finset.mem_Ico] at hr₁ hr₂
    omega
  have hsum_L : ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r) ≤ ∑ j ∈ L, ξ j := by
    rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h => by
      have h1 := Finset.mem_Ico.mp hr₁
      have h2 := Finset.mem_Ico.mp hr₂
      omega)]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hstep := hleft_step r (by omega)
    omega
  have hsum_R : ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r) ≤ ∑ j ∈ R, ξ j := by
    rw [Finset.sum_image (fun r₁ _ r₂ _ h => by omega)]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hstep := hright_step r (by omega)
    omega
  have harith : ∀ q : ℕ, 1 ≤ q →
      q ^ 2 ≤ 2 * (q + 2 * ∑ r ∈ Finset.Ico 1 ((q + 1) / 2), (q - 2 * r)) := by
    intro q hq
    have hsum_formula : ∀ k : ℕ, 2 * k < q →
        2 * (q + 2 * ∑ r ∈ Finset.Ico 1 (k + 1), (q - 2 * r)) =
          2 * (2 * k + 1) * q - 4 * k * (k + 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_Ico_succ_top (by omega)]
        have ih := ihk (by omega)
        have hle1 : 4 * k * (k + 1) ≤ 2 * (2 * k + 1) * q := by nlinarith
        have hle2 : 2 * (k + 1) ≤ q := by omega
        have hle3 : 4 * (k + 1) * (k + 2) ≤ 2 * (2 * (k + 1) + 1) * q := by nlinarith
        zify [hle1, hle2, hle3] at ih ⊢
        linear_combination ih
    let k := (q + 1) / 2 - 1
    have htk : (q + 1) / 2 = k + 1 := by dsimp [k]; omega
    have hk_lt : 2 * k < q := by dsimp [k]; omega
    rw [htk, hsum_formula k hk_lt]
    have hqk : q = 2 * k + 1 ∨ q = 2 * k + 2 := by dsimp [k]; omega
    have hle : 4 * k * (k + 1) ≤ 2 * (2 * k + 1) * q := by nlinarith
    zify [hle]
    rcases hqk with h1 | h2
    · have h1Z : (q : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast h1
      rw [h1Z]; nlinarith
    · have h2Z : (q : ℤ) = 2 * (k : ℤ) + 2 := by exact_mod_cast h2
      rw [h2Z]; nlinarith
  have hJ_lower : ξ i + 2 * ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r) ≤ ∑ j ∈ J, ξ j := by
    calc ξ i + 2 * ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r)
        ≤ ξ i + ((∑ j ∈ L, ξ j) + (∑ j ∈ R, ξ j)) := by omega
      _ = ∑ j ∈ insert i (L ∪ R), ξ j := by
          rw [Finset.sum_insert hi_not_LR, Finset.sum_union hdisj_LR]
      _ ≤ ∑ j ∈ J, ξ j := Finset.sum_le_sum_of_subset hLR_sub
  have hmain_q := harith (ξ i) (by omega)
  dsimp only [t] at hJ_lower
  omega

/-! ### 4. Full Deterministic Lemma 2.6 of Mathieu-Schudy -/

lemma middle_third_card_bound {m : ℕ} (hm : 2 ≤ m) :
    m ≤ 4 * (Finset.Icc ((m + 2) / 3) ((2 * m) / 3)).card := by
  rw [Nat.card_Icc]
  omega

/-- **Deterministic Keystone Lemma (Mathieu-Schudy Lemma 2.6, with `β = 0`)**. -/
lemma exists_good_middle_split {m : ℕ} (hm : 2 ≤ m)
    {adj : Fin m → Fin m → Bool} (ht : IsTournament ⟨m, adj⟩)
    (hloc : ∀ (u : Fin m) (τ : Equiv.Perm (Fin m)),
      (∀ x y : Fin m, x ≠ u → y ≠ u → (τ x < τ y ↔ x < y)) →
      cost adj 1 ≤ cost adj τ)
    (π_star : Equiv.Perm (Fin m))
    (hfoot : (∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))) ≤ 4 * cost adj 1) :
    ∃ (k : ℕ) (π_good : Equiv.Perm (Fin m)),
      (m + 2) / 3 ≤ k ∧ k ≤ (2 * m) / 3 ∧
      (∀ u : Fin m, (π_good u).val < k ↔ u.val < k) ∧
      (cost adj π_good : ℝ) ≤ (cost adj π_star : ℝ) +
        (400 / (m : ℝ)) * (cost adj 1 : ℝ) * Real.sqrt (cost adj 1) := by
  let σ_loc : Fin m → ℤ := fun u => 4 * (u.val : ℤ) + 3
  let σ_star : Fin m → ℤ := fun u => 4 * ((π_star u).val : ℤ) + 2
  let crosses : Fin m → ℕ → Bool := fun u j =>
    decide ((σ_star u < 4 * (j : ℤ) ∧ 4 * (j : ℤ) < σ_loc u) ∨
            (σ_loc u < 4 * (j : ℤ) ∧ 4 * (j : ℤ) < σ_star u))
  have hcross_iff : ∀ (u : Fin m) (j : ℕ),
      crosses u j = true ↔
        ((π_star u).val < j ∧ j ≤ u.val) ∨ (u.val < j ∧ j ≤ (π_star u).val) := by
    intro u j
    dsimp [crosses, σ_loc, σ_star]
    rw [decide_eq_true_iff]
    omega
  let F : ℕ := ∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))
  let ξ : ℕ → ℕ := fun j => (Finset.univ.filter (fun u : Fin m => crosses u j = true)).card
  have hξ0 : ξ 0 = 0 := by
    dsimp [ξ]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; rw [hcross_iff]; omega
  have hξm : ξ m = 0 := by
    dsimp [ξ]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; rw [hcross_iff]
    have := u.isLt; have := (π_star u).isLt; omega
  have hξ_sum : ∑ j ∈ Finset.range m, ξ j = F := by
    have hξ_eq : ∀ j : ℕ, (ξ j : ℤ) =
        ∑ u : Fin m, if crosses u j = true then (1 : ℤ) else 0 := by
      intro j; simp [ξ, Finset.sum_boole]
    have hsumZ : (∑ j ∈ Finset.range m, (ξ j : ℤ)) = (F : ℤ) := by
      simp_rw [hξ_eq]
      rw [Finset.sum_comm]
      dsimp [F]
      simp only [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq_set : (Finset.range m).filter (fun j => crosses u j = true) =
          Finset.Ioc (min u.val (π_star u).val) (max u.val (π_star u).val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, hcross_iff, Finset.mem_Ioc]
        have := u.isLt; have := (π_star u).isLt
        omega
      rw [Finset.sum_boole, heq_set, Nat.card_Ioc]
      omega
    exact_mod_cast hsumZ
  have hξ_lip : ∀ j < m, (ξ j : ℤ) - ξ (j + 1) ≤ 2 ∧ (ξ (j + 1) : ℤ) - ξ j ≤ 2 := by
    intro j hj
    let A := Finset.univ.filter (fun u : Fin m => crosses u j = true)
    let B := Finset.univ.filter (fun u : Fin m => crosses u (j + 1) = true)
    let u₁ : Fin m := ⟨j, hj⟩
    let u₂ : Fin m := π_star.symm ⟨j, hj⟩
    have hAB : A \ B ⊆ {u₁, u₂} := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        hcross_iff, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      have hpu : (π_star u₂).val = j := by simp [u₂]
      by_cases h1 : u = u₁
      · left; exact h1
      · right
        apply π_star.injective
        ext
        have hu1_val : u.val ≠ j := fun h => h1 (Fin.ext h)
        rw [hpu]; omega
    have hBA : B \ A ⊆ {u₁, u₂} := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        hcross_iff, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      have hpu : (π_star u₂).val = j := by simp [u₂]
      by_cases h1 : u = u₁
      · left; exact h1
      · right
        apply π_star.injective
        ext
        have hu1_val : u.val ≠ j := fun h => h1 (Fin.ext h)
        rw [hpu]; omega
    have hcpair : ({u₁, u₂} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hdA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
    have hcardA : A.card = (A \ B).card + (A ∩ B).card := by
      rw [← Finset.card_union_of_disjoint hdA, Finset.sdiff_union_inter]
    have hdB : Disjoint (B \ A) (B ∩ A) := Finset.disjoint_sdiff_inter B A
    have hcardB : B.card = (B \ A).card + (A ∩ B).card := by
      rw [Finset.inter_comm, ← Finset.card_union_of_disjoint hdB, Finset.sdiff_union_inter]
    have hle1 : (A \ B).card ≤ 2 := le_trans (Finset.card_le_card hAB) hcpair
    have hle2 : (B \ A).card ≤ 2 := le_trans (Finset.card_le_card hBA) hcpair
    change (A.card : ℤ) - B.card ≤ 2 ∧ (B.card : ℤ) - A.card ≤ 2
    omega
  have hξ_sq : ∀ i ≤ m, (ξ i : ℝ) ≤ Real.sqrt (2 * (F : ℝ)) := by
    intro i hi
    have hsq_nat : (ξ i) ^ 2 ≤ 2 * F := by
      rw [← hξ_sum]
      exact level_set_sq_le_two_sum ξ hξ0 hξm hξ_lip i hi
    have hsq_real : ((ξ i : ℝ)) ^ 2 ≤ 2 * (F : ℝ) := by exact_mod_cast hsq_nat
    exact Real.le_sqrt_of_sq_le hsq_real
  let isCross : Fin m → Fin m → Bool := fun u v =>
    decide (
      max (min (σ_star u) (σ_loc u)) (min (σ_star v) (σ_loc v)) <
        min (max (σ_star u) (σ_loc u)) (max (σ_star v) (σ_loc v)) ∧
      ¬(min (σ_star u) (σ_loc u) ≤ min (σ_star v) (σ_loc v) ∧
        max (σ_star v) (σ_loc v) ≤ max (σ_star u) (σ_loc u)) ∧
      ¬(min (σ_star v) (σ_loc v) ≤ min (σ_star u) (σ_loc u) ∧
        max (σ_star u) (σ_loc u) ≤ max (σ_star v) (σ_loc v)))
  have hcdeg : ∀ u : Fin m,
      ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) ≤
        2 * Real.sqrt (2 * (F : ℝ)) := by
    intro u
    let j₁ : ℕ := u.val + 1
    let j₂ : ℕ := (π_star u).val
    have hsub : Finset.univ.filter (fun v : Fin m => isCross u v = true) ⊆
        Finset.univ.filter (fun v : Fin m => crosses v j₁ = true) ∪
        Finset.univ.filter (fun v : Fin m => crosses v j₂ = true) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCross, decide_eq_true_iff,
        Finset.mem_union, crosses, σ_loc, σ_star, j₁, j₂] at hv ⊢
      omega
    have hcard_le : (Finset.univ.filter (fun v : Fin m => isCross u v = true)).card ≤
        ξ j₁ + ξ j₂ :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1 : (ξ j₁ : ℝ) ≤ Real.sqrt (2 * (F : ℝ)) := hξ_sq j₁ (by have := u.isLt; omega)
    have h2 : (ξ j₂ : ℝ) ≤ Real.sqrt (2 * (F : ℝ)) := hξ_sq j₂ (by have := (π_star u).isLt; omega)
    have hcard_real : ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) ≤
        (ξ j₁ : ℝ) + (ξ j₂ : ℝ) := by exact_mod_cast hcard_le
    linarith
  let Kset := Finset.Icc ((m + 2) / 3) ((2 * m) / 3)
  have hK_card : m ≤ 4 * Kset.card := middle_third_card_bound hm
  have hK_ne : Kset.Nonempty := Finset.card_pos.mp (by omega)
  let σ_good : ℕ → Fin m → ℤ := fun k u =>
    if crosses u k = true then σ_loc u else σ_star u
  let costOrd : (Fin m → ℤ) → ℕ := fun σ =>
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)).card
  have hcost_loc : costOrd σ_loc = cost adj 1 := by
    dsimp [costOrd, cost, σ_loc]
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.one_apply, Fin.lt_def]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, by omega⟩
  have hcost_star : costOrd σ_star = cost adj π_star := by
    dsimp [costOrd, cost, σ_star]
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, by omega⟩
  let σ_move : Fin m → Fin m → ℤ := fun u v => if v = u then σ_star u else σ_loc v
  have hmove_opt : ∀ u : Fin m, costOrd σ_loc ≤ costOrd (σ_move u) := by
    intro u
    have hinj : Function.Injective (σ_move u) := by
      intro x y hxy
      dsimp [σ_move, σ_loc, σ_star] at hxy
      by_cases hx : x = u <;> by_cases hy : y = u
      · exact hx.trans hy.symm
      · simp only [hx, hy, ↓reduceIte] at hxy; omega
      · simp only [hx, hy, ↓reduceIte] at hxy; omega
      · simp only [hx, hy, ↓reduceIte] at hxy; exact Fin.ext (by omega)
    obtain ⟨τ, hord, hcost_τ⟩ := exists_perm_order_cost adj (σ_move u) hinj
    have hrel : ∀ x y : Fin m, x ≠ u → y ≠ u → (τ x < τ y ↔ x < y) := by
      intro x y hxu hyu
      rw [hord]
      dsimp [σ_move, σ_loc]
      rw [if_neg hxu, if_neg hyu, Fin.lt_def]
      omega
    rw [hcost_loc]
    dsimp only [costOrd]
    rw [← hcost_τ]
    exact hloc u τ hrel
  let Pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => e.1 < e.2)
  have hk_bound : ∀ k ∈ Kset,
      ((costOrd (σ_good k) : ℤ) - (costOrd σ_star : ℤ)) ≤
        4 * ((Pairs.filter (fun e =>
          isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℤ) := by
    intro k hk
    let T_k : ℤ := ∑ u : Fin m,
      if crosses u k = true then (costOrd σ_loc : ℤ) - (costOrd (σ_move u) : ℤ) else 0
    have hT_nonpos : T_k ≤ 0 := by
      refine Finset.sum_nonpos fun u _ => ?_
      split_ifs with hcr
      · have := hmove_opt u; omega
      · rfl
    let wPair (σ : Fin m → ℤ) (e : Fin m × Fin m) : ℤ :=
      (if adj e.1 e.2 = true ∧ σ e.2 < σ e.1 then 1 else 0) +
      (if adj e.2 e.1 = true ∧ σ e.1 < σ e.2 then 1 else 0)
    have hirrefl : ∀ u : Fin m, adj u u = false := ht.1
    have hT_pairs : T_k = ∑ e ∈ Pairs,
        ((if crosses e.1 k = true then wPair σ_loc e - wPair (σ_move e.1) e else 0) +
         (if crosses e.2 k = true then wPair σ_loc e - wPair (σ_move e.2) e else 0)) := by
      dsimp [T_k]
      have hdiff_u : ∀ u : Fin m,
          (costOrd σ_loc : ℤ) - (costOrd (σ_move u) : ℤ) =
            ∑ e ∈ Pairs,
              ((if e.1 = u then wPair σ_loc e - wPair (σ_move u) e else 0) +
               (if e.2 = u then wPair σ_loc e - wPair (σ_move u) e else 0)) := by
        intro u
        rw [costOrd_eq_sum_lt adj σ_loc hirrefl,
            costOrd_eq_sum_lt adj (σ_move u) hirrefl, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy => ?_
        have hlt : x < y := (Finset.mem_filter.mp hxy).2
        have hne : x ≠ y := ne_of_lt hlt
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · exact absurd (hxu.trans hyu.symm) hne
        · simp [hxu, hyu, wPair]
        · simp [hxu, hyu, wPair]
        · simp [hxu, hyu, wPair, σ_move]
      have hterm : ∀ u : Fin m,
          (if crosses u k = true then (costOrd σ_loc : ℤ) - (costOrd (σ_move u) : ℤ) else 0) =
            ∑ e ∈ Pairs,
              ((if e.1 = u ∧ crosses u k = true then wPair σ_loc e - wPair (σ_move u) e else 0) +
               (if e.2 = u ∧ crosses u k = true then wPair σ_loc e - wPair (σ_move u) e else 0)) := by
        intro u
        by_cases hcr : crosses u k = true
        · simp only [hcr, ↓reduceIte, and_true, hdiff_u u]
        · simp [hcr]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single e.1]
        · simp
        · intro u _ hue; simp [hue.symm]
        · intro h; exact absurd (Finset.mem_univ e.1) h
      · rw [Finset.sum_eq_single e.2]
        · simp
        · intro u _ hue; simp [hue.symm]
        · intro h; exact absurd (Finset.mem_univ e.2) h
    have hdiff_le : (costOrd (σ_good k) : ℤ) - (costOrd σ_star : ℤ) - T_k ≤
        ∑ e ∈ Pairs,
          if isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true) then 4 else 0 := by
      rw [costOrd_eq_sum_lt adj (σ_good k) hirrefl,
          costOrd_eq_sum_lt adj σ_star hirrefl, hT_pairs,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun ⟨u, v⟩ huv => ?_
      have hlt : u < v := (Finset.mem_filter.mp huv).2
      have hne : u ≠ v := ne_of_lt hlt
      have hpne : π_star u ≠ π_star v := π_star.injective.ne hne
      have hd1 : σ_star u ≠ σ_star v := by
        dsimp [σ_star]; intro h; exact hpne (Fin.ext (by omega))
      have hd2 : σ_star u ≠ σ_loc v := by dsimp [σ_star, σ_loc]; omega
      have hd3 : σ_loc u ≠ σ_star v := by dsimp [σ_star, σ_loc]; omega
      have hd4 : σ_loc u ≠ σ_loc v := by
        dsimp [σ_loc]; intro h; exact hne (Fin.ext (by omega))
      have hcu1 : σ_star u ≠ 4 * (k : ℤ) := by dsimp [σ_star]; omega
      have hcu2 : σ_loc u ≠ 4 * (k : ℤ) := by dsimp [σ_loc]; omega
      have hcv1 : σ_star v ≠ 4 * (k : ℤ) := by dsimp [σ_star]; omega
      have hcv2 : σ_loc v ≠ 4 * (k : ℤ) := by dsimp [σ_loc]; omega
      let f12 : ℤ := if adj u v = true then 1 else 0
      let f21 : ℤ := if adj v u = true then 1 else 0
      have hf12 : 0 ≤ f12 ∧ f12 ≤ 1 := by dsimp [f12]; split_ifs <;> omega
      have hf21 : 0 ≤ f21 ∧ f21 ≤ 1 := by dsimp [f21]; split_ifs <;> omega
      have hpdb := pair_delta_bound (σ_star u) (σ_loc u) (σ_star v) (σ_loc v) (4 * (k : ℤ))
        f12 f21 hf12 hf21 hd1 hd2 hd3 hd4 hcu1 hcu2 hcv1 hcv2
      have hw_eq : ∀ σ : Fin m → ℤ,
          wPair σ (u, v) = (if σ v < σ u then f12 else 0) + (if σ u < σ v then f21 else 0) := by
        intro σ
        dsimp [wPair, f12, f21]
        cases h12 : adj u v <;> cases h21 : adj v u <;> simp
      have hmove1 : wPair (σ_move u) (u, v) =
          (if σ_loc v < σ_star u then f12 else 0) + (if σ_star u < σ_loc v then f21 else 0) := by
        rw [hw_eq]; simp [σ_move, hne.symm]
      have hmove2 : wPair (σ_move v) (u, v) =
          (if σ_star v < σ_loc u then f12 else 0) + (if σ_loc u < σ_star v then f21 else 0) := by
        rw [hw_eq]; simp [σ_move, hne]
      change wPair (σ_good k) (u, v) - wPair σ_star (u, v) -
        ((if crosses u k = true then wPair σ_loc (u, v) - wPair (σ_move u) (u, v) else 0) +
         (if crosses v k = true then wPair σ_loc (u, v) - wPair (σ_move v) (u, v) else 0)) ≤
        if isCross u v = true ∧ (crosses u k = true ∨ crosses v k = true) then 4 else 0
      rw [hw_eq (σ_good k), hw_eq σ_star, hw_eq σ_loc, hmove1, hmove2, sub_add_eq_sub_sub]
      exact hpdb
    have hsum_boole :
        (∑ e ∈ Pairs,
          if isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true) then (4 : ℤ) else 0) =
        4 * ((Pairs.filter (fun e =>
          isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℤ) := by
      have h1 : ∀ P : Fin m × Fin m → Prop, [DecidablePred P] →
          (∑ e ∈ Pairs, if P e then (4 : ℤ) else 0) = 4 * ((Pairs.filter P).card : ℤ) := by
        intro P _
        have heq : (∑ e ∈ Pairs, if P e then (4 : ℤ) else 0) =
            ∑ e ∈ Pairs, (4 : ℤ) * (if P e then 1 else 0) := by
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
        rw [heq, ← Finset.mul_sum, Finset.sum_boole]
      exact h1 _
    omega
  have hsum_K :
      (∑ k ∈ Kset, ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ))) ≤
        (Kset.card : ℝ) * ((400 / (m : ℝ)) * (cost adj 1 : ℝ) * Real.sqrt (cost adj 1)) := by
    have hcount_u : ∀ u : Fin m,
        (Kset.filter (fun k => crosses u k = true)).card ≤ Int.natAbs ((u : ℤ) - (π_star u : ℤ)) := by
      intro u
      have hsub : Kset.filter (fun k => crosses u k = true) ⊆
          Finset.Ioc (min u.val (π_star u).val) (max u.val (π_star u).val) := by
        intro k hk
        simp only [Finset.mem_filter, hcross_iff, Finset.mem_Ioc] at hk ⊢
        omega
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at hc
      omega
    have hpair_sum_le :
        (∑ k ∈ Kset,
          ((Pairs.filter (fun e =>
            isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℝ)) ≤
        ∑ u : Fin m,
          ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
          ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) := by
      have hisCross_symm : ∀ u v : Fin m, isCross u v = isCross v u := by
        intro u v
        dsimp [isCross]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        omega
      have h_per_k : ∀ k : ℕ,
          (Pairs.filter (fun e =>
            isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card ≤
          ((Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card := by
        intro k
        let f : Fin m × Fin m → Fin m × Fin m := fun e =>
          if crosses e.1 k = true then e else (e.2, e.1)
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro ⟨u, v⟩ huv
          simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
          rcases huv with ⟨hlt, hcr_pair, hcr_or⟩
          cases h1 : crosses u k
          · rcases hcr_or with h1' | h2
            · rw [h1] at h1'; cases h1'
            · rw [hisCross_symm] at hcr_pair
              simp [f, h1, h2, hcr_pair]
          · simp [f, h1, hcr_pair]
        · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
          simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hlt₁ := h₁.1; have hlt₂ := h₂.1
          cases hc₁ : crosses u₁ k <;> cases hc₂ : crosses u₂ k <;>
            simp only [f, hc₁, hc₂, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
          · exact Prod.ext heq.2 heq.1
          · exfalso; rw [heq.1, heq.2] at hlt₁; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
          · exfalso; rw [heq.1, heq.2] at hlt₁; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
          · exact Prod.ext heq.1 heq.2
      have hcard_prod : ∀ k : ℕ,
          ((Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card =
          ∑ u : Fin m,
            (if crosses u k = true then
              (Finset.univ.filter (fun v : Fin m => isCross u v = true)).card else 0) := by
        intro k
        have h1 : (((Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card : ℤ) =
            ∑ u : Fin m, ∑ v : Fin m,
              if crosses u k = true ∧ isCross u v = true then (1 : ℤ) else 0 := by
          rw [← Finset.sum_boole]
          exact Fintype.sum_prod_type _
        have h2 : ∀ u : Fin m,
            (∑ v : Fin m, if crosses u k = true ∧ isCross u v = true then (1 : ℤ) else 0) =
              if crosses u k = true then
                ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℤ) else 0 := by
          intro u
          by_cases hcu : crosses u k = true
          · simp [hcu, Finset.sum_boole]
          · simp [hcu]
        simp_rw [h2] at h1
        exact_mod_cast h1
      calc (∑ k ∈ Kset,
            ((Pairs.filter (fun e =>
              isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℝ))
          ≤ ∑ k ∈ Kset,
              (((Finset.univ : Finset (Fin m × Fin m)).filter
                (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact_mod_cast h_per_k k
        _ = ∑ k ∈ Kset, ∑ u : Fin m,
              (if crosses u k = true then
                ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hcard_prod k]; push_cast; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
        _ = ∑ u : Fin m,
              ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
              ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hstep1 :
        (∑ k ∈ Kset, ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ))) ≤
        4 * ∑ k ∈ Kset,
          ((Pairs.filter (fun e =>
            isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkb := hk_bound k hk
      exact_mod_cast hkb
    have hstep2 :
        4 * (∑ u : Fin m,
          ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
          ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ)) ≤
        4 * ((F : ℝ) * (2 * Real.sqrt (2 * (F : ℝ)))) := by
      have hinner :
          (∑ u : Fin m,
            ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
            ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ)) ≤
          ∑ u : Fin m,
            (Int.natAbs ((u : ℤ) - (π_star u : ℤ)) : ℝ) * (2 * Real.sqrt (2 * (F : ℝ))) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have ha : ((Kset.filter (fun k => crosses u k = true)).card : ℝ) ≤
            (Int.natAbs ((u : ℤ) - (π_star u : ℤ)) : ℝ) := by exact_mod_cast hcount_u u
        exact mul_le_mul ha (hcdeg u) (Nat.cast_nonneg _) (by positivity)
      rw [← Finset.sum_mul] at hinner
      have hF_eq : (∑ u : Fin m, (Int.natAbs ((u : ℤ) - (π_star u : ℤ)) : ℝ)) = (F : ℝ) := by
        dsimp [F]; push_cast; rfl
      rw [hF_eq] at hinner
      linarith
    let c : ℝ := (cost adj 1 : ℝ)
    have hc_nn : 0 ≤ c := Nat.cast_nonneg _
    have hF_le_4c : (F : ℝ) ≤ 4 * c := by
      dsimp only [F, c]
      exact_mod_cast hfoot
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hK_real : (m : ℝ) ≤ 4 * (Kset.card : ℝ) := by exact_mod_cast hK_card
    have h_const_384 : 8 * (F : ℝ) * Real.sqrt (2 * (F : ℝ)) ≤ 100 * c * Real.sqrt c := by
      have hsqrt_le : Real.sqrt (2 * (F : ℝ)) ≤ Real.sqrt (8 * c) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsqrt8 : Real.sqrt (8 * c) ≤ 3 * Real.sqrt c := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
        have h8_le_9 : Real.sqrt 8 ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        exact mul_le_mul_of_nonneg_right h8_le_9 (Real.sqrt_nonneg c)
      have hF_nn : 0 ≤ (F : ℝ) := Nat.cast_nonneg _
      have hsq_nn : 0 ≤ Real.sqrt (2 * (F : ℝ)) := Real.sqrt_nonneg _
      nlinarith [Real.sqrt_nonneg c]
    have h100_le : 100 * c * Real.sqrt c ≤
        (Kset.card : ℝ) * ((400 / (m : ℝ)) * c * Real.sqrt c) := by
      have hprod_nn : 0 ≤ c * Real.sqrt c := mul_nonneg hc_nn (Real.sqrt_nonneg c)
      have hdiv : (100 : ℝ) ≤ (Kset.card : ℝ) * (400 / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        linarith
      nlinarith
    linarith
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image Kset (fun k => costOrd (σ_good k)) hK_ne
  have hk_le_avg :
      (Kset.card : ℝ) * ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ)) ≤
        ∑ j ∈ Kset, ((costOrd (σ_good j) : ℝ) - (costOrd σ_star : ℝ)) := by
    have hle_each : ∀ j ∈ Kset,
        (costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ) ≤
          (costOrd (σ_good j) : ℝ) - (costOrd σ_star : ℝ) := by
      intro j hj
      have : costOrd (σ_good k) ≤ costOrd (σ_good j) := hk_min j hj
      have h_r : (costOrd (σ_good k) : ℝ) ≤ (costOrd (σ_good j) : ℝ) := by exact_mod_cast this
      linarith
    have hconst : (∑ _j ∈ Kset, ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ))) =
        (Kset.card : ℝ) * ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_le_sum hle_each
  have hgood_bound :
      (costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ) ≤
        (400 / (m : ℝ)) * (cost adj 1 : ℝ) * Real.sqrt (cost adj 1) := by
    have hK_pos : (0 : ℝ) < (Kset.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hK_ne
    nlinarith
  have hgood_inj : Function.Injective (σ_good k) := by
    intro u v huv
    dsimp [σ_good, σ_loc, σ_star] at huv
    cases hu : crosses u k <;> cases hv : crosses v k <;>
      simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at huv
    · exact π_star.injective (Fin.ext (by omega))
    · omega
    · omega
    · exact Fin.ext (by omega)
  obtain ⟨π_good, hord_good, hcost_good⟩ := exists_perm_order_cost adj (σ_good k) hgood_inj
  rw [Finset.mem_Icc] at hk_mem
  refine ⟨k, π_good, hk_mem.1, hk_mem.2, ?_, ?_⟩
  · have hside : ∀ v : Fin m, σ_good k v < 4 * (k : ℤ) ↔ v.val < k := by
      intro v
      by_cases hcv : crosses v k = true
      · have hcv' := (hcross_iff v k).mp hcv
        dsimp [σ_good, σ_loc]; rw [if_pos hcv]; omega
      · have hcv_f : ¬ (((π_star v).val < k ∧ k ≤ v.val) ∨ (v.val < k ∧ k ≤ (π_star v).val)) :=
          mt (hcross_iff v k).mpr hcv
        dsimp [σ_good, σ_star]; rw [if_neg hcv]; omega
    have hrank_good : ∀ u : Fin m,
        (π_good u).val = (Finset.univ.filter (fun v : Fin m => σ_good k v < σ_good k u)).card := by
      intro u
      have hbij : (Finset.univ.filter (fun v : Fin m => π_good v < π_good u)).card =
          (Finset.univ.filter (fun i : Fin m => i < π_good u)).card := by
        refine Finset.card_bij (fun v _ => π_good v) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro v₁ _ v₂ _ h; exact π_good.injective h
        · intro i hi
          exact ⟨π_good.symm i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩,
            by simp⟩
      have hiio : (Finset.univ.filter (fun i : Fin m => i < π_good u)) = Finset.Iio (π_good u) := by
        ext i; simp
      have h1 : (π_good u).val = (Finset.univ.filter (fun v : Fin m => π_good v < π_good u)).card := by
        rw [hbij, hiio, Fin.card_Iio]
      rw [h1]
      congr 1; ext v; simp [hord_good]
    let Lset := Finset.univ.filter (fun v : Fin m => v.val < k)
    have hL_card : Lset.card = k := by
      have hk_le_m : k ≤ m := by omega
      refine Finset.card_bij (fun v hv => (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin k))
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ _ v₂ _ h => Fin.ext (Fin.mk.injEq _ _ _ _ |>.mp h))
        (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk_le_m⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩) |>.trans (Finset.card_fin k)
    intro u
    rw [hrank_good u]
    by_cases hu : u.val < k
    · have hu_lt : σ_good k u < 4 * (k : ℤ) := (hside u).mpr hu
      have hsub : Finset.univ.filter (fun v : Fin m => σ_good k v < σ_good k u) ⊆ Lset.erase u := by
        intro v hv
        rw [Finset.mem_filter] at hv
        refine Finset.mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ hv.2, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hside v).mp (lt_trans hv.2 hu_lt)⟩
      have hu_mem : u ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have hc1 := Finset.card_le_card hsub
      have hc2 : (Lset.erase u).card + 1 = Lset.card := Finset.card_erase_add_one hu_mem
      omega
    · have hu_ge : 4 * (k : ℤ) ≤ σ_good k u := not_lt.mp (mt (hside u).mp hu)
      have hsub : Lset ⊆ Finset.univ.filter (fun v : Fin m => σ_good k v < σ_good k u) := by
        intro v hv
        have hv_lt : σ_good k v < 4 * (k : ℤ) := (hside v).mpr (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hv_lt hu_ge⟩
      have hc1 := Finset.card_le_card hsub
      omega
  · rw [hcost_good]
    change (costOrd (σ_good k) : ℝ) ≤ _
    rw [← hcost_star]
    linarith

/-! ### 1. Mathieu-Schudy Lemma 4.2 & Lemma 4.1 via Pure `Real.sqrt` Algebra -/

lemma split_ratio_lower_bound {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : (1 : ℝ) / 3 ≤ y) (hy1 : y ≤ 2 / 3) :
    (4 : ℝ) / 3 ≤ x * Real.sqrt x / y + (1 - x) * Real.sqrt (1 - x) / (1 - y) := by
  let a : ℝ := Real.sqrt x
  let b : ℝ := Real.sqrt (1 - x)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg x
  have hb0 : 0 ≤ b := Real.sqrt_nonneg (1 - x)
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx0
  have hb2 : b ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hab2 : a ^ 2 + b ^ 2 = 1 := by linarith
  have hy_pos : 0 < y := by linarith
  have h1y_pos : 0 < 1 - y := by linarith
  have hprod_pos : 0 < y * (1 - y) := mul_pos hy_pos h1y_pos
  have ha3 : x * Real.sqrt x = a ^ 3 :=
    calc x * Real.sqrt x = a ^ 2 * a := by rw [ha2]
      _ = a ^ 3 := by ring
  have hb3 : (1 - x) * Real.sqrt (1 - x) = b ^ 3 :=
    calc (1 - x) * Real.sqrt (1 - x) = b ^ 2 * b := by rw [hb2]
      _ = b ^ 3 := by ring
  rw [ha3, hb3]
  have h_ay_le : a * y + b * (1 - y) ≤ 3 / 4 := by
    have hsq_id : (a * y + b * (1 - y)) ^ 2 + (a * (1 - y) - b * y) ^ 2 =
        (a ^ 2 + b ^ 2) * (y ^ 2 + (1 - y) ^ 2) := by ring
    have hy_quad : y ^ 2 + (1 - y) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
    have hsq_le : (a * y + b * (1 - y)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      have hnn : 0 ≤ (a * (1 - y) - b * y) ^ 2 := sq_nonneg _
      nlinarith
    have hnn_lhs : 0 ≤ a * y + b * (1 - y) := by positivity
    nlinarith
  let S : ℝ := a ^ 3 / y + b ^ 3 / (1 - y)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hcs_prod : 1 ≤ S * (a * y + b * (1 - y)) := by
    have hS_clear : S * (y * (1 - y)) = a ^ 3 * (1 - y) + b ^ 3 * y := by
      dsimp [S]
      field_simp [ne_of_gt hy_pos, ne_of_gt h1y_pos]
    have hid2 : (a ^ 3 * (1 - y) + b ^ 3 * y) * (a * y + b * (1 - y)) -
        y * (1 - y) * (a ^ 2 + b ^ 2) ^ 2 =
        a * b * (a * (1 - y) - b * y) ^ 2 := by ring
    have hrhs_nn : 0 ≤ a * b * (a * (1 - y) - b * y) ^ 2 := by positivity
    rw [hab2, one_pow, mul_one] at hid2
    have hmul : y * (1 - y) ≤ (S * (y * (1 - y))) * (a * y + b * (1 - y)) := by
      rw [hS_clear]
      linarith
    nlinarith
  change (4 : ℝ) / 3 ≤ S
  nlinarith

lemma upward_potential_step {m k : ℕ} {η c_S c_L c_R : ℝ}
    (hm : 2 ≤ m) (hk1 : (m + 2) / 3 ≤ k) (hk2 : k ≤ (2 * m) / 3)
    (hη : 0 < η) (hcL : 0 ≤ c_L) (hcR : 0 ≤ c_R) (hc_sum : c_L + c_R ≤ c_S)
    (hcS_sparse : c_S ≤ (η ^ 2 / (350 * 400 ^ 2)) * (m : ℝ) ^ 2) :
    let r : ℕ := m - k
    ((7 / 8) * η * c_L - (1200 / (k : ℝ)) * c_L * Real.sqrt c_L) +
      ((7 / 8) * η * c_R - (1200 / (r : ℝ)) * c_R * Real.sqrt c_R) +
      (400 / (m : ℝ)) * c_S * Real.sqrt c_S ≤
      (7 / 8) * η * c_S - (1200 / (m : ℝ)) * c_S * Real.sqrt c_S := by
  intro r
  have hk_bounds : 1 ≤ k ∧ k < m ∧ 3 * k ≥ m ∧ 3 * k ≤ 2 * m := by omega
  have hr_bounds : 1 ≤ r ∧ 3 * r ≥ m ∧ k + r = m := by dsimp [r]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_bounds.1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_bounds.1
  by_cases hcS0 : c_S ≤ 0
  · have hcS_eq : c_S = 0 := le_antisymm hcS0 (by linarith)
    have hcL_eq : c_L = 0 := le_antisymm (by linarith) hcL
    have hcR_eq : c_R = 0 := le_antisymm (by linarith) hcR
    simp [hcS_eq, hcL_eq, hcR_eq]
  have hcS_pos : 0 < c_S := lt_of_not_ge hcS0
  let x₂ : ℝ := c_S - c_L
  have hx₂_ge_cR : c_R ≤ x₂ := by dsimp [x₂]; linarith
  have hx₂_le_cS : x₂ ≤ c_S := by dsimp [x₂]; linarith
  have hx₂_nn : 0 ≤ x₂ := le_trans hcR hx₂_ge_cR
  let u : ℝ := Real.sqrt c_R
  let v : ℝ := Real.sqrt x₂
  let s : ℝ := Real.sqrt c_S
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_ge_u : u ≤ v := Real.sqrt_le_sqrt hx₂_ge_cR
  have hs_ge_v : v ≤ s := Real.sqrt_le_sqrt hx₂_le_cS
  have hu2 : u ^ 2 = c_R := Real.sq_sqrt hcR
  have hv2 : v ^ 2 = x₂ := Real.sq_sqrt hx₂_nn
  have hs2 : s ^ 2 = c_S := Real.sq_sqrt (le_of_lt hcS_pos)
  have hdiff_cubic : x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R ≤
      (3 / 2) * s * (c_S - c_L - c_R) := by
    have hv3 : x₂ * Real.sqrt x₂ = v ^ 3 :=
      calc x₂ * Real.sqrt x₂ = v ^ 2 * v := by rw [hv2]
        _ = v ^ 3 := by ring
    have hu3 : c_R * Real.sqrt c_R = u ^ 3 :=
      calc c_R * Real.sqrt c_R = u ^ 2 * u := by rw [hu2]
        _ = u ^ 3 := by ring
    have hv2u2 : c_S - c_L - c_R = v ^ 2 - u ^ 2 := by rw [hv2, hu2]
    rw [hv3, hu3, hv2u2]
    have hid : (3 / 2) * s * (v ^ 2 - u ^ 2) - (v ^ 3 - u ^ 3) =
        (v - u) * (v * (s - v) + (1 / 2) * v * (s - u) + (1 / 2) * u * (s - v) + u * (s - u)) := by
      ring
    have hfac1 : 0 ≤ v - u := by linarith
    have hfac2 : 0 ≤ v * (s - v) + (1 / 2) * v * (s - u) + (1 / 2) * u * (s - v) + u * (s - u) := by
      have : u ≤ s := le_trans hv_ge_u hs_ge_v
      have : 0 ≤ v := le_trans hu_nn hv_ge_u
      nlinarith
    nlinarith
  have hs_bound : s ≤ (η / (18 * 400)) * (m : ℝ) := by
    have h324 : (18 * 400 : ℝ) ^ 2 ≤ 350 * 400 ^ 2 := by norm_num
    have hκ_le : η ^ 2 / (350 * 400 ^ 2) ≤ (η / (18 * 400)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) h324
    have hsq : s ^ 2 ≤ ((η / (18 * 400)) * (m : ℝ)) ^ 2 := by
      rw [hs2, mul_pow]
      exact le_trans hcS_sparse (mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _))
    have hrhs_nn : 0 ≤ (η / (18 * 400)) * (m : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg c_S]
  have hr_ge_third : (m : ℝ) / 3 ≤ (r : ℝ) := by
    have h3r : (m : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hr_bounds.2.1
    linarith
  have h400_diff :
      (400 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (400 / (r : ℝ)) * c_R * Real.sqrt c_R ≤
        (1 / 4) * η * (c_S - c_L - c_R) := by
    have hrem_nn : 0 ≤ c_S - c_L - c_R := by linarith
    have h1 : x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R ≤
        (3 / 2) * ((η / (18 * 400)) * (m : ℝ)) * (c_S - c_L - c_R) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs_bound (by norm_num : (0 : ℝ) ≤ 3 / 2)) hrem_nn
      linarith
    have h2 : 400 * (x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R) ≤
        (1 / 4) * η * (c_S - c_L - c_R) * (r : ℝ) := by
      have h3 : 400 * ((3 / 2) * ((η / (18 * 400)) * (m : ℝ)) * (c_S - c_L - c_R)) =
          (1 / 4) * η * (c_S - c_L - c_R) * ((m : ℝ) / 3) := by ring
      have h4 : (1 / 4) * η * (c_S - c_L - c_R) * ((m : ℝ) / 3) ≤
          (1 / 4) * η * (c_S - c_L - c_R) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hr_ge_third (by positivity)
      linarith
    have hdiv_eq :
        (400 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (400 / (r : ℝ)) * c_R * Real.sqrt c_R =
          400 * (x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R) / (r : ℝ) := by ring
    rw [hdiv_eq]
    exact (div_le_iff₀ hr_pos).mpr h2
  let x : ℝ := c_L / c_S
  let y : ℝ := (k : ℝ) / (m : ℝ)
  have hx0 : 0 ≤ x := div_nonneg hcL (le_of_lt hcS_pos)
  have hx1 : x ≤ 1 := (div_le_one hcS_pos).mpr (by linarith)
  have hy0 : (1 : ℝ) / 3 ≤ y := by
    dsimp [y]; rw [le_div_iff₀ hm_pos]
    have : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk_bounds.2.2.1
    linarith
  have hy1 : y ≤ 2 / 3 := by
    dsimp [y]; rw [div_le_iff₀ hm_pos]
    have : 3 * (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk_bounds.2.2.2
    linarith
  have hl42 := split_ratio_lower_bound hx0 hx1 hy0 hy1
  have h1x : 1 - x = x₂ / c_S := by
    dsimp [x, x₂]; field_simp [ne_of_gt hcS_pos]
  have h1y : 1 - y = (r : ℝ) / (m : ℝ) := by
    have hkr : (k : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hr_bounds.2.2
    dsimp [y]; field_simp [ne_of_gt hm_pos]; linarith
  have htermL : (x * Real.sqrt x / y) * (c_S * Real.sqrt c_S / (m : ℝ)) =
      c_L * Real.sqrt c_L / (k : ℝ) := by
    dsimp [x, y]
    rw [Real.sqrt_div hcL]
    have hs_pos : 0 < Real.sqrt c_S := Real.sqrt_pos.mpr hcS_pos
    field_simp [ne_of_gt hcS_pos, ne_of_gt hs_pos, ne_of_gt hm_pos, ne_of_gt hk_pos]
  have htermR : ((1 - x) * Real.sqrt (1 - x) / (1 - y)) * (c_S * Real.sqrt c_S / (m : ℝ)) =
      x₂ * Real.sqrt x₂ / (r : ℝ) := by
    rw [h1x, h1y, Real.sqrt_div hx₂_nn]
    have hs_pos : 0 < Real.sqrt c_S := Real.sqrt_pos.mpr hcS_pos
    field_simp [ne_of_gt hcS_pos, ne_of_gt hs_pos, ne_of_gt hm_pos, ne_of_gt hr_pos]
  have hscale :
      (4 / 3 : ℝ) * (c_S * Real.sqrt c_S / (m : ℝ)) ≤
        c_L * Real.sqrt c_L / (k : ℝ) + x₂ * Real.sqrt x₂ / (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hl42
      (div_nonneg (mul_nonneg (le_of_lt hcS_pos) (Real.sqrt_nonneg c_S)) (le_of_lt hm_pos))
    rw [add_mul, htermL, htermR] at hmul
    exact hmul
  have h1600 :
      (1600 / (m : ℝ)) * c_S * Real.sqrt c_S ≤
        (1200 / (k : ℝ)) * c_L * Real.sqrt c_L + (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ := by
    have hmul := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 1200)
    have hlhs : 1200 * ((4 / 3 : ℝ) * (c_S * Real.sqrt c_S / (m : ℝ))) =
        (1600 / (m : ℝ)) * c_S * Real.sqrt c_S := by ring
    have hrhs : 1200 * (c_L * Real.sqrt c_L / (k : ℝ) + x₂ * Real.sqrt x₂ / (r : ℝ)) =
        (1200 / (k : ℝ)) * c_L * Real.sqrt c_L + (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ := by ring
    linarith
  have h1200_diff :
      (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (1200 / (r : ℝ)) * c_R * Real.sqrt c_R ≤
        (3 / 4) * η * (c_S - c_L - c_R) := by
    have hmul3 := mul_le_mul_of_nonneg_left h400_diff (by norm_num : (0 : ℝ) ≤ 3)
    have hl : 3 * ((400 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (400 / (r : ℝ)) * c_R * Real.sqrt c_R) =
        (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (1200 / (r : ℝ)) * c_R * Real.sqrt c_R := by ring
    have hr' : 3 * ((1 / 4) * η * (c_S - c_L - c_R)) = (3 / 4) * η * (c_S - c_L - c_R) := by ring
    linarith
  have hrem_nn : 0 ≤ c_S - c_L - c_R := by linarith
  have hη_rem : (3 / 4) * η * (c_S - c_L - c_R) ≤ (7 / 8) * η * (c_S - c_L - c_R) :=
    mul_le_mul_of_nonneg_right (by linarith) hrem_nn
  have hη_split : (7 / 8) * η * c_L + (7 / 8) * η * c_R + (7 / 8) * η * (c_S - c_L - c_R) =
      (7 / 8) * η * c_S := by ring
  have h1600_eq : (1600 / (m : ℝ)) * c_S * Real.sqrt c_S =
      (1200 / (m : ℝ)) * c_S * Real.sqrt c_S + (400 / (m : ℝ)) * c_S * Real.sqrt c_S := by ring
  linarith

lemma upward_potential_leaf {m : ℕ} {η c : ℝ}
    (hm : 1 ≤ m) (hη : 0 < η) (hc : 0 ≤ c)
    (hc_bound : c ≤ 9 * (η ^ 2 / (350 * 400 ^ 2)) * (m : ℝ) ^ 2) :
    (1 / 4) * η * c ≤ (7 / 8) * η * c - (1200 / (m : ℝ)) * c * Real.sqrt c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_c : Real.sqrt c ≤ 3 * (η / (18 * 400)) * (m : ℝ) := by
    have h324 : (18 * 400 : ℝ) ^ 2 ≤ 350 * 400 ^ 2 := by norm_num
    have hκ_le : η ^ 2 / (350 * 400 ^ 2) ≤ (η / (18 * 400)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) h324
    have hsq : c ≤ (3 * (η / (18 * 400)) * (m : ℝ)) ^ 2 := by
      have h9 : 9 * (η / (18 * 400)) ^ 2 * (m : ℝ) ^ 2 =
          (3 * (η / (18 * 400)) * (m : ℝ)) ^ 2 := by ring
      rw [← h9]
      exact le_trans hc_bound
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_le (by norm_num)) (sq_nonneg _))
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have h1200 : (1200 / (m : ℝ)) * c * Real.sqrt c ≤ (1 / 2) * η * c := by
    have h1 : (1200 / (m : ℝ)) * c * (3 * (η / (18 * 400)) * (m : ℝ)) = (1 / 2) * η * c := by
      field_simp [ne_of_gt hm_pos]; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hsqrt_c (by positivity)
  have hquarter_le : (1 / 4) * (η * c) ≤ (7 / 8) * (η * c) - (1 / 2) * (η * c) := by
    have : 0 ≤ η * c := by positivity
    linarith
  linarith

/-! ### 2. Exact `encodeInput` Length Lower Bound -/

lemma encodeNatural_length_pos (k : ℕ) : 1 ≤ (encodeNatural k).length := by
  simp [encodeNatural]

lemma encodeInput_length_ge (ε : Tolerance) (input : Input) :
    input.1 ^ 2 + 3 ≤ (encodeInput ε input).length := by
  unfold encodeInput
  simp only [List.length_append]
  have h1 := encodeNatural_length_pos ε.val.num.natAbs
  have h2 := encodeNatural_length_pos ε.val.den
  have h3 := encodeNatural_length_pos input.1
  have hflat :
      (List.ofFn fun v : Fin input.1 =>
        List.ofFn fun w : Fin input.1 => Computability.Γ'.bit (input.2 v w)).flatten.length =
      input.1 ^ 2 := by
    rw [List.length_flatten, List.map_ofFn]
    have hfn : (Function.comp List.length fun v : Fin input.1 =>
        List.ofFn fun w : Fin input.1 => Computability.Γ'.bit (input.2 v w)) =
        fun _ : Fin input.1 => input.1 := by
      ext v; simp
    rw [hfn, List.sum_ofFn, Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]
  omega

/-! ### 5. Complete Deterministic Interval-DP Approximation Theorem (Sections 4 & 6) -/

lemma cost_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) (adj : Fin m → Fin m → Bool)
    (σ : Equiv.Perm (Fin m)) : cost adj σ = 0 := by
  unfold cost
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨u, v⟩ _
  simp only [not_and]
  intro _ hlt
  have hu := (σ u).isLt
  have hv := (σ v).isLt
  have hlt_val : (σ v).val < (σ u).val := hlt
  omega

/-- **Complete Deterministic Interval-DP Approximation Theorem (Mathieu-Schudy Sections 4 & 6)**:
For any tournament `A` on `Fin n` whose identity permutation `1` is single-vertex-move locally
optimal, any family `dp` satisfying the Figure 6 dense-leaf and middle-third split recurrence
achieves `cost A (dp 0 n _) ≤ cost A opt + (ε / 5) * cost A 1` for every `opt`. -/
lemma interval_dp_approx_bound {n : ℕ} {A : Fin n → Fin n → Bool}
    (htA : IsTournament ⟨n, A⟩)
    (hlocA : ∀ (u : Fin n) (π' : Equiv.Perm (Fin n)),
      (∀ x y : Fin n, x ≠ u → y ≠ u → (π' x < π' y ↔ x < y)) →
      cost A 1 ≤ cost A π')
    (ε : Tolerance)
    (dp : ∀ (a m : ℕ), a + m ≤ n → Equiv.Perm (Fin m))
    (hdense : ∀ (a m : ℕ) (ha : a + m ≤ n),
      let sub : Fin m → Fin m → Bool :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      let η : ℚ := ε.val / 5
      let κ : ℚ := η ^ 2 / (350 * 400 ^ 2)
      let δ : ℚ := (η / 4) * κ
      κ * (m : ℚ) ^ 2 ≤ (cost sub 1 : ℚ) →
      ∀ opt_S : Equiv.Perm (Fin m),
        (cost sub (dp a m ha) : ℚ) ≤ (cost sub opt_S : ℚ) + δ * (m : ℚ) ^ 2)
    (hsplit : ∀ (a m : ℕ) (ha : a + m ≤ n),
      let sub : Fin m → Fin m → Bool :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      let η : ℚ := ε.val / 5
      let κ : ℚ := η ^ 2 / (350 * 400 ^ 2)
      (hm2 : 2 ≤ m) → (cost sub 1 : ℚ) < κ * (m : ℚ) ^ 2 →
      ∀ (k : ℕ), (m + 2) / 3 ≤ k → (hk2 : k ≤ (2 * m) / 3) →
        ∀ τ_cat : Equiv.Perm (Fin m),
          (∀ (i : Fin m) (hi : i.val < k),
            (τ_cat i).val = (dp a k (by omega) ⟨i.val, hi⟩).val) →
          (∀ (i : Fin m) (hik : k ≤ i.val),
            (τ_cat i).val = k +
              (dp (a + k) (m - k) (by omega) ⟨i.val - k, by omega⟩).val) →
          cost sub (dp a m ha) ≤ cost sub τ_cat)
    (opt : Equiv.Perm (Fin n)) :
    (cost A (dp 0 n (Nat.zero_add n).le) : ℝ) ≤
      (cost A opt : ℝ) + ((ε.val / 5 : ℚ) : ℝ) * (cost A 1 : ℝ) := by
  let ηQ : ℚ := ε.val / 5
  let κQ : ℚ := ηQ ^ 2 / (350 * 400 ^ 2)
  let δQ : ℚ := (ηQ / 4) * κQ
  let η : ℝ := (ηQ : ℝ)
  let κ : ℝ := (κQ : ℝ)
  have hε_pos : (0 : ℚ) < ε.val := ε.property
  have hηQ_pos : 0 < ηQ := by dsimp [ηQ]; positivity
  have hη_pos : 0 < η := by dsimp [η]; exact_mod_cast hηQ_pos
  have hκ_eq : κ = η ^ 2 / (350 * 400 ^ 2) := by
    dsimp [κ, κQ, η]; push_cast; norm_num
  have hroot_sub : (fun i j : Fin n =>
      A ⟨0 + i.val, by omega⟩ ⟨0 + j.val, by omega⟩) = A := by
    ext i j
    have hi : (⟨0 + i.val, by omega⟩ : Fin n) = i := by ext; simp
    have hj : (⟨0 + j.val, by omega⟩ : Fin n) = j := by ext; simp
    rw [hi, hj]
  by_cases hn1 : n ≤ 1
  · rw [cost_eq_zero_of_le_one hn1, cost_eq_zero_of_le_one hn1, cost_eq_zero_of_le_one hn1]
    simp
  have hn2 : 2 ≤ n := by omega
  by_cases hroot_dense : κQ * (n : ℚ) ^ 2 ≤ (cost A 1 : ℚ)
  · have hd0 := hdense 0 n (Nat.zero_add n).le
    dsimp only at hd0
    rw [hroot_sub] at hd0
    have hq : (cost A (dp 0 n (Nat.zero_add n).le) : ℚ) ≤
        (cost A opt : ℚ) + δQ * (n : ℚ) ^ 2 := hd0 hroot_dense opt
    have hq' : (cost A (dp 0 n (Nat.zero_add n).le) : ℚ) ≤
        (cost A opt : ℚ) + ηQ * (cost A 1 : ℚ) := by
      have h1 : δQ * (n : ℚ) ^ 2 = (ηQ / 4) * (κQ * (n : ℚ) ^ 2) := by dsimp [δQ]; ring
      have h2 : (ηQ / 4) * (κQ * (n : ℚ) ^ 2) ≤ (ηQ / 4) * (cost A 1 : ℚ) :=
        mul_le_mul_of_nonneg_left hroot_dense (by positivity)
      have h3 : (ηQ / 4) * (cost A 1 : ℚ) ≤ ηQ * (cost A 1 : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have hr : (cost A (dp 0 n (Nat.zero_add n).le) : ℝ) ≤
        (((cost A opt : ℚ) + ηQ * (cost A 1 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hq'
    push_cast at hr
    exact hr
  have hstrong : ∀ m : ℕ, 1 ≤ m → ∀ a : ℕ, ∀ ha : a + m ≤ n,
      let sub : Fin m → Fin m → Bool :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      (cost sub 1 : ℝ) ≤ 9 * κ * (m : ℝ) ^ 2 →
      ∀ opt_S : Equiv.Perm (Fin m),
        (cost sub (dp a m ha) : ℝ) - (cost sub opt_S : ℝ) ≤
          (7 / 8) * η * (cost sub 1 : ℝ) -
            (1200 / (m : ℝ)) * (cost sub 1 : ℝ) * Real.sqrt (cost sub 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 a ha sub hc_inv opt_S
      by_cases hm_eq1 : m ≤ 1
      · rw [cost_eq_zero_of_le_one hm_eq1, cost_eq_zero_of_le_one hm_eq1,
            cost_eq_zero_of_le_one hm_eq1]
        simp
      have hm2 : 2 ≤ m := by omega
      by_cases h_is_dense : κQ * (m : ℚ) ^ 2 ≤ (cost sub 1 : ℚ)
      · have hd_q : (cost sub (dp a m ha) : ℚ) ≤
            (cost sub opt_S : ℚ) + δQ * (m : ℚ) ^ 2 := hdense a m ha h_is_dense opt_S
        have hd_q' : (cost sub (dp a m ha) : ℚ) - (cost sub opt_S : ℚ) ≤
            (1 / 4) * ηQ * (cost sub 1 : ℚ) := by
          have h1 : δQ * (m : ℚ) ^ 2 = (1 / 4) * ηQ * (κQ * (m : ℚ) ^ 2) := by
            dsimp [δQ]; ring
          have h2 : (1 / 4) * ηQ * (κQ * (m : ℚ) ^ 2) ≤ (1 / 4) * ηQ * (cost sub 1 : ℚ) :=
            mul_le_mul_of_nonneg_left h_is_dense (by positivity)
          linarith
        have hd_r : (cost sub (dp a m ha) : ℝ) - (cost sub opt_S : ℝ) ≤
            (1 / 4) * η * (cost sub 1 : ℝ) := by
          have hcast : (((cost sub (dp a m ha) : ℚ) - (cost sub opt_S : ℚ) : ℚ) : ℝ) ≤
              (((1 / 4) * ηQ * (cost sub 1 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hd_q'
          push_cast at hcast
          exact hcast
        have hleaf := upward_potential_leaf hm1 hη_pos (Nat.cast_nonneg (cost sub 1))
          (by rwa [← hκ_eq])
        linarith
      · have hsparse_q : (cost sub 1 : ℚ) < κQ * (m : ℚ) ^ 2 := lt_of_not_ge h_is_dense
        have hsparse_r : (cost sub 1 : ℝ) ≤ κ * (m : ℝ) ^ 2 := by
          have hle_q : (cost sub 1 : ℚ) ≤ κQ * (m : ℚ) ^ 2 := le_of_lt hsparse_q
          have hcast : ((cost sub 1 : ℚ) : ℝ) ≤ ((κQ * (m : ℚ) ^ 2 : ℚ) : ℝ) := by
            exact_mod_cast hle_q
          simpa [κ] using hcast
        let emb : Fin m ↪ Fin n :=
          ⟨fun i => ⟨a + i.val, by omega⟩, fun i j h => by
            simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
        have htsub : IsTournament ⟨m, sub⟩ := isTournament_sub htA emb
        have hloc_sub := interval_local_opt ha A hlocA
        obtain ⟨π_star, _, hstar_min⟩ :=
          Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin m)))
            (cost sub) Finset.univ_nonempty
        have hstar_le_opt : cost sub π_star ≤ cost sub opt_S :=
          hstar_min opt_S (Finset.mem_univ _)
        have hstar_le_one : cost sub π_star ≤ cost sub 1 :=
          hstar_min 1 (Finset.mem_univ _)
        have hfoot : (∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))) ≤ 4 * cost sub 1 := by
          have hf1 := footrule_le_two_kendallTau (1 : Equiv.Perm (Fin m)) π_star
          have hf2 := kendallTau_le_cost_add_cost htsub 1 π_star
          have hf1' : (∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))) ≤
              2 * ((Finset.univ : Finset (Fin m × Fin m)).filter
                (fun e => (1 : Equiv.Perm (Fin m)) e.1 < (1 : Equiv.Perm (Fin m)) e.2 ∧
                  π_star e.2 < π_star e.1)).card := hf1
          omega
        obtain ⟨k, π_good, hk1, hk2, hresp, hgood_cost⟩ :=
          exists_good_middle_split hm2 htsub hloc_sub π_star hfoot
        have hk_le_m : k ≤ m := by omega
        have hk_bounds : 1 ≤ k ∧ k < m ∧ 1 ≤ m - k ∧ m - k < m ∧
            m ≤ 3 * k ∧ m ≤ 3 * (m - k) := by omega
        obtain ⟨π_L, π_R, hgoodL, hgoodR⟩ := exists_split_of_respects hk_le_m π_good hresp
        let τ_L := dp a k (by omega)
        let τ_R := dp (a + k) (m - k) (by omega)
        obtain ⟨τ_cat, hcatL, hcatR⟩ := exists_concatPerm hk_le_m τ_L τ_R
        have hdp_le_cat : cost sub (dp a m ha) ≤ cost sub τ_cat :=
          hsplit a m ha hm2 hsparse_q k hk1 hk2 τ_cat hcatL hcatR
        let sub_L : Fin k → Fin k → Bool :=
          fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
        let sub_R : Fin (m - k) → Fin (m - k) → Bool :=
          fun i j => A ⟨(a + k) + i.val, by omega⟩ ⟨(a + k) + j.val, by omega⟩
        have hsubL_eq :
            (fun i j : Fin k => sub ⟨i.val, lt_of_lt_of_le i.isLt hk_le_m⟩
              ⟨j.val, lt_of_lt_of_le j.isLt hk_le_m⟩) = sub_L := rfl
        have hsubR_eq :
            (fun i j : Fin (m - k) => sub ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) = sub_R := by
          ext i j
          dsimp [sub, sub_R]
          have hi : (⟨a + (k + i.val), by omega⟩ : Fin n) = ⟨(a + k) + i.val, by omega⟩ := by
            ext; dsimp; omega
          have hj : (⟨a + (k + j.val), by omega⟩ : Fin n) = ⟨(a + k) + j.val, by omega⟩ := by
            ext; dsimp; omega
          rw [hi, hj]
        have hcost_good_eq := cost_concat_eq hk_le_m sub π_L π_R π_good hgoodL hgoodR
        have hcost_cat_eq := cost_concat_eq hk_le_m sub τ_L τ_R τ_cat hcatL hcatR
        have hcost_one_eq := cost_one_split_eq hk_le_m sub
        rw [hsubL_eq, hsubR_eq] at hcost_good_eq hcost_cat_eq hcost_one_eq
        have hdiff_dp :
            (cost sub (dp a m ha) : ℝ) - (cost sub π_good : ℝ) ≤
              ((cost sub_L τ_L : ℝ) - (cost sub_L π_L : ℝ)) +
              ((cost sub_R τ_R : ℝ) - (cost sub_R π_R : ℝ)) := by
          have hnat : cost sub (dp a m ha) + (cost sub_L π_L + cost sub_R π_R) ≤
              cost sub π_good + (cost sub_L τ_L + cost sub_R τ_R) := by
            omega
          have hreal : ((cost sub (dp a m ha) + (cost sub_L π_L + cost sub_R π_R) : ℕ) : ℝ) ≤
              ((cost sub π_good + (cost sub_L τ_L + cost sub_R τ_R) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hreal
          linarith
        have hc_sum_nat : cost sub_L 1 + cost sub_R 1 ≤ cost sub 1 := by omega
        have hcL_inv : (cost sub_L 1 : ℝ) ≤ 9 * κ * (k : ℝ) ^ 2 := by
          have hcL_le : (cost sub_L 1 : ℝ) ≤ (cost sub 1 : ℝ) := by
            exact_mod_cast le_trans (Nat.le_add_right _ _) hc_sum_nat
          have hm_3k : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk_bounds.2.2.2.2.1
          have hsq : (m : ℝ) ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
          have hκ_nn : 0 ≤ κ := by rw [hκ_eq]; positivity
          have h1 : κ * (m : ℝ) ^ 2 ≤ 9 * κ * (k : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq hκ_nn
            linarith
          linarith
        have hcR_inv : (cost sub_R 1 : ℝ) ≤ 9 * κ * ((m - k : ℕ) : ℝ) ^ 2 := by
          have hcR_le : (cost sub_R 1 : ℝ) ≤ (cost sub 1 : ℝ) := by
            exact_mod_cast le_trans (Nat.le_add_left _ _) hc_sum_nat
          have hm_3r : (m : ℝ) ≤ 3 * ((m - k : ℕ) : ℝ) := by exact_mod_cast hk_bounds.2.2.2.2.2
          have hsq : (m : ℝ) ^ 2 ≤ 9 * ((m - k : ℕ) : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
          have hκ_nn : 0 ≤ κ := by rw [hκ_eq]; positivity
          have h1 : κ * (m : ℝ) ^ 2 ≤ 9 * κ * ((m - k : ℕ) : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq hκ_nn
            linarith
          linarith
        have ihL : (cost sub_L τ_L : ℝ) - (cost sub_L π_L : ℝ) ≤
            (7 / 8) * η * (cost sub_L 1 : ℝ) -
              (1200 / (k : ℝ)) * (cost sub_L 1 : ℝ) * Real.sqrt (cost sub_L 1) :=
          ih k hk_bounds.2.1 hk_bounds.1 a (by omega) hcL_inv π_L
        have ihR : (cost sub_R τ_R : ℝ) - (cost sub_R π_R : ℝ) ≤
            (7 / 8) * η * (cost sub_R 1 : ℝ) -
              (1200 / ((m - k : ℕ) : ℝ)) * (cost sub_R 1 : ℝ) * Real.sqrt (cost sub_R 1) :=
          ih (m - k) hk_bounds.2.2.2.1 hk_bounds.2.2.1 (a + k) (by omega) hcR_inv π_R
        have hc_sum_r : (cost sub_L 1 : ℝ) + (cost sub_R 1 : ℝ) ≤ (cost sub 1 : ℝ) := by
          exact_mod_cast hc_sum_nat
        have hpot :
            ((7 / 8) * η * (cost sub_L 1 : ℝ) -
              (1200 / (k : ℝ)) * (cost sub_L 1 : ℝ) * Real.sqrt (cost sub_L 1)) +
            ((7 / 8) * η * (cost sub_R 1 : ℝ) -
              (1200 / ((m - k : ℕ) : ℝ)) * (cost sub_R 1 : ℝ) * Real.sqrt (cost sub_R 1)) +
            (400 / (m : ℝ)) * (cost sub 1 : ℝ) * Real.sqrt (cost sub 1) ≤
            (7 / 8) * η * (cost sub 1 : ℝ) -
              (1200 / (m : ℝ)) * (cost sub 1 : ℝ) * Real.sqrt (cost sub 1) :=
          upward_potential_step hm2 hk1 hk2 hη_pos
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc_sum_r (by rwa [← hκ_eq])
        have hstar_opt_r : (cost sub π_star : ℝ) ≤ (cost sub opt_S : ℝ) := by
          exact_mod_cast hstar_le_opt
        linarith
  have hroot_sparse_r : (cost A 1 : ℝ) ≤ 9 * κ * (n : ℝ) ^ 2 := by
    have hlt_q : (cost A 1 : ℚ) < κQ * (n : ℚ) ^ 2 := lt_of_not_ge hroot_dense
    have hcast : ((cost A 1 : ℚ) : ℝ) ≤ ((κQ * (n : ℚ) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast le_of_lt hlt_q
    have h1 : (cost A 1 : ℝ) ≤ κ * (n : ℝ) ^ 2 := by simpa [κ] using hcast
    have hκ_nn : 0 ≤ κ * (n : ℝ) ^ 2 := by rw [hκ_eq]; positivity
    linarith
  have hmain_root := hstrong n (by omega) 0 (Nat.zero_add n).le
    (by rw [hroot_sub]; exact hroot_sparse_r) opt
  rw [hroot_sub] at hmain_root
  have hterm_nn : 0 ≤ (1200 / (n : ℝ)) * (cost A 1 : ℝ) * Real.sqrt (cost A 1) := by positivity
  have hη_le : (7 / 8) * η * (cost A 1 : ℝ) ≤ η * (cost A 1 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith

/-! ### 6. Hypotheses `H1`, `H2`, `H3` & Proof of `main` -/

open Turing Computability Equiv

/-- `H1`: Polynomial-time preprocessor computing an indegree-sorted + greedy single-vertex-move
locally optimal ranking `π_loc` (`O(n^6)` time, independent of `ε`). Note `cost ≤ 5 * OPT` is
NOT assumed in `H1` — it is proved unconditionally above via `cost_borda_le_five_mul_cost`. -/
def H1 : Prop :=
  ∃ (M₁ : TM2ComputableAux Γ' Γ') (locRank : Input → List ℕ) (P₁ : Polynomial ℕ),
    ∀ (ε : Tolerance) (input : Input),
      let w := encodeInput ε input
      let r := (locRank input).flatMap encodeNatural
      Nonempty (TM2OutputsInTime M₁.tm
        (w.map M₁.inputAlphabet.symm) (some (r.map M₁.outputAlphabet.symm))
        (P₁.eval w.length)) ∧
      (IsTournament input →
        ∃ π_loc π_deg : Perm (Fin input.1),
          locRank input = List.ofFn (fun v : Fin input.1 => (π_loc v).val) ∧
          cost input.2 π_loc ≤ cost input.2 π_deg ∧
          (∀ u v : Fin input.1, π_deg u < π_deg v →
            (Finset.univ.filter (fun x : Fin input.1 => input.2 x u = true)).card ≤
            (Finset.univ.filter (fun x : Fin input.1 => input.2 x v = true)).card) ∧
          ∀ (u : Fin input.1) (π' : Perm (Fin input.1)),
            (∀ x y : Fin input.1, x ≠ u → y ≠ u → (π' x < π' y ↔ π_loc x < π_loc y)) →
            cost input.2 π_loc ≤ cost input.2 π')

/-- `H2`: Deterministic dense additive approximation scheme (`AddApprox`, Theorem 2.3 / Section 6
of Mathieu-Schudy): for each fixed `δ : Tolerance`, polynomial-time ranking of cost at most
`OPT + δ * n^2`. -/
def H2 : Prop :=
  ∃ (M₂ : TM2ComputableAux Γ' Γ') (denseRank : Tolerance → Input → List ℕ),
    ∀ δ : Tolerance, ∃ P₂ : Polynomial ℕ,
      ∀ input : Input,
        let w := encodeInput δ input
        let r := (denseRank δ input).flatMap encodeNatural
        Nonempty (TM2OutputsInTime M₂.tm
          (w.map M₂.inputAlphabet.symm) (some (r.map M₂.outputAlphabet.symm))
          (P₂.eval w.length)) ∧
        (IsTournament input →
          ∃ π_d : Perm (Fin input.1),
            denseRank δ input = List.ofFn (fun v : Fin input.1 => (π_d v).val) ∧
            ∀ opt : Perm (Fin input.1),
              (cost input.2 π_d : ℚ) ≤ (cost input.2 opt : ℚ) + δ.val * (input.1 : ℚ) ^ 2)

/-- `H3`: Uniform `TM2` memoized interval-DP execution engine (Figure 6 of Mathieu-Schudy)
evaluating the `O(n^2)` interval recurrence over `[a, a + m)` in `π_loc`-rank coordinates. -/
def H3 : Prop :=
  ∀ (M₁ : TM2ComputableAux Γ' Γ') (f₁ : Input → List ℕ) (P₁ : Polynomial ℕ)
    (M₂ : TM2ComputableAux Γ' Γ') (f₂ : Tolerance → Input → List ℕ),
  (∀ ε x, let w := encodeInput ε x; let r := (f₁ x).flatMap encodeNatural
    Nonempty (TM2OutputsInTime M₁.tm (w.map M₁.inputAlphabet.symm)
      (some (r.map M₁.outputAlphabet.symm)) (P₁.eval w.length))) →
  (∀ δ, ∃ P₂ : Polynomial ℕ, ∀ x, let w := encodeInput δ x; let r := (f₂ δ x).flatMap encodeNatural
    Nonempty (TM2OutputsInTime M₂.tm (w.map M₂.inputAlphabet.symm)
      (some (r.map M₂.outputAlphabet.symm)) (P₂.eval w.length))) →
  ∃ (M : TM2ComputableAux Γ' Γ') (ans : Tolerance → Input → List ℕ),
  ∀ ε, ∃ B : Polynomial ℕ, ∀ x,
  let w := encodeInput ε x; let r := (ans ε x).flatMap encodeNatural
  Nonempty (TM2OutputsInTime M.tm (w.map M.inputAlphabet.symm)
    (some (r.map M.outputAlphabet.symm)) (B.eval w.length)) ∧
  ∀ π : Perm (Fin x.1), f₁ x = List.ofFn (fun v => (π v).val) →
  let A : Fin x.1 → Fin x.1 → Bool := fun i j => x.2 (π.symm i) (π.symm j)
  let κ : ℚ := (ε.val / 5) ^ 2 / (350 * 400 ^ 2)
  let δ : Tolerance := ⟨((ε.val / 5) / 4) * κ, by have := ε.2; positivity⟩
  ∃ dp : ∀ a m, a + m ≤ x.1 → Perm (Fin m),
    ans ε x = List.ofFn (fun v => ((π.trans (dp 0 x.1 (Nat.zero_add x.1).le)) v).val) ∧
    ∀ a m (h : a + m ≤ x.1),
      let S : Fin m → Fin m → Bool := fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      (κ * (m : ℚ) ^ 2 ≤ cost S 1 → ∀ p : Perm (Fin m),
        f₂ δ ⟨m, S⟩ = List.ofFn (fun i => (p i).val) → cost S (dp a m h) ≤ cost S p) ∧
      ((hm2 : 2 ≤ m) → (cost S 1 : ℚ) < κ * (m : ℚ) ^ 2 →
        ∀ k, (m + 2) / 3 ≤ k → (hk2 : k ≤ (2 * m) / 3) →
        ∀ c : Perm (Fin m),
          (∀ i (hi : i.val < k), (c i).val = (dp a k (by omega) ⟨i.val, hi⟩).val) →
          (∀ i (hik : k ≤ i.val),
            (c i).val = k + (dp (a + k) (m - k) (by omega) ⟨i.val - k, by omega⟩).val) →
          cost S (dp a m h) ≤ cost S c)

theorem main :
    H1 → H2 → H3 →
      type_of% @OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.main := by
  intro h1 h2 h3
  obtain ⟨M₁, locRank, P₁, h1_spec⟩ := h1
  obtain ⟨M₂, denseRank, h2_spec⟩ := h2
  obtain ⟨machine, answer, h3_spec⟩ := h3 M₁ locRank P₁ M₂ denseRank
    (fun ε x => (h1_spec ε x).1)
    (fun δ => by
      obtain ⟨P₂, hP₂⟩ := h2_spec δ
      exact ⟨P₂, fun x => (hP₂ x).1⟩)
  refine ⟨machine, answer, fun ε => ?_⟩
  obtain ⟨bound, hbound⟩ := h3_spec ε
  refine ⟨bound, fun input => ?_⟩
  obtain ⟨htm, hdp_all⟩ := hbound input
  refine ⟨htm, fun ht => ?_⟩
  obtain ⟨π_loc, π_deg, hloc_enc, hloc_le_deg, hdeg_sorted, hloc_opt⟩ := (h1_spec ε input).2 ht
  let A : Fin input.1 → Fin input.1 → Bool :=
    fun i j => input.2 (π_loc.symm i) (π_loc.symm j)
  let κ : ℚ := (ε.val / 5) ^ 2 / (350 * 400 ^ 2)
  let δ : Tolerance := ⟨((ε.val / 5) / 4) * κ, by have := ε.2; positivity⟩
  obtain ⟨P₂_δ, h2_δ⟩ := h2_spec δ
  have htA : IsTournament ⟨input.1, A⟩ :=
    isTournament_sub ht ⟨π_loc.symm, π_loc.symm.injective⟩
  have ht_slice : ∀ (a m : ℕ) (ha : a + m ≤ input.1),
      IsTournament ⟨m, fun i j : Fin m => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩⟩ := by
    intro a m ha
    exact isTournament_sub htA
      ⟨fun i => ⟨a + i.val, by omega⟩, fun i j h => by
        simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  obtain ⟨dp, hans_eq, hdp_rec⟩ := hdp_all π_loc hloc_enc
  let ranking : Equiv.Perm (Fin input.1) := π_loc.trans (dp 0 input.1 (Nat.zero_add input.1).le)
  refine ⟨ranking, hans_eq, fun optimumCandidate => ?_⟩
  have htr1 : π_loc.trans (1 : Equiv.Perm (Fin input.1)) = π_loc := by ext; rfl
  have hcost_locA : cost input.2 π_loc = cost A 1 := by
    have hc := cost_conj input.2 π_loc 1
    rwa [htr1] at hc
  have hlocA : ∀ (u : Fin input.1) (τ : Equiv.Perm (Fin input.1)),
      (∀ x y : Fin input.1, x ≠ u → y ≠ u → (τ x < τ y ↔ x < y)) →
      cost A 1 ≤ cost A τ := by
    intro u τ hτ
    let π' : Equiv.Perm (Fin input.1) := π_loc.trans τ
    have hrel : ∀ x y : Fin input.1, x ≠ π_loc.symm u → y ≠ π_loc.symm u →
        (π' x < π' y ↔ π_loc x < π_loc y) := by
      intro x y hx hy
      have hpx : π_loc x ≠ u := fun h => hx (by rw [← h]; simp)
      have hpy : π_loc y ≠ u := fun h => hy (by rw [← h]; simp)
      exact hτ (π_loc x) (π_loc y) hpx hpy
    have h2_cost : cost input.2 π' = cost A τ := cost_conj input.2 π_loc τ
    rw [← hcost_locA, ← h2_cost]
    exact hloc_opt (π_loc.symm u) π' hrel
  let optA : Equiv.Perm (Fin input.1) := π_loc.symm.trans optimumCandidate
  have hdp_bound := interval_dp_approx_bound htA hlocA ε dp
    (fun a m ha hκ opt_S => by
      obtain ⟨p, hp_enc, hp_approx⟩ := (h2_δ _).2 (ht_slice a m ha)
      have hle_p : cost _ (dp a m ha) ≤ cost _ p := (hdp_rec a m ha).1 hκ p hp_enc
      exact le_trans (by exact_mod_cast hle_p) (hp_approx opt_S))
    (fun a m ha hm2 hsp k hk1 hk2 τ_cat hcL hcR =>
      (hdp_rec a m ha).2 hm2 hsp k hk1 hk2 τ_cat hcL hcR)
    optA
  have hcost_rank : cost input.2 ranking = cost A (dp 0 input.1 (Nat.zero_add input.1).le) :=
    cost_conj input.2 π_loc _
  have hcost_opt : cost input.2 optimumCandidate = cost A optA := by
    have heq : π_loc.trans optA = optimumCandidate := by ext v; simp [optA]
    rw [← heq]
    exact cost_conj input.2 π_loc optA
  have hborda : cost input.2 π_deg ≤ 5 * cost input.2 optimumCandidate :=
    cost_borda_le_five_mul_cost ht π_deg optimumCandidate hdeg_sorted
  have hloc_5opt : (cost A 1 : ℝ) ≤ 5 * (cost A optA : ℝ) := by
    have hnat : cost A 1 ≤ 5 * cost A optA := by omega
    exact_mod_cast hnat
  have hε_pos : (0 : ℝ) < (ε.val : ℝ) := by exact_mod_cast ε.2
  have hfinal_real :
      (cost input.2 ranking : ℝ) ≤
        (((1 + ε.val) * (cost input.2 optimumCandidate : ℚ) : ℚ) : ℝ) := by
    rw [hcost_rank, hcost_opt]
    push_cast at hdp_bound ⊢
    have h5 : ((ε.val : ℝ) / 5) * (cost A 1 : ℝ) ≤
        ((ε.val : ℝ) / 5) * (5 * (cost A optA : ℝ)) :=
      mul_le_mul_of_nonneg_left hloc_5opt (by positivity)
    linarith
  exact_mod_cast hfinal_real

end OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

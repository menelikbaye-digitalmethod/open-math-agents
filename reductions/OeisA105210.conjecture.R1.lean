import FormalConjectures.OEIS.«105210»

-- Reduction OeisA105210.conjecture.R1 of Conjectures associated with A105210
-- Credit: @Cameron-Lyons
-- uses note #34877

/-!
# Coalescence equivalence, compactness & diagonal-retention reduction for `OeisA105210.conjecture`

We prove unconditionally:
1. **Functional-iteration & strict-growth theory** (`sequenceStartingAt_succ_eq_iterate`,
   `mem_sequenceSet_iff`, `lt_nextTermFn`, `le_of_mem_sequenceSet`):
   Establishes `sequenceStartingAt k (t + 1) = (nextTermFn^[t]) k`, characterizes `sequenceSet k`
   as the forward orbit `{(nextTermFn^[t]) k | t : ℕ}`, and proves strict monotonicity of every
   trajectory.
2. **Arithmetic & two-step growth laws** (`nextTermFn_prime`, `nextTermFn_mul_primes`,
   `two_step_jump`):
   Proves `nextTermFn p = p + 1` for primes `p`, the multiplicative semiprime identity
   `nextTermFn (p * q) = (p + 1) * (q + 1)` for distinct primes `p ≠ q`, and the universal
   two-step bound `n + 4 ≤ nextTermFn (nextTermFn n)` for all `n ≥ 3`.
3. **Coalescence equivalence & uniform meeting-height compactness** (`coalesces_trans`,
   `exists_uniform_meeting_bound`):
   Proves that orbit intersection `(sequenceSet i ∩ sequenceSet j).Nonempty` is transitive on `ℕ`,
   and that for every finite seed bound `S`, there exists a uniform finite cutoff `B` bounding a
   common iterate for every merging pair `j, k ≤ S`.
4. **Least-positive-representative infinite assembly** (`infinite_disjoint_of_unbounded_finite` &
   `main`):
   Using `coalesces_trans` and well-ordering (`Nat.find`), proves that the set `K` of least
   positive representatives of coalescence classes is pairwise disjoint and infinite whenever
   arbitrarily large finite pairwise-disjoint families exist. Combining this with
   `exists_uniform_meeting_bound` splits `OeisA105210.conjecture` into two independent necessary
   conditions: `H1` (unbounded diagonal non-merging multiplicity at `B = S`) and `H2` (uniform
   arbitrary-horizon retention of `r` window-disjoint seeds whenever diagonal multiplicity reaches
   `M(r)`).
-/

namespace OMA.R_OeisA105210_conjecture_R1

theorem sequenceStartingAt_succ_eq_iterate (k t : ℕ) :
    OeisA105210.sequenceStartingAt k (t + 1) = (OeisA105210.nextTermFn^[t]) k := by
  induction t with
  | zero => simp [OeisA105210.sequenceStartingAt]
  | succ t ih =>
    rw [OeisA105210.sequenceStartingAt, ih, Function.iterate_succ_apply']
    omega

theorem mem_sequenceSet_iff (k m : ℕ) :
    m ∈ OeisA105210.sequenceSet k ↔ ∃ t : ℕ, (OeisA105210.nextTermFn^[t]) k = m := by
  constructor
  · rintro ⟨n, hn1, rfl⟩
    refine ⟨n - 1, ?_⟩
    have hsub : n - 1 + 1 = n := by omega
    rw [← sequenceStartingAt_succ_eq_iterate, hsub]
  · rintro ⟨t, rfl⟩
    exact ⟨t + 1, by omega, sequenceStartingAt_succ_eq_iterate k t⟩

theorem self_mem_sequenceSet (k : ℕ) : k ∈ OeisA105210.sequenceSet k :=
  (mem_sequenceSet_iff k k).mpr ⟨0, rfl⟩

theorem lt_nextTermFn (n : ℕ) : n < OeisA105210.nextTermFn n := by
  unfold OeisA105210.nextTermFn
  omega

theorem le_iterate_nextTermFn (k t : ℕ) : k ≤ (OeisA105210.nextTermFn^[t]) k := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_nextTermFn _).le

theorem le_of_mem_sequenceSet {k m : ℕ} (hm : m ∈ OeisA105210.sequenceSet k) : k ≤ m := by
  rcases (mem_sequenceSet_iff k m).mp hm with ⟨t, rfl⟩
  exact le_iterate_nextTermFn k t

theorem sumRelevantPrimeFactors_prime {p : ℕ} (hp : Nat.Prime p) :
    OeisA105210.sumRelevantPrimeFactors p = 0 := by
  rw [OeisA105210.sumRelevantPrimeFactors, hp.primeFactors, Finset.sum_singleton,
    if_neg (lt_irrefl p)]

theorem nextTermFn_prime {p : ℕ} (hp : Nat.Prime p) :
    OeisA105210.nextTermFn p = p + 1 := by
  rw [OeisA105210.nextTermFn, sumRelevantPrimeFactors_prime hp, add_zero]

theorem nextTermFn_mul_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    OeisA105210.nextTermFn (p * q) = (p + 1) * (q + 1) := by
  have hp_lt : p < p * q := lt_mul_of_one_lt_right hp.pos hq.one_lt
  have hq_lt : q < p * q := lt_mul_of_one_lt_left hq.pos hp.one_lt
  have hdisj : Disjoint ({p} : Finset ℕ) {q} := Finset.disjoint_singleton.mpr hne
  rw [OeisA105210.nextTermFn, OeisA105210.sumRelevantPrimeFactors,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_singleton,
    if_pos hp_lt, if_pos hq_lt]
  ring

theorem two_step_jump {n : ℕ} (hn : 3 ≤ n) :
    n + 4 ≤ OeisA105210.nextTermFn (OeisA105210.nextTermFn n) := by
  by_cases hp : Nat.Prime n
  · rw [nextTermFn_prime hp]
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · have hmem2 : 2 ∈ (n + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨(n + 1) / 2, by omega⟩, by omega⟩
      have hle2 : 2 ≤ OeisA105210.sumRelevantPrimeFactors (n + 1) := by
        have hsum :=
          Finset.single_le_sum (f := fun p ↦ if p < n + 1 then p else 0)
            (fun _ _ ↦ Nat.zero_le _) hmem2
        rwa [if_pos (by omega : 2 < n + 1)] at hsum
      unfold OeisA105210.nextTermFn
      omega
  · let p : ℕ := n.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    have hp_ne : p ≠ n := fun heq ↦ hp (heq ▸ hp_prime)
    have hp_lt : p < n := by omega
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hmem_p : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
    have hle_p : p ≤ OeisA105210.sumRelevantPrimeFactors n := by
      have hsum :=
        Finset.single_le_sum (f := fun q ↦ if q < n then q else 0)
          (fun _ _ ↦ Nat.zero_le _) hmem_p
      rwa [if_pos hp_lt] at hsum
    have hstep1 : n + 3 ≤ OeisA105210.nextTermFn n := by
      unfold OeisA105210.nextTermFn
      omega
    have hstep2 : OeisA105210.nextTermFn n < OeisA105210.nextTermFn (OeisA105210.nextTermFn n) :=
      lt_nextTermFn _
    omega

theorem coalesces_trans {i j k : ℕ}
    (hij : (OeisA105210.sequenceSet i ∩ OeisA105210.sequenceSet j).Nonempty)
    (hjk : (OeisA105210.sequenceSet j ∩ OeisA105210.sequenceSet k).Nonempty) :
    (OeisA105210.sequenceSet i ∩ OeisA105210.sequenceSet k).Nonempty := by
  rcases hij with ⟨m₁, hm₁i, hm₁j⟩
  rcases hjk with ⟨m₂, hm₂j, hm₂k⟩
  obtain ⟨a₁, ha₁⟩ := (mem_sequenceSet_iff i m₁).mp hm₁i
  obtain ⟨b₁, hb₁⟩ := (mem_sequenceSet_iff j m₁).mp hm₁j
  obtain ⟨b₂, hb₂⟩ := (mem_sequenceSet_iff j m₂).mp hm₂j
  obtain ⟨c₂, hc₂⟩ := (mem_sequenceSet_iff k m₂).mp hm₂k
  rcases le_total b₁ b₂ with hle | hle
  · refine ⟨m₂, (mem_sequenceSet_iff i m₂).mpr ⟨(b₂ - b₁) + a₁, ?_⟩, hm₂k⟩
    rw [Function.iterate_add_apply, ha₁, ← hb₁, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hle, hb₂]
  · refine ⟨m₁, hm₁i, (mem_sequenceSet_iff k m₁).mpr ⟨(b₁ - b₂) + c₂, ?_⟩⟩
    rw [Function.iterate_add_apply, hc₂, ← hb₂, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hle, hb₁]

theorem exists_uniform_meeting_bound (S : ℕ) :
    ∃ B : ℕ, ∀ j k : ℕ, j ≤ S → k ≤ S →
      (OeisA105210.sequenceSet j ∩ OeisA105210.sequenceSet k).Nonempty →
      ∃ m ≤ B, m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k := by
  classical
  let P : Finset (ℕ × ℕ) := (Finset.range (S + 1)) ×ˢ (Finset.range (S + 1))
  let w : ℕ × ℕ → ℕ := fun p ↦
    if h : (OeisA105210.sequenceSet p.1 ∩ OeisA105210.sequenceSet p.2).Nonempty
    then h.choose else 0
  refine ⟨P.sup w, fun j k hj hk hne ↦ ?_⟩
  have hp : (j, k) ∈ P :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hw_le : w (j, k) ≤ P.sup w := Finset.le_sup hp
  have hw_eq : w (j, k) = hne.choose := dif_pos hne
  have hmem := hne.choose_spec
  exact ⟨hne.choose, hw_eq ▸ hw_le, hmem.1, hmem.2⟩

theorem infinite_disjoint_of_unbounded_finite
    (hfin : ∀ r : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a) ∧
      r ≤ A.card ∧
      (∀ j ∈ A, ∀ k ∈ A, j ≠ k →
        OeisA105210.sequenceSet j ∩ OeisA105210.sequenceSet k = ∅)) :
    type_of% @OeisA105210.conjecture := by
  classical
  let K : Set ℕ :=
    {k : ℕ | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k →
      OeisA105210.sequenceSet j ∩ OeisA105210.sequenceSet k = ∅}
  refine ⟨K, ?_, fun k hk ↦ hk.1, ?_⟩
  · by_contra hnot_inf
    have hK_fin : K.Finite := Set.not_infinite.mp hnot_inf
    let KF : Finset ℕ := hK_fin.toFinset
    obtain ⟨A, hA_pos, hA_card, hA_disj⟩ := hfin (KF.card + 1)
    have hex_rep : ∀ a : ℕ, 1 ≤ a →
        ∃ j : ℕ, 1 ≤ j ∧ (OeisA105210.sequenceSet j ∩ OeisA105210.sequenceSet a).Nonempty :=
      fun a ha ↦ ⟨a, ha, ⟨a, self_mem_sequenceSet a, self_mem_sequenceSet a⟩⟩
    let rep : ℕ → ℕ := fun a ↦
      if ha : 1 ≤ a then Nat.find (hex_rep a ha) else 0
    have hrep_mem : ∀ a ∈ A, rep a ∈ KF := by
      intro a haA
      have ha1 : 1 ≤ a := hA_pos a haA
      have hrep_eq : rep a = Nat.find (hex_rep a ha1) := dif_pos ha1
      have hspec := Nat.find_spec (hex_rep a ha1)
      rw [Set.Finite.mem_toFinset, hrep_eq]
      refine ⟨hspec.1, fun j hj1 hj_lt ↦ ?_⟩
      have hnot := Nat.find_min (hex_rep a ha1) hj_lt
      rw [Set.eq_empty_iff_forall_notMem]
      intro m hm
      exact hnot ⟨hj1, coalesces_trans ⟨m, hm⟩ hspec.2⟩
    have hrep_inj : Set.InjOn rep (A : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      by_contra hne
      have h1 : 1 ≤ a₁ := hA_pos a₁ ha₁
      have h2 : 1 ≤ a₂ := hA_pos a₂ ha₂
      have hs1 := (Nat.find_spec (hex_rep a₁ h1)).2
      have hs2 := (Nat.find_spec (hex_rep a₂ h2)).2
      have heq_find : Nat.find (hex_rep a₁ h1) = Nat.find (hex_rep a₂ h2) := by
        simpa [rep, h1, h2] using heq
      rw [heq_find] at hs1
      have hmeet : (OeisA105210.sequenceSet a₁ ∩ OeisA105210.sequenceSet a₂).Nonempty :=
        coalesces_trans (by rwa [Set.inter_comm]) hs2
      rcases hmeet with ⟨m, hm⟩
      have hemp := hA_disj a₁ ha₁ a₂ ha₂ hne
      rw [hemp] at hm
      exact hm
    have himg_sub : A.image rep ⊆ KF := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact hrep_mem a ha
    have hcard1 : (A.image rep).card = A.card := Finset.card_image_of_injOn hrep_inj
    have hcard2 : (A.image rep).card ≤ KF.card := Finset.card_le_card himg_sub
    omega
  · intro j k hj hk hjk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hk.2 j hj.1 hlt
    · exact False.elim (hjk rfl)
    · rw [Set.inter_comm]
      exact hj.2 k hk.1 hgt

/-- Unbounded diagonal non-merging multiplicity: for every target size `M`, there exist a seed
bound `S` and at least `M` starting values in `[1, S]` whose trajectories share no common term
at or below `S`. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ S : ℕ, ∃ A₀ : Finset ℕ,
    (∀ a ∈ A₀, 1 ≤ a ∧ a ≤ S) ∧
    M ≤ A₀.card ∧
    (∀ j ∈ A₀, ∀ k ∈ A₀, j ≠ k → ∀ m ≤ S,
      ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))

/-- Uniform window retention from diagonal multiplicity: for every target size `r`, there exists a
diagonal multiplicity threshold `M` such that whenever `[1, S]` contains at least `M` seeds with no
common iterate `≤ S`, `[1, S]` retains at least `r` seeds with no common iterate `≤ B` at every
finite cutoff `B`. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ S : ℕ,
    (∃ A₀ : Finset ℕ,
      (∀ a ∈ A₀, 1 ≤ a ∧ a ≤ S) ∧
      M ≤ A₀.card ∧
      (∀ j ∈ A₀, ∀ k ∈ A₀, j ≠ k → ∀ m ≤ S,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))) →
    ∀ B : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ S) ∧
      r ≤ A.card ∧
      (∀ j ∈ A, ∀ k ∈ A, j ≠ k → ∀ m ≤ B,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))

theorem main : H1 → H2 → type_of% @OeisA105210.conjecture := by
  intro h1 h2
  refine infinite_disjoint_of_unbounded_finite (fun r ↦ ?_)
  obtain ⟨M, hM⟩ := h2 r
  obtain ⟨S, A₀, hA₀_bounds, hA₀_card, hA₀_diag⟩ := h1 M
  obtain ⟨B, hB⟩ := exists_uniform_meeting_bound S
  obtain ⟨A, hA_bounds, hA_card, hA_win⟩ := hM S ⟨A₀, hA₀_bounds, hA₀_card, hA₀_diag⟩ B
  refine ⟨A, fun a ha ↦ (hA_bounds a ha).1, hA_card, fun j hj k hk hjk ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨m, hm_le, hmj, hmk⟩ := hB j k (hA_bounds j hj).2 (hA_bounds k hk).2 ⟨x, hx⟩
  exact hA_win j hj k hk hjk m hm_le ⟨hmj, hmk⟩

end OMA.R_OeisA105210_conjecture_R1

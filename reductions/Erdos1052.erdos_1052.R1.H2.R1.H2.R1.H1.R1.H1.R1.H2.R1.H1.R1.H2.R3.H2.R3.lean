import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3

-- Credit: @glennpatin
/-!
# Counting simple primes above the unique window

For a simple odd prime p use each simple odd prime divisor of p + 1 as a child.
Unitary balance gives each child at most one parent. After removing the primes
below 126943, at most eleven new endpoints appear. The repeated-prime product
and the window witness bound the number of repeated odd primes by 117.
If T bounds the large endpoints without a simple odd child and D bounds the
number of edges in a large-prime chain, the number of distinct prime divisors
is at most 129 + (D + 1) * (T + 11). Fixed-rank finiteness gives the result.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R3

namespace SuccessorForest

theorem terminal_restriction {P Q : Finset ℕ} (sub : Q ⊆ P)
    (uniq : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)).card ≤
    (Q.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1)).card + (P \ Q).card := by
  classical
  let L := Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p + 1)
  let A := Q.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1)
  let B := L \ A
  have witness (p : ℕ) (hp : p ∈ B) : ∃ r ∈ P \ Q, r ∣ p + 1 := by
    obtain ⟨hl, ha⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hq, noChild⟩ := Finset.mem_filter.mp hl
    have someChild : ∃ r ∈ P, r ∣ p + 1 := by
      by_contra! h
      exact ha (Finset.mem_filter.mpr ⟨hq, h⟩)
    obtain ⟨r, hr, hd⟩ := someChild
    exact ⟨r, Finset.mem_sdiff.mpr ⟨hr, fun h => noChild r h hd⟩, hd⟩
  let f (p : ℕ) := if h : p ∈ B then (witness p h).choose else 0
  have spec (p : ℕ) (h : p ∈ B) : f p ∈ P \ Q ∧ f p ∣ p + 1 := by
    simpa [f, h] using (witness p h).choose_spec
  have inside (p : ℕ) (hp : p ∈ B) : p ∈ P :=
    sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  have count : B.card ≤ (P \ Q).card := by
    refine Finset.card_le_card_of_injOn f (fun p hp => (spec p hp).1) ?_
    intro p hp q hq heq
    apply uniq (f p) (Finset.mem_sdiff.mp (spec p hp).1).1 p (inside p hp) q (inside q hq)
      (spec p hp).2
    exact heq ▸ (spec q hq).2
  have cover : L ⊆ A ∪ B := by
    intro p hp
    by_cases h : p ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
  have := Finset.card_le_card cover
  have := Finset.card_union_le A B
  change L.card ≤ A.card + (P \ Q).card
  omega

theorem extend_path {P : Finset ℕ} {k r : ℕ} {f : ℕ → ℕ}
    (members : ∀ i ≤ k, f i ∈ P) (edges : ∀ i < k, f (i + 1) ∣ f i + 1)
    (hr : r ∈ P) (last : r ∣ f k + 1) : ∃ g : ℕ → ℕ,
    (∀ i ≤ k + 1, g i ∈ P) ∧ (∀ i < k + 1, g (i + 1) ∣ g i + 1) := by
  let g (i : ℕ) := if i ≤ k then f i else r
  refine ⟨g, ?_, ?_⟩
  · intro i _
    by_cases h : i ≤ k
    · simpa [g, h] using members i h
    · simpa [g, h] using hr
  · intro i hi
    by_cases h : i < k
    · have hs : i + 1 ≤ k := by omega
      simpa [g, hs, Nat.le_of_lt h] using edges i h
    · have hlast : i = k := by omega
      subst i
      have hs : ¬ k + 1 ≤ k := by omega
      simpa [g, hs] using last

theorem tail_count (D T : ℕ) {P : Finset ℕ}
    (uniq : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q)
    (term : (P.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1)).card ≤ T)
    (depth : ∀ k (f : ℕ → ℕ), (∀ i ≤ k, f i ∈ P) →
      (∀ i < k, f (i + 1) ∣ f i + 1) → k ≤ D) : P.card ≤ (D + 1) * T := by
  classical
  induction D generalizing P with
  | zero =>
    have all : P ⊆ P.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1) := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      intro r hr hd
      obtain ⟨g, gm, ge⟩ := extend_path (k := 0) (f := fun _ => p) (fun _ _ => hp)
        (fun _ h => by omega) hr hd
      have := depth 1 g gm ge
      omega
    simpa using (Finset.card_le_card all).trans term
  | succ d ih =>
    let A := P.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1)
    let Q := P \ A
    have sub : Q ⊆ P := Finset.sdiff_subset
    have child {p : ℕ} (hp : p ∈ Q) : ∃ r ∈ P, r ∣ p + 1 := by
      by_contra! h
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨sub hp, h⟩)
    have empty : (Q.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hp, hn⟩ := Finset.mem_filter.mp h
      obtain ⟨r, hr, hd⟩ := child hp
      exact hn r hr hd
    have departed : P \ Q ⊆ A := by
      intro p hp
      obtain ⟨hm, hq⟩ := Finset.mem_sdiff.mp hp
      by_contra ha
      exact hq (Finset.mem_sdiff.mpr ⟨hm, ha⟩)
    have newTerm := terminal_restriction sub uniq
    rw [empty, Finset.card_empty, Nat.zero_add] at newTerm
    have shorter : ∀ k (f : ℕ → ℕ), (∀ i ≤ k, f i ∈ Q) →
        (∀ i < k, f (i + 1) ∣ f i + 1) → k ≤ d := by
      intro k f hm hedges
      obtain ⟨r, hr, hd⟩ := child (hm k le_rfl)
      obtain ⟨g, gm, ge⟩ := extend_path (fun i hi => sub (hm i hi)) hedges hr hd
      have := depth (k + 1) g gm ge
      omega
    have qBound := ih (P := Q)
      (fun r hr p hp q hq => uniq r (sub hr) p (sub hp) q (sub hq))
      (newTerm.trans ((Finset.card_le_card departed).trans term)) shorter
    have rem := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P : A ⊆ P)
    change Q.card + A.card = P.card at rem
    change A.card ≤ T at term
    rw [Nat.succ_mul]
    omega

/-- The product bound, specialized at a repeated prime seen in the window. -/
theorem repeated_count {S : Finset ℕ} {z : ℕ} (hz : z ∈ S) (hcap : z ≤ 63472)
    (adm : ∀ w ∈ S, S.card + 3 ≤ w)
    (budget : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 117 := by
  let F (w : ℕ) : ℚ := (w + 1) / ((w : ℚ) - 2 - S.card)
  have pos (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast adm w hw
    linarith
  have one (w : ℕ) (hw : w ∈ S) : 1 ≤ F w := by
    change 1 ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card)
    rw [le_div_iff₀ (pos w hw), one_mul]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have sub : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
  have single := Finset.prod_le_prod_of_subset_of_one_le (f := F) sub
    (fun w hw => zero_le_one.trans (one w (sub hw))) (fun w hw _ => one w hw)
  rw [Finset.prod_singleton] at single
  have bound := (div_le_iff₀ (pos z hz)).mp (single.trans budget)
  have upper : (z : ℚ) ≤ 63472 := by exact_mod_cast hcap
  by_contra! high
  have hc : (118 : ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt high
  linarith

theorem simple_properties {n p : ℕ} {S : Finset ℕ} (hp : p ∈ (n.primeFactors.erase 2).filter (fun q => q ∉ S)) :
    p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S := by
  obtain ⟨he, hs⟩ := Finset.mem_filter.mp hp
  obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
  exact ⟨Nat.prime_of_mem_primeFactors hm, h2, Nat.dvd_of_mem_primeFactors hm, hs⟩

/-- There are ten possible odd simple primes below 41348 and at most one more
below the cutoff 126943. -/
theorem below_cutoff {n w : ℕ} {S P : Finset ℕ}
    (simple : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
      q = 3967 ∨ q = 8191 ∨ q = 19423)
    (window : ∀ p ∈ P, 41348 ≤ p → p < 126943 → p = w) :
    (P \ P.filter (fun p => 126943 ≤ p)).card ≤ 11 := by
  let allowed : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}
  have sub : P \ P.filter (fun p => 126943 ≤ p) ⊆ insert w allowed := by
    intro p hp
    obtain ⟨hm, hl⟩ := Finset.mem_sdiff.mp hp
    have below : p < 126943 := by
      by_contra! lower
      exact hl (Finset.mem_filter.mpr ⟨hm, lower⟩)
    obtain ⟨prime, odd, dvd, outside⟩ := simple p hm
    by_cases low : p < 41348
    · have ns : ¬ p ^ 2 ∣ n := fun hh => outside ((hs p).mpr ⟨prime, odd, hh⟩)
      have cases := small p prime dvd ns low
      apply Finset.mem_insert_of_mem
      simpa only [allowed, Finset.mem_insert, Finset.mem_singleton, odd, false_or] using cases
    · exact Finset.mem_insert.mpr (Or.inl (window p hm (by omega) below))
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le w allowed)
  have ten : allowed.card = 10 := by decide
  omega

theorem rank_from_tail {n : ℕ} {S P L : Finset ℕ} {M : ℕ}
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → p ∈ P) (sub : L ⊆ P)
    (rep : S.card ≤ 117)
    (small : (P \ L).card ≤ 11)
    (tail : L.card ≤ M) :
    n.primeFactors.card ≤ 129 + M := by
  have cover : n.primeFactors ⊆ insert 2 (S ∪ P) := by
    intro p hp
    by_cases h : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h)
    apply Finset.mem_insert_of_mem
    by_cases hs : p ∈ S
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (simple p hp h hs)
  have count := (Finset.card_le_card cover).trans (Finset.card_insert_le 2 (S ∪ P))
  have u := Finset.card_union_le S P
  have split := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- Unitary balance lets a simple odd prime divide at most one simple successor. -/
theorem unique_parent {n : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (heven : 2 ∣ n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (simple : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S) :
    ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P,
      r ∣ p + 1 → r ∣ q + 1 → p = q := by
  obtain ⟨K, K', R, hR, hK, _, _, balance, mem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hs heven
  have unique := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hR hK balance).2.2.1
  intro r hr p hp q hq
  obtain ⟨prime, odd, _, outside⟩ := simple r hr
  exact unique r prime odd outside p ((mem p).mpr (simple p hp))
    q ((mem q).mpr (simple q hq))

end SuccessorForest

open SuccessorForest

/-- Bound the large simple primes p for which p + 1 has no simple odd prime divisor of n. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    let classified := fun q : ℕ => window q ∧ 50000 < q ∧ ∃ z ∈ S, z ≤ 63472 ∧
      ((q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
       (q+3 = 4*z ∧ z%3 = 1 ∧ extra (2*z-1)))
    (∃ q, classified q ∧ ∀ r, window r → r=q) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    let L := P.filter (fun p => 126943 ≤ p)
    (L.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1)).card ≤ T

/-- Bound the number of edges in chains of large simple primes linked by divisibility of successors. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    let classified := fun q : ℕ => window q ∧ 50000 < q ∧ ∃ z ∈ S, z ≤ 63472 ∧
      ((q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
       (q+3 = 4*z ∧ z%3 = 1 ∧ extra (2*z-1)))
    (∃ q, classified q ∧ ∀ r, window r → r=q) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    let L := P.filter (fun p => 126943 ≤ p)
    ∀ k (f : ℕ → ℕ), (∀ i ≤ k, f i ∈ L) → (∀ i < k, f (i + 1) ∣ f i + 1) → k ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨T, hT⟩ ⟨D, hD⟩
  let K := 129 + (D + 1) * (T + 11)
  have fin := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hns S hs adm budget h4 h3 h5 h7 h19 extn h16 h64 h31 h223 h607 h3967
    h48 hthin hfloor h8191 h7933 h16381 h19423 small
  dsimp only
  intro witness
  have terms := hT n hn hns S hs adm budget h4 h3 h5 h7 h19 extn h16 h64 h31 h223 h607
    h3967 h48 hthin hfloor h8191 h7933 h16381 h19423 small witness
  have depth := hD n hn hns S hs adm budget h4 h3 h5 h7 h19 extn h16 h64 h31 h223 h607
    h3967 h48 hthin hfloor h8191 h7933 h16381 h19423 small witness
  obtain ⟨w, hw, only⟩ := witness
  obtain ⟨z, hz, hzUpper, _⟩ := hw.2.2
  have rep := repeated_count hz hzUpper (fun v hv => (adm v hv).2) budget
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let L := P.filter (fun p => 126943 ≤ p)
  have simple (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S := simple_properties hp
  have below : (P \ L).card ≤ 11 := by
    apply below_cutoff (w := w) simple hs small
    intro p hp lo hi
    obtain ⟨prime, odd, dvd, outside⟩ := simple p hp
    have cutLo : 19423 < p := lt_of_lt_of_le (by decide : 19423 < 41348) lo
    exact only p ⟨⟨cutLo, prime, dvd, fun sq => outside ((hs p).mpr ⟨prime, odd, sq⟩)⟩, hi⟩
  have sub : L ⊆ P := Finset.filter_subset _ P
  have heven : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  have unique := unique_parent hn heven hs simple
  have cut := terminal_restriction sub unique
  change (L.filter (fun p => ∀ r ∈ P, ¬ r ∣ p + 1)).card ≤ T at terms
  have leaves : (L.filter (fun p => ∀ r ∈ L, ¬ r ∣ p + 1)).card ≤ T + 11 :=
    cut.trans (Nat.add_le_add terms below)
  have large := tail_count D (T + 11) (P := L)
    (fun r hr p hp q hq => unique r (sub hr) p (sub hp) q (sub hq)) leaves depth
  have rank : n.primeFactors.card ≤ K := rank_from_tail
    (fun _ hp h2 hout => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hp⟩, hout⟩)
    sub rep below large
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card) rank ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R3

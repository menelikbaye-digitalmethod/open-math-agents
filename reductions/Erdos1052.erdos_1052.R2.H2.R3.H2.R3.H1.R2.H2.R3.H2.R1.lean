import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R3

/-!
# Cutting the odd-prime divisor forest at high-jump heads

Contribution and formalization by @UlteriorAI.

At each counted head, cut its incoming edge. Each resulting region starts at
one head and follows every simple prime divisor of each odd shift until the
next head. Distinct regions have disjoint vertices and disjoint sets of next
heads. Consequently the total number of next heads over all regions is at
most the number of heads.

All regions meeting a fixed finite set of small vertices or shift factors
cost a bounded number of heads. In the other regions every odd shift factor
belongs to the simple support. If such a region reaches no next head, its
least vertex has odd shift one. Regions with at least two next heads are
paid for by regions with no next heads. This leaves the two bounds below.

The prime valuation budget and the cancellation of powers of two from the
balance are due to @ubuwaits in Erdos1052.erdos_1052.R2.H2.R3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R3_H2_R1

open scoped Classical

/-- In a relation with at most one predecessor, two sources that reach
the same vertex coincide. -/
theorem source_unique {α : Type*} {edge : α → α → Prop}
    (uniquePred : ∀ {a b z}, edge a z → edge b z → a = b)
    {a b z : α} (ha : ∀ x, ¬ edge x a) (hb : ∀ x, ¬ edge x b)
    (az : Relation.ReflTransGen edge a z) (bz : Relation.ReflTransGen edge b z) :
    a = b := by
  induction az with
  | refl =>
    rcases bz.cases_tail with eq | ⟨x, _, last⟩
    · exact eq
    · exact (ha x last).elim
  | tail path last ih =>
    rcases bz.cases_tail with eq | ⟨x, bx, xz⟩
    · subst_vars
      exact (hb _ last).elim
    · exact ih (uniquePred last xz ▸ bx)

/-- Count sources whose regions contain a marked vertex. -/
theorem marked_roots_le {H marks : Finset ℕ} {reach : ℕ → ℕ → Prop}
    (uniqueRoot : ∀ {a b z}, a ∈ H → b ∈ H → reach a z → reach b z → a = b) :
    (H.filter (fun q => ∃ x ∈ marks, reach q x)).card ≤ marks.card := by
  let roots := fun x => H.filter (fun q => reach q x)
  have cover : H.filter (fun q => ∃ x ∈ marks, reach q x) ⊆ marks.biUnion roots := by
    intro q hq
    obtain ⟨hq, x, hx, hqx⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hq, hqx⟩⟩
  have single (x : ℕ) : (roots x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact uniqueRoot (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ x ∈ marks, (roots x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ marks, 1 := Finset.sum_le_sum (fun x _ => single x)
    _ = _ := by simp

/-- Each next head is reached from at most one region. The regions with at
least two next heads are paid for by those with none. -/
theorem count_regions {H : Finset ℕ} (children : ℕ → Finset ℕ)
    (inside : ∀ q ∈ H, children q ⊆ H)
    (disj : (H : Set ℕ).PairwiseDisjoint children)
    (paid unary : Finset ℕ)
    (classify : ∀ q ∈ H, q ∈ paid ∨ q ∈ unary ∧ (children q).card = 1 ∨
      2 ≤ (children q).card) :
    H.card ≤ 2 * paid.card + unary.card := by
  have edges : (∑ q ∈ H, (children q).card) ≤ H.card := by
    rw [← Finset.card_biUnion disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr inside)
  have localBound (q : ℕ) (hq : q ∈ H) :
      2 ≤ (children q).card + ((if q ∈ paid then 1 else 0) +
        (if q ∈ paid then 1 else 0)) + (if q ∈ unary then 1 else 0) := by
    rcases classify q hq with h | ⟨h, h1⟩ | h2
    · simp only [if_pos h]
      omega
    · simp [h, h1]
    · omega
  have total := Finset.sum_le_sum localBound
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.card_filter] at total
  have hp : (H.filter (fun q => q ∈ paid)).card ≤ paid.card :=
    Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)
  have hu : (H.filter (fun q => q ∈ unary)).card ≤ unary.card :=
    Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)
  omega

/-- Cancel the dyadic factor from the divisibility of odd shifts. -/
theorem odd_shifts_dvd {a c u : ℕ} {S : Finset ℕ}
    (balance : u * (∏ x ∈ S, (1 + x)) = 2 * (2^a * c) * ∏ x ∈ S, x) :
    (∏ x ∈ S, ordCompl[2] (1 + x)) ∣ c * ∏ x ∈ S, x := by
  have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun x : ℕ => ordCompl[2] (1 + x))
    (fun x => 1 + x) (fun x _ => Nat.ordCompl_dvd _ _)
  have hm := hd.trans (dvd_mul_left (∏ x ∈ S, (1 + x)) u)
  rw [balance, show 2 * (2^a * c) * (∏ x ∈ S, x) =
    2^(a + 1) * (c * ∏ x ∈ S, x) by rw [pow_succ]; ac_rfl] at hm
  have cop : (∏ x ∈ S, ordCompl[2] (1 + x)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr (fun x _ => (Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + x ≠ 0))).symm)
  exact (cop.pow_right _).dvd_of_dvd_mul_left hm

/-- Odd prime divisors of one plus an odd support prime are smaller. -/
theorem shift_factor_lt {x p : ℕ} (hx : x.Prime) (h3 : 3 ≤ x)
    (hp : p ∣ ordCompl[2] (1 + x)) : p < x := by
  have h2 : 2 ∣ 1 + x := by
    rcases hx.eq_two_or_odd with h | h <;> omega
  have v := Nat.prime_two.factorization_pos_of_dvd (by omega : 1 + x ≠ 0) h2
  have proj : 2 ≤ 2 ^ (1 + x).factorization 2 :=
    calc 2 = 2 ^ 1 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) v
  have pos := Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)
  have le := Nat.le_of_dvd pos hp
  have eq : 2 ^ (1 + x).factorization 2 * ordCompl[2] (1 + x) = 1 + x :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have := Nat.mul_le_mul_right (ordCompl[2] (1 + x)) proj
  omega

/-- Bound heads whose region lies above a chosen cutoff, has every odd shift
factor in the support above that cutoff, and contains a Mersenne prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun x : ℕ => ordCompl[2] (1 + x)
      let H := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ y ∈ S, 32 ∣ 1 + y ∧ d y = q) ∧ 95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (d q % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1))
      let reach := Relation.ReflTransGen (fun x y : ℕ =>
        x ∈ S ∧ y ∈ S ∧ y ∣ d x ∧ y ∉ H)
      let good := fun q => ∀ x ∈ S, reach q x →
        B < x ∧ ∀ p ∈ (d x).primeFactors, p ∈ S ∧ B < p
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (H.filter (fun q => good q ∧ ∃ x ∈ S, reach q x ∧ d x = 1)).card ≤ K

/-- Bound the remaining regions above a chosen cutoff with exactly one next
head and no Mersenne vertex. Both cutoffs can be chosen for the fixed core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun x : ℕ => ordCompl[2] (1 + x)
      let H := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ y ∈ S, 32 ∣ 1 + y ∧ d y = q) ∧ 95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (d q % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1))
      let reach := Relation.ReflTransGen (fun x y : ℕ =>
        x ∈ S ∧ y ∈ S ∧ y ∣ d x ∧ y ∉ H)
      let good := fun q => ∀ x ∈ S, reach q x →
        B < x ∧ ∀ p ∈ (d x).primeFactors, p ∈ S ∧ B < p
      let children := fun q => H.filter (fun t => ∃ x ∈ S, reach q x ∧ t ∣ d x)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (H.filter (fun q => good q ∧ (¬ ∃ x ∈ S, reach q x ∧ d x = 1) ∧
        (children q).card = 1)).card ≤ K


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R3.H2 := by
  classical
  intro hm hu c hc hpower
  obtain ⟨B₁, K₁, hm⟩ := hm c hc hpower
  obtain ⟨B₂, K₂, hu⟩ := hu c hc hpower
  let L := c + B₁ + B₂
  let P := (Finset.range (L + 1)).filter Nat.Prime
  let cost := L + 1 + ∑ p ∈ P, (c.factorization p + 1)
  refine ⟨2 * (cost + K₁) + K₂, ?_⟩
  intro a S b u ha hcard hinterval support balance hweight
  let d := fun x : ℕ => ordCompl[2] (1 + x)
  let H := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q ∧
    (¬ ∃ y ∈ S, 32 ∣ 1 + y ∧ d y = q) ∧ 95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
    (d q % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1))
  let edge := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ y ∣ d x ∧ y ∉ H
  let reach := Relation.ReflTransGen edge
  let good := fun (B q : ℕ) => ∀ x ∈ S, reach q x →
    B < x ∧ ∀ p ∈ (d x).primeFactors, p ∈ S ∧ B < p
  let mersenne := fun q => ∃ x ∈ S, reach q x ∧ d x = 1
  let children := fun q => H.filter (fun t => ∃ x ∈ S, reach q x ∧ t ∣ d x)
  let leaves := H.filter (fun q => good B₁ q ∧ mersenne q)
  let unary := H.filter (fun q => good B₂ q ∧ ¬ mersenne q ∧ (children q).card = 1)
  have hleaves : leaves.card ≤ K₁ := hm a S ha hcard hinterval support balance hweight
  have hunary : unary.card ≤ K₂ := hu a S ha hcard hinterval support balance hweight
  have Hsub : H ⊆ S := Finset.filter_subset ..
  have primeS (p : ℕ) (hp : p ∈ S) := (support p hp).1
  have nonzero (x : ℕ) (_ : x ∈ S) : d x ≠ 0 :=
    (Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)).ne'
  have demands : (∏ x ∈ S, d x) ∣ c * ∏ x ∈ S, x := odd_shifts_dvd balance
  have budget {p : ℕ} (hp : p.Prime) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne' primeS nonzero demands hp
  have pred {x y p : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hp : p ∈ S)
      (hpx : p ∣ d x) (hpy : p ∣ d y) : x = y := by
    have hpc : ¬ p ∣ c := fun h => (support p hp).2 (dvd_mul_of_dvd_right h _)
    have h := budget (primeS p hp)
    rw [Nat.factorization_eq_zero_of_not_dvd hpc, if_pos hp] at h
    exact Finset.card_le_one.mp h x (Finset.mem_filter.mpr ⟨hx, hpx⟩)
      y (Finset.mem_filter.mpr ⟨hy, hpy⟩)
  have uniqueRoot {q r z : ℕ} (hq : q ∈ H) (hr : r ∈ H)
      (qz : reach q z) (rz : reach r z) : q = r :=
    source_unique (edge := edge) (fun a b => pred a.1 b.1 a.2.1 a.2.2.1 b.2.2.1)
      (fun _ a => a.2.2.2 hq) (fun _ a => a.2.2.2 hr) qz rz
  have disj : (H : Set ℕ).PairwiseDisjoint children := by
    intro q hq r hr hqr
    apply Finset.disjoint_left.mpr
    intro t hqt hrt
    obtain ⟨ht, x, hx, qx, tx⟩ := Finset.mem_filter.mp hqt
    obtain ⟨_, y, hy, ry, ty⟩ := Finset.mem_filter.mp hrt
    have eq := pred hx hy (Hsub ht) tx ty
    exact hqr (uniqueRoot hq hr qx (eq ▸ ry))
  let carriers := fun p => S.filter (fun x => p ∣ d x)
  let marks := Finset.range (L + 1) ∪ P.biUnion carriers
  let hit := H.filter (fun q => ∃ x ∈ marks, reach q x)
  have hcost : hit.card ≤ cost := by
    have hcount (p : ℕ) (hp : p ∈ P) : (carriers p).card ≤ c.factorization p + 1 := by
      have h := budget (Finset.mem_filter.mp hp).2
      change (carriers p).card ≤ _ at h
      split_ifs at h <;> omega
    calc
      hit.card ≤ marks.card := marked_roots_le uniqueRoot
      _ ≤ (Finset.range (L + 1)).card + (P.biUnion carriers).card := Finset.card_union_le _ _
      _ ≤ (L + 1) + ∑ p ∈ P, (carriers p).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ cost := Nat.add_le_add_left (Finset.sum_le_sum hcount) _

  have clean {q : ℕ} (hq : q ∈ H) (away : q ∉ hit) {B : ℕ} (hB : B ≤ L) : good B q := by
    intro x hx qx
    have noMark : x ∉ marks := fun h => away (Finset.mem_filter.mpr ⟨hq, x, h, qx⟩)
    have large : L < x := by
      by_contra! h
      exact noMark (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    refine ⟨lt_of_le_of_lt hB large, ?_⟩
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have big : L < p := by
      by_contra! h
      have pm : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pp⟩
      exact noMark (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, pm, Finset.mem_filter.mpr ⟨hx, pd⟩⟩))
    refine ⟨?_, lt_of_le_of_lt hB big⟩
    have hmul := pd.trans ((Finset.dvd_prod_of_mem d hx).trans demands)
    rcases pp.prime.dvd_or_dvd hmul with pc | product
    · have := Nat.le_of_dvd hc.pos pc
      dsimp [L] at big
      omega
    · obtain ⟨y, hy, py⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp product
      exact ((Nat.prime_dvd_prime_iff_eq pp (primeS y hy)).mp py).symm ▸ hy
  have hasChild {q : ℕ} (hq : q ∈ H) (g : good B₁ q) (none : ¬ mersenne q) :
      (children q).Nonempty := by
    let V := S.filter (reach q)
    have ne : V.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Hsub hq, .refl⟩⟩
    let x := V.min' ne
    have hx : x ∈ V := Finset.min'_mem V ne
    obtain ⟨xs, qx⟩ := Finset.mem_filter.mp hx
    have dx : d x ≠ 1 := fun h => none ⟨x, xs, qx, h⟩
    let p := (d x).minFac
    have pd : p ∣ d x := Nat.minFac_dvd _
    have pf : p ∈ (d x).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime dx, pd, nonzero x xs⟩
    have ps := ((g x xs qx).2 p pf).1
    by_cases ph : p ∈ H
    · exact ⟨p, Finset.mem_filter.mpr ⟨ph, x, xs, qx, pd⟩⟩
    · have xp : edge x p := ⟨xs, ps, pd, ph⟩
      have pv : p ∈ V := Finset.mem_filter.mpr ⟨ps, qx.tail xp⟩
      have lower : x ≤ p := Finset.min'_le _ _ pv
      exact (not_lt_of_ge lower (shift_factor_lt (primeS x xs)
        (Finset.mem_Icc.mp (hinterval xs)).1 pd)).elim
  have covered (q : ℕ) (hq : q ∈ H) : q ∈ hit ∪ leaves ∨
      q ∈ unary ∧ (children q).card = 1 ∨ 2 ≤ (children q).card := by
    by_cases hhit : q ∈ hit
    · exact Or.inl (Finset.mem_union_left _ hhit)
    have g₁ := clean hq hhit (show B₁ ≤ L by dsimp [L]; omega)
    by_cases hm' : mersenne q
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, g₁, hm'⟩))
    have pos := Finset.card_pos.mpr (hasChild hq g₁ hm')
    by_cases one : (children q).card = 1
    · have g₂ := clean hq hhit (show B₂ ≤ L by dsimp [L]; omega)
      exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨hq, g₂, hm', one⟩, one⟩)
    · exact Or.inr (Or.inr (by omega))
  have total := count_regions children (fun _ _ => Finset.filter_subset ..) disj
    (hit ∪ leaves) unary covered
  have hunion := Finset.card_union_le hit leaves
  change H.card ≤ 2 * (cost + K₁) + K₂
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R3_H2_R1


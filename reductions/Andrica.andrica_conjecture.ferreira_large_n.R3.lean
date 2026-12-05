import FormalConjectures.Wikipedia.Andrica
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Andrica's inequality and empty intervals on the square-root scale

The unconditional results include an exact integer test for an individual gap
and density zero for the indices that fail this test. For the eventual theorem,
we isolate a sufficient bound on the number of empty intervals of length m.
The packing statement H2 is proved below. The estimate H1 remains open.
-/

open Filter
open scoped Topology BigOperators

namespace OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3

/-- On the square scale, fewer than m length-m intervals in this block are prime-free. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    ((Finset.Icc (m ^ 2) (4 * m ^ 2)).filter (fun x =>
      (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card < m

/-- A long empty interval packs at least m empty windows into the block. -/
def H2 : Prop :=
  ∀ m p q : ℕ, 1 ≤ m → m ^ 2 ≤ p → p < (m + 1) ^ 2 → p + 2 * m ≤ q →
    (∀ a : ℕ, p < a → a < q → ¬ a.Prime) →
    m ≤ ((Finset.Icc (m ^ 2) (4 * m ^ 2)).filter (fun x =>
      (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card

/-- Beyond every index, some consecutive primes satisfy Andrica's inequality. -/
theorem frequently_sqrt_prime_gap_lt_one (N : ℕ) :
    ∃ n ≥ N, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  by_contra! h
  have growth (k : ℕ) : (k : ℝ) ≤ Real.sqrt ((k + N).nth Nat.Prime) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := h (k + N) (by omega)
      rw [Nat.succ_add, Nat.cast_succ]
      change _ ≤ Real.sqrt ((k + N + 1).nth Nat.Prime)
      linarith
  have major : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have small : Summable (fun k : ℕ ↦ 1 / (((k + (N + 1)).nth Nat.Prime : ℕ) : ℝ)) := by
    apply major.of_nonneg_of_le (fun _ ↦ by positivity)
    intro k
    have hg := growth (k + 1)
    rw [show k + 1 + N = k + (N + 1) by omega] at hg
    apply one_div_le_one_div_of_le (by positivity)
    calc
      ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt ((k + (N + 1)).nth Nat.Prime)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hg 2
      _ = _ := Real.sq_sqrt (by positivity)
  have summ : Summable (fun k : ℕ ↦ 1 / (k.nth Nat.Prime : ℝ)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k.nth Nat.Prime : ℝ)) (N + 1)).mp small
  have inj : Function.Injective (fun p : Nat.Primes ↦ Nat.count Nat.Prime p.val) := by
    intro p q eq
    apply Subtype.ext
    simpa [Nat.nth_count p.prop, Nat.nth_count q.prop] using congrArg (Nat.nth Nat.Prime) eq
  apply Nat.Primes.not_summable_one_div
  exact (summ.comp_injective inj).congr fun p ↦ by simp [Nat.nth_count p.prop]

/-- This strict integer test also handles the first pair of primes, 2 and 3. -/
theorem sqrt_gap_iff_sq_gap (p q : ℕ) (hpq : p < q) :
    Real.sqrt q - Real.sqrt p < 1 ↔ (q - p - 1) ^ 2 < 4 * p := by
  let g := q - p - 1
  have hsum : q = p + g + 1 := by dsimp [g]; omega
  have hsumR : (q : ℝ) = (p : ℝ) + (g : ℝ) + 1 := by exact_mod_cast hsum
  have hs := Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
  change _ ↔ g ^ 2 < 4 * p
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  have hg : (0 : ℝ) ≤ (g : ℝ) / 2 := by positivity
  constructor
  · intro h
    have hhalf : (g : ℝ) / 2 < Real.sqrt p := by nlinarith
    have hsq := (Real.lt_sqrt hg).1 hhalf
    have hreal : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by nlinarith
    exact_mod_cast hreal
  · intro h
    have hreal : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast h
    have hhalf := (Real.lt_sqrt (y := (p : ℝ)) hg).2 (by nlinarith)
    nlinarith

/-- The original eventual target is equivalent to an eventual inequality in naturals. -/
theorem eventual_sqrt_gap_iff_sq_gap :
    (∀ᶠ n in Filter.atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1) ↔
      ∀ᶠ n in Filter.atTop, ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 <
        4 * n.nth Nat.Prime := by
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun n =>
    sqrt_gap_iff_sq_gap _ _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))

/-- Integer square roots give the boundary for half an even prime gap. -/
lemma halfGap_lt_iff_sqrt_cutoff (p k : ℕ) (hp : 0 < p) :
    k * (k - 1) < p ↔
      k ≤ p.sqrt ∨ (k = p.sqrt + 1 ∧ p.sqrt * (p.sqrt + 1) < p) := by
  let m := p.sqrt
  change k * (k - 1) < p ↔ k ≤ m ∨ (k = m + 1 ∧ m * (m + 1) < p)
  have lower : m * m ≤ p := Nat.sqrt_le p
  have upper : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  constructor
  · intro h
    by_cases hk : k ≤ m
    · exact Or.inl hk
    · have hkm : k ≤ m + 1 := by
        by_contra! hbig
        have ha : m + 1 ≤ k := by omega
        have hb : m + 1 ≤ k - 1 := by omega
        have hprod := Nat.mul_le_mul ha hb
        omega
      have heq : k = m + 1 := by omega
      refine Or.inr ⟨heq, ?_⟩
      simpa [heq, Nat.mul_comm] using h
  · rintro (hk | ⟨rfl, h⟩)
    · cases k with
      | zero => simpa using hp
      | succ k =>
        have hkm : k < m := by omega
        have hm : 0 < m := by omega
        have hprod := lt_of_le_of_lt (Nat.mul_le_mul_right k hk)
          (Nat.mul_lt_mul_of_pos_left hkm hm)
        simpa using lt_of_lt_of_le hprod lower
    · simpa [Nat.mul_comm] using h

lemma sqrt_gap_iff_halfGap_lt (p k : ℕ) (hp : 0 < p) :
    Real.sqrt ((p + 2 * k : ℕ) : ℝ) - Real.sqrt (p : ℝ) < 1 ↔ k * (k - 1) < p := by
  cases k with
  | zero => simp [hp]
  | succ n =>
    simp only [Nat.succ_sub_one]
    have hp0 : 0 ≤ (p : ℝ) := by positivity
    have hsq := Real.sq_sqrt hp0
    have hpos : 0 < Real.sqrt (p : ℝ) + 1 := by positivity
    rw [sub_lt_iff_lt_add', Real.sqrt_lt' hpos]
    push_cast
    calc
      _ ↔ (n : ℝ) + 1 / 2 < Real.sqrt p := by constructor <;> intro h <;> nlinarith only [h, hsq]
      _ ↔ ((n : ℝ) + 1 / 2) ^ 2 < p := Real.lt_sqrt (by positivity)
      _ ↔ (n + 1) * n < p := by
        constructor
        · intro h
          exact_mod_cast (show ((n : ℝ) + 1) * n < p by nlinarith only [h])
        · intro h
          have h' : ((n : ℝ) + 1) * n + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt h
          nlinarith only [h']

lemma sqrt_gap_iff_sqrt_cutoff (p k : ℕ) (hp : 0 < p) :
    Real.sqrt ((p + 2 * k : ℕ) : ℝ) - Real.sqrt (p : ℝ) < 1 ↔
      k ≤ p.sqrt ∨ (k = p.sqrt + 1 ∧ p.sqrt * (p.sqrt + 1) < p) :=
  (sqrt_gap_iff_halfGap_lt p k hp).trans (halfGap_lt_iff_sqrt_cutoff p k hp)

/-- Among the first n gaps between consecutive primes, the fraction with
square-root gap at least one tends to zero. -/
lemma andrica_exception_density_zero :
    Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter (fun k ↦
        1 ≤ Real.sqrt ((k + 1).nth Nat.Prime) - Real.sqrt (k.nth Nat.Prime))).card : ℝ) / n)
      atTop (𝓝 0) := by
  let exceptionCount (n : ℕ) : ℕ := ((Finset.range n).filter (fun k ↦
    1 ≤ Real.sqrt ((k + 1).nth Nat.Prime) - Real.sqrt (k.nth Nat.Prime))).card
  change Tendsto (fun n : ℕ ↦ (exceptionCount n : ℝ) / n) atTop (𝓝 0)
  -- Each exceptional gap consumes at least one unit of the total square-root increase.
  have exceptionCount_le (n : ℕ) :
      (exceptionCount n : ℝ) ≤ Real.sqrt (n.nth Nat.Prime) - Real.sqrt 2 := by
    induction n with
    | zero => simp [exceptionCount]
    | succ n ih =>
      have inc : Real.sqrt (n.nth Nat.Prime) ≤ Real.sqrt ((n + 1).nth Nat.Prime) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)).le
      by_cases h : 1 ≤ Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime)
      · have hcount : exceptionCount (n+1) = exceptionCount n + 1 := by
          simp [exceptionCount, Finset.range_add_one, Finset.filter_insert, h]
        rw [hcount, Nat.cast_add, Nat.cast_one]
        linarith
      · have hcount : exceptionCount (n+1) = exceptionCount n := by
          simp [exceptionCount, Finset.range_add_one, Finset.filter_insert, h]
        rw [hcount]
        linarith
  -- Chebyshev gives a lower bound for the number of primes up to the last endpoint.
  have exceptionFraction_le {n : ℕ} (hn : 1 ≤ n) :
      (exceptionCount n : ℝ) / n ≤ (4 / Real.log 2) *
        (Real.log (n.nth Nat.Prime) / Real.sqrt (n.nth Nat.Prime)) := by
    let p : ℕ := n.nth Nat.Prime
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (show 2 ≤ p from (Nat.le_add_left 2 n).trans (Nat.add_two_le_nth_prime n))
    have hp : (0 : ℝ) < p := by linarith
    have hl := Real.log_pos (show (1 : ℝ) < p by linarith)
    have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have hcount : Nat.primeCounting p = n+1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
    have hpi := (Chebyshev.psi_ge p).trans (Chebyshev.psi_le_primeCounting_mul_log p)
    rw [hcount, Nat.cast_add, Nat.cast_one] at hpi
    have hpadd : Real.log ((p:ℝ) + 1) ≤ 2 * Real.log p := by
      calc
        _ ≤ Real.log ((p:ℝ) * p) := Real.log_le_log (by linarith) (by nlinarith [sq_nonneg ((p:ℝ)-1)])
        _ = _ := by rw [Real.log_mul hp.ne' hp.ne']; ring
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0:ℝ) < n := by linarith
    have hpbound : (p:ℝ) * Real.log 2 ≤ 4 * (n:ℝ) * Real.log p := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnR) hl.le]
    have hs := Real.sqrt_pos.2 hp
    calc
      (exceptionCount n : ℝ) / n ≤ Real.sqrt p / n := by
        exact div_le_div_of_nonneg_right ((exceptionCount_le n).trans (sub_le_self _ (Real.sqrt_nonneg _))) hnpos.le
      _ ≤ (4 * Real.log p) / (Real.sqrt p * Real.log 2) := by
        rw [div_le_div_iff₀ hnpos (mul_pos hs hl2)]
        calc
          Real.sqrt p * (Real.sqrt p * Real.log 2) = (p:ℝ) * Real.log 2 := by
            rw [← mul_assoc, Real.mul_self_sqrt hp.le]
          _ ≤ _ := by linarith
      _ = _ := by ring
  have hp : Tendsto (fun n : ℕ ↦ (n.nth Nat.Prime : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  apply squeeze_zero' (Eventually.of_forall (fun n : ℕ ↦ by positivity))
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn ↦ exceptionFraction_le hn)
  simpa using (hlim.comp hp).const_mul (4 / Real.log 2)

/-- All m starts from p through p + m - 1 give prime-free windows. -/
lemma packing_windows : H2 := by
  intro m p q hm hlo hhi hgap hno
  have hm2 : m ≤ m ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left m hm
  have sub : Finset.Ico p (p + m) ⊆ (Finset.Icc (m ^ 2) (4 * m ^ 2)).filter
      (fun x => (Finset.Ioc x (x + m)).filter Nat.Prime = ∅) := by
    intro x hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hlo hxlo, ?_⟩, ?_⟩
    · nlinarith
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hin, hprime⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ioc.mp hin
      exact hno a (by omega) (by omega) hprime
  simpa using Finset.card_le_card sub

/-- A fourth-moment estimate on the centered prime weights suffices for the
exception count at this scale. Each empty window contributes exactly m^4. -/
lemma empty_windows_lt_of_fourth_moment (m : ℕ) (hm : 0 < m)
    (h : (∑ x ∈ Finset.Icc (m ^ 2) (4 * m ^ 2),
      ((∑ p ∈ (Finset.Ioc x (x + m)).filter Nat.Prime, Real.log p) - (m : ℝ)) ^ 4) <
      (m : ℝ) ^ 5) :
    ((Finset.Icc (m ^ 2) (4 * m ^ 2)).filter (fun x =>
      (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card < m := by
  let block := Finset.Icc (m ^ 2) (4 * m ^ 2)
  let window (x : ℕ) := (Finset.Ioc x (x + m)).filter Nat.Prime
  let empty := block.filter (fun x => window x = ∅)
  let loss (x : ℕ) := ((∑ p ∈ window x, Real.log p) - (m : ℝ)) ^ 4
  have hterm (x : ℕ) (hx : x ∈ empty) : loss x = (m : ℝ) ^ 4 := by
    have he : window x = ∅ := (Finset.mem_filter.mp hx).2
    simp [loss, he]
    ring
  have bound : (empty.card : ℝ) * (m : ℝ) ^ 4 ≤ ∑ x ∈ block, loss x := calc
    _ = ∑ x ∈ empty, (m : ℝ) ^ 4 := by simp
    _ = ∑ x ∈ empty, loss x := Finset.sum_congr rfl fun x hx => (hterm x hx).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => by dsimp [loss]; positivity)
  have hlt : (empty.card : ℝ) * (m : ℝ) ^ 4 < (m : ℝ) * (m : ℝ) ^ 4 :=
    (bound.trans_lt h).trans_eq (by ring)
  have hp : 0 < (m : ℝ) ^ 4 := by positivity
  exact_mod_cast (mul_lt_mul_iff_left₀ hp).mp hlt

theorem main : H1 → H2 → type_of% @Andrica.andrica_conjecture.ferreira_large_n := by
  intro hcount hpack
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hcount
  filter_upwards [Filter.eventually_ge_atTop ((M + 1) ^ 2)] with n hn
  let p := n.nth Nat.Prime
  let q := (n + 1).nth Nat.Prime
  let m := p.sqrt
  have hnp : n ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  have hm : M + 1 ≤ m := Nat.le_sqrt'.2 (hn.trans hnp)
  have hlo : m ^ 2 ≤ p := Nat.sqrt_le' p
  have hhi : p < (m + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hempty (a : ℕ) (hpa : p < a) (haq : a < q) : ¬ a.Prime := by
    intro ha
    exact (not_le_of_gt hpa) (Nat.le_nth_of_lt_nth_succ haq ha)
  have hshort : q < p + 2 * m := by
    by_contra! hlong
    exact (not_le_of_gt (hM m (by omega))) (hpack m p q (by omega) hlo hhi hlong hempty)
  change Real.sqrt q - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add', Real.sqrt_lt' (by positivity)]
  have hqs : (q : ℝ) < p + 2 * (m : ℝ) := by exact_mod_cast hshort
  have hms : (m : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by exact_mod_cast hlo)
  nlinarith only [hqs, hms, Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- The window-count estimate alone suffices for eventual Andrica. -/
lemma eventual_andrica_of_window_count (h : H1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 :=
  main h packing_windows

/-!
# Local estimates for eventual Andrica

For consecutive primes p and q, the target is √q − √p < 1 for every
sufficiently large p. For m ≥ 1, let E(m) count integer starts x in
[m², m² + 3m − 1] for which (x, x + m] contains no prime.

The finite lemmas below connect E(m) to the target, to local prime-count
moments, and to the lengths of gaps intersecting the strip.

## Consequences of Järviniemi's estimates

For each ε > 0, the number of m in [M, 2M) with E(m) > 0 is
O_ε(M^(0.14 + ε)). To see this, choose one empty window (x, x + m] for each
such m. Since m ≤ √x < m + 2, the extended interval (x, x + √x] contains at
most one prime, at x + m + 1. Its right endpoint is below (m + 2)², so the
closed test intervals for distinct scales of the same parity are disjoint.
For large M, all starts are in the three dyadic ranges beginning at M², 2M²,
and 4M². On each [X, 2X], one prime is below the positive threshold
d′√x / log X of Theorem 3.2. With c = 1/2 and ν = ε/2, that theorem bounds
each of the six families by O_ε(X^(0.07 + ν)). Since X ≤ 4M², the claim follows.

If there are K exceptional scales, the other M − K scales split into at most
K + 1 consecutive runs. Some run therefore has length at least (M − K)/(K + 1),
which is ≫_ε M^(0.86 − ε) for 0 < ε < 0.86 and large M. Every prime p in a
square band belonging to that run has a prime in (p, p + m], by taking x = p.
Thus every consecutive-prime pair starting in those bands satisfies Andrica.

There is a direct count for prime pairs as well. If p is in [X, 2X], q is the
next prime and √q − √p ≥ 1, then q − p ≥ 2√X + 1. By Theorem 1.1 the total
length of gaps of size at least √X starting in this range is O_ε(X^(0.57 + ε)).
Dividing gives O_ε(X^(0.07 + ε)) exceptional pairs.

The analytic inputs to these two deductions are external to this Lean file.
Both upper bounds allow infinitely many exceptions. Whether E(m) < m for
every sufficiently large m remains open here.

O. Järviniemi, *On large differences between consecutive primes*, Theorems 1.1
and 3.2, https://arxiv.org/abs/2212.10965.
-/

section

open Filter

namespace AndricaLocalWindows

/-- If a length-m window starting in [p, p + m) contains a prime and m² ≤ p,
then the next prime q satisfies √q − √p < 1. -/
lemma andrica_of_occupied_start {n m : ℕ} (hlo : m ^ 2 ≤ n.nth Nat.Prime)
    (occupied : ∃ x ∈ Finset.Ico (n.nth Nat.Prime) (n.nth Nat.Prime + m),
      ((Finset.Ioc x (x + m)).filter Nat.Prime).Nonempty) :
    Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  let p := n.nth Nat.Prime
  let q := (n + 1).nth Nat.Prime
  obtain ⟨x, hx, a, ha⟩ := occupied
  change x ∈ Finset.Ico p (p + m) at hx
  obtain ⟨hpx, hxp⟩ := Finset.mem_Ico.mp hx
  obtain ⟨ha', hprime⟩ := Finset.mem_filter.mp ha
  obtain ⟨hxa, hax⟩ := Finset.mem_Ioc.mp ha'
  have hqa : q ≤ a := by
    by_contra! h
    exact (not_le_of_gt (hpx.trans_lt hxa)) (Nat.le_nth_of_lt_nth_succ h hprime)
  have hshort : q < p + 2 * m := by omega
  change Real.sqrt q - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add', Real.sqrt_lt' (by positivity)]
  have hqs : (q : ℝ) < p + 2 * (m : ℝ) := by exact_mod_cast hshort
  have hms : (m : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by exact_mod_cast hlo)
  nlinarith only [hqs, hms, Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- It suffices that some length-m window starting among the first m integers
from each prime in the square band contains a prime. -/
lemma eventual_andrica_of_occupied_start
    (h : ∀ᶠ m : ℕ in atTop, ∀ p : ℕ, p.Prime → m ^ 2 ≤ p → p < (m + 1) ^ 2 →
      ∃ x ∈ Finset.Ico p (p + m), ((Finset.Ioc x (x + m)).filter Nat.Prime).Nonempty) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((M + 1) ^ 2)] with n hn
  let p := n.nth Nat.Prime
  let m := p.sqrt
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hnp : n ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  have hm : M + 1 ≤ m := Nat.le_sqrt'.2 (hn.trans hnp)
  have hlo : m ^ 2 ≤ p := Nat.sqrt_le' p
  have hhi : p < (m + 1) ^ 2 := Nat.lt_succ_sqrt' p
  exact andrica_of_occupied_start hlo (hM m (by omega) p hp hlo hhi)

/-- The packing argument uses only 3m starts, from m² to m² + 3m−1 inclusive. -/
theorem eventual_andrica_of_local_window_count
    (h : ∀ᶠ m : ℕ in atTop,
      ((Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter (fun x =>
        (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card < m) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  apply eventual_andrica_of_occupied_start
  filter_upwards [h] with m hcount
  intro p _ hlo hhi
  by_contra hn
  have htop : p ≤ m ^ 2 + 2 * m := by nlinarith
  have sub : Finset.Ico p (p + m) ⊆ (Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter
      (fun x => (Finset.Ioc x (x + m)).filter Nat.Prime = ∅) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.trans hl, by omega⟩, ?_⟩
    exact Finset.not_nonempty_iff_eq_empty.mp (fun hne => hn ⟨x, hx, hne⟩)
  have hcard := Finset.card_le_card sub
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  omega

/-- A different sufficient hypothesis samples just the starts m² + m and m² + 2m. -/
theorem eventual_andrica_of_two_occupied_windows
    (h : ∀ᶠ m : ℕ in atTop,
      ((Finset.Ioc (m ^ 2 + m) (m ^ 2 + 2 * m)).filter Nat.Prime).Nonempty ∧
      ((Finset.Ioc (m ^ 2 + 2 * m) (m ^ 2 + 3 * m)).filter Nat.Prime).Nonempty) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  apply eventual_andrica_of_occupied_start
  filter_upwards [h] with m hm
  intro p hp hlo hhi
  have hstrict : m ^ 2 < p := lt_of_le_of_ne hlo (fun e => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (e ▸ hp))
  have htop : p ≤ m ^ 2 + 2 * m := by nlinarith
  by_cases hleft : p ≤ m ^ 2 + m
  · refine ⟨m ^ 2 + m, Finset.mem_Ico.mpr ⟨hleft, by omega⟩, ?_⟩
    rw [show m ^ 2 + m + m = m ^ 2 + 2 * m by omega]
    exact hm.1
  · refine ⟨m ^ 2 + 2 * m, Finset.mem_Ico.mpr ⟨htop, by omega⟩, ?_⟩
    rw [show m ^ 2 + 2 * m + m = m ^ 2 + 3 * m by omega]
    exact hm.2

end AndricaLocalWindows

end

section

open scoped BigOperators

namespace AndricaLocalWindows

/-- On the strip of 3m starts, two integer moments suffice to show that fewer than
m prime windows are empty. The window count is the number of primes in (x,x + m]. -/
lemma local_empty_lt_of_two_moments (m : ℕ) (hm : 0 < m)
    (h : let B := Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)
         let A := fun x => ((Finset.Ioc x (x + m)).filter Nat.Prime).card
         2 * m * (∑ x ∈ B, (A x) ^ 2) < (∑ x ∈ B, A x) ^ 2) :
    ((Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter (fun x =>
      (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card < m := by
  let B := Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)
  let W (x : ℕ) := (Finset.Ioc x (x + m)).filter Nat.Prime
  let A (x : ℕ) := (W x).card
  let support := B.filter fun x => A x ≠ 0
  let empty := B.filter fun x => W x = ∅
  change 2 * m * (∑ x ∈ B, (A x) ^ 2) < (∑ x ∈ B, A x) ^ 2 at h
  have hsum : ∑ x ∈ support, A x = ∑ x ∈ B, A x := Finset.sum_filter_ne_zero _
  have hsquares : (∑ x ∈ support, (A x) ^ 2) ≤ ∑ x ∈ B, (A x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have cs : (∑ x ∈ support, A x) ^ 2 ≤ support.card * ∑ x ∈ support, (A x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hs : 2 * m < support.card := by
    by_contra! hsmall
    rw [← hsum] at h
    exact h.not_ge (cs.trans (Nat.mul_le_mul hsmall hsquares))
  have size : B.card = 3 * m := by
    rw [show B = Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1) by rfl, Nat.card_Icc]
    omega
  have partition : empty.card + support.card = B.card := by
    simpa [empty, support, A] using B.card_filter_add_card_filter_not (fun x => W x = ∅)
  change empty.card < m
  omega

end AndricaLocalWindows

end

section

open Finset
open scoped BigOperators

namespace Andrica

/-- Count all prime-free windows (x,x + m] for L ≤ x ≤ U. For consecutive primes
p and q, the possible starts form [max(L,p), min(U + 1,q-m)), so subtraction in
the naturals both clips the boundary gaps and discards gaps of length at most m. -/
theorem empty_window_count_eq_gap_tail (L U m : ℕ) (hL : 2 ≤ L) :
    ((Icc L U).filter fun x ↦ (Ioc x (x + m)).filter Nat.Prime = ∅).card =
      ∑ k ∈ range U.primeCounting,
        (min (U + 1) ((k + 1).nth Nat.Prime - m) - max L (k.nth Nat.Prime)) := by
  let starts := (Icc L U).filter fun x ↦ (Ioc x (x + m)).filter Nat.Prime = ∅
  have rank (x k : ℕ) : k < x.primeCounting ↔ k.nth Nat.Prime ≤ x := by
    simpa [Nat.primeCounting, Nat.primeCounting'] using
      (Nat.lt_nth_iff_count_lt (a := k) (b := x + 1) Nat.infinite_setOfPred_prime)
  have region {x k : ℕ} (hx : 2 ≤ x) :
      x.primeCounting - 1 = k ↔ k.nth Nat.Prime ≤ x ∧ x < (k + 1).nth Nat.Prime := by
    have hpos : x.primeCounting ≠ 0 := by
      intro hz
      have := Nat.primeCounting_eq_zero_iff.mp hz
      omega
    have h₁ := rank x k
    have h₂ := rank x (k + 1)
    omega
  have window {x k : ℕ} (hl : k.nth Nat.Prime ≤ x) (hu : x < (k + 1).nth Nat.Prime) :
      (Ioc x (x + m)).filter Nat.Prime = ∅ ↔ x + m < (k + 1).nth Nat.Prime := by
    rw [eq_empty_iff_forall_notMem]
    constructor
    · intro he
      by_contra! h
      exact he _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu, h⟩, Nat.prime_nth_prime _⟩)
    · intro h a ha
      obtain ⟨hi, hp⟩ := mem_filter.mp ha
      obtain ⟨hx, hm⟩ := mem_Ioc.mp hi
      have := Nat.le_nth_of_lt_nth_succ (hm.trans_lt h) hp
      omega
  have mapsto (x : ℕ) (hx : x ∈ starts) : x.primeCounting - 1 ∈ range U.primeCounting := by
    obtain ⟨hxL, hxU⟩ := mem_Icc.mp (mem_filter.mp hx).1
    have hpos : 0 < x.primeCounting := (rank x 0).2 (by simpa using hL.trans hxL)
    have := Nat.monotone_primeCounting hxU
    exact mem_range.mpr (by omega)
  change starts.card = _
  rw [card_eq_sum_card_fiberwise mapsto]
  apply sum_congr rfl
  intro k _
  have fiber : (starts.filter fun x ↦ x.primeCounting - 1 = k) =
        Ico (max L (k.nth Nat.Prime)) (min (U + 1) ((k + 1).nth Nat.Prime - m)) := by
    ext x
    simp only [starts, mem_filter, mem_Icc, mem_Ico, max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨⟨hl,hu⟩,he⟩,hk⟩
      obtain ⟨hp,hq⟩ := (region (hL.trans hl)).1 hk
      have := (window hp hq).1 he
      exact ⟨⟨hl,hp⟩, by omega⟩
    · rintro ⟨⟨hl,hp⟩,hu,hq⟩
      have hnext : x + m < (k + 1).nth Nat.Prime := by omega
      have hq' : x < (k + 1).nth Nat.Prime := by omega
      exact ⟨⟨⟨hl,by omega⟩,(window hp hq').2 hnext⟩,(region (hL.trans hl)).2 ⟨hp,hq'⟩⟩
  rw [fiber, Nat.card_Ico]

/-- A simpler upper bound sums only the excess lengths of gaps that can
contribute an empty window starting in the block. -/
theorem empty_window_count_le_local_excess (L U m : ℕ) (hL : 2 ≤ L) :
    ((Icc L U).filter fun x ↦ (Ioc x (x + m)).filter Nat.Prime = ∅).card ≤
      ∑ k ∈ (range U.primeCounting).filter (fun k ↦
        max L (k.nth Nat.Prime) + m < (k + 1).nth Nat.Prime),
        ((k + 1).nth Nat.Prime - k.nth Nat.Prime - m) := by
  rw [empty_window_count_eq_gap_tail L U m hL, sum_filter]
  apply sum_le_sum
  intro k _
  split <;> omega

end Andrica

end

section

namespace AndricaLocalWindows

/-- The square-root window at a start in the strip adds at most one integer. -/
lemma sqrt_le_succ_of_local_start (m x : ℕ) (hx : x ≤ m ^ 2 + 3 * m - 1) :
    x.sqrt ≤ m + 1 := by
  have htop : x ≤ m ^ 2 + 3 * m := hx.trans (Nat.sub_le _ _)
  have hs : x.sqrt < m + 2 := Nat.sqrt_lt'.2 (by nlinarith)
  omega

/-- All endpoints of the extended windows lie below the second following square. -/
lemma extended_end_lt_next_square (m x : ℕ) (hx : x ≤ m ^ 2 + 3 * m - 1) :
    x + x.sqrt < (m + 2) ^ 2 := by
  have hsum := Nat.add_le_add (hx.trans (Nat.sub_le _ _)) (sqrt_le_succ_of_local_start m x hx)
  calc
    x + x.sqrt ≤ (m ^ 2 + 3 * m) + (m + 1) := hsum
    _ < (m + 2) ^ 2 := by nlinarith

/-- If the short window is empty, the only possible prime in the extended
window is the new right endpoint x + m + 1. -/
lemma prime_count_le_one_of_empty_local_window (m x : ℕ) (hx : x ≤ m ^ 2 + 3 * m - 1)
    (empty : (Finset.Ioc x (x + m)).filter Nat.Prime = ∅) :
    ((Finset.Ioc x (x + x.sqrt)).filter Nat.Prime).card ≤ 1 := by
  have hs := sqrt_le_succ_of_local_start m x hx
  have subset : (Finset.Ioc x (x + x.sqrt)).filter Nat.Prime ⊆ {x + m + 1} := by
    intro p hp
    obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hxp, hpEnd⟩ := Finset.mem_Ioc.mp hpI
    have hnot : ¬ p ≤ x + m := by
      intro hpm
      have hin : p ∈ (Finset.Ioc x (x + m)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxp, hpm⟩, hprime⟩
      simp [empty] at hin
    apply Finset.mem_singleton.mpr
    omega
  simpa using Finset.card_le_card subset

end AndricaLocalWindows

end

section

open Finset

namespace Andrica

/-- If every disjoint family of square-root windows containing at most one
prime has at most K members, at most 2K local scales admit an empty window. -/
theorem sparse_scales_of_disjoint_families (M K : ℕ)
    (hpack : ∀ t : Finset ℕ,
      (∀ x ∈ t, x ∈ Icc (M ^ 2) (4 * M ^ 2 + 6 * M) ∧
        ((Ioc x (x + x.sqrt)).filter Nat.Prime).card ≤ 1) →
      (t : Set ℕ).PairwiseDisjoint (fun x ↦ Icc x (x + x.sqrt)) → t.card ≤ K) :
    ((Ico M (2 * M)).filter fun m ↦
       ((Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter fun x ↦ (Ioc x (x + m)).filter Nat.Prime = ∅).Nonempty).card
      ≤ 2 * K := by
  classical
  let windows (m : ℕ) := (Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter fun x ↦
    (Ioc x (x + m)).filter Nat.Prime = ∅
  let scales := (Ico M (2 * M)).filter fun m ↦ (windows m).Nonempty
  change scales.card ≤ 2 * K
  have pick (m : ℕ) : ∃ x : ℕ, m ∈ scales → x ∈ windows m := by
    by_cases hm : m ∈ scales
    · obtain ⟨x, hx⟩ := (mem_filter.mp hm).2
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ False.elim (hm h)⟩
  choose f hf using pick
  have bounds (m : ℕ) (hm : m ∈ scales) :
      m ^ 2 ≤ f m ∧ f m + (f m).sqrt < (m + 2) ^ 2 ∧
      f m ∈ Icc (M ^ 2) (4 * M ^ 2 + 6 * M) ∧ ((Ioc (f m) (f m + (f m).sqrt)).filter Nat.Prime).card ≤ 1 := by
    obtain ⟨hMm, hmM⟩ := mem_Ico.mp (mem_filter.mp hm).1
    obtain ⟨hb, he⟩ := mem_filter.mp (hf m hm)
    obtain ⟨hl, hu⟩ := mem_Icc.mp hb
    have hu' := hu.trans (Nat.sub_le (m ^ 2 + 3 * m) 1)
    refine ⟨hl, AndricaLocalWindows.extended_end_lt_next_square m (f m) hu,
      mem_Icc.mpr ⟨(Nat.pow_le_pow_left hMm 2).trans hl, ?_⟩,
      AndricaLocalWindows.prime_count_le_one_of_empty_local_window m (f m) hu he⟩
    nlinarith only [Nat.pow_le_pow_left hmM.le 2, hmM.le, hu']
  have one_class (t : Finset ℕ) (ht : t ⊆ scales)
      (hpar : ∀ i ∈ t, ∀ j ∈ t, i % 2 = j % 2) : t.card ≤ K := by
    have sep {i j : ℕ} (hi : i ∈ t) (hj : j ∈ t) (hlt : i < j) : f i + (f i).sqrt < f j := by
      have he := hpar i hi j hj
      have hstep : i + 2 ≤ j := by omega
      exact ((bounds i (ht hi)).2.1.trans_le (Nat.pow_le_pow_left hstep 2)).trans_le (bounds j (ht hj)).1
    have inj : Set.InjOn f t := by
      intro i hi j hj he
      rcases lt_trichotomy i j with h | h | h
      · have := sep hi hj h
        omega
      · exact h
      · have := sep hj hi h
        omega
    rw [← card_image_of_injOn inj]
    apply hpack
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (bounds i (ht hi)).2.2
    · intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      have hn : i ≠ j := fun h ↦ hne (congrArg f h)
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨hil, hiu⟩ := mem_Icc.mp hz
      obtain ⟨hjl, hju⟩ := mem_Icc.mp hz'
      rcases lt_or_gt_of_ne hn with h | h
      · exact (sep hi hj h).not_ge (hjl.trans hiu)
      · exact (sep hj hi h).not_ge (hil.trans hju)
  rw [← card_filter_add_card_filter_not (s := scales) (fun m ↦ m % 2 = 0)]
  have he := one_class (scales.filter fun m ↦ m % 2 = 0) (filter_subset _ _)
    (fun _ hi _ hj ↦ (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have ho := one_class (scales.filter fun m ↦ ¬ m % 2 = 0) (filter_subset _ _) (by
    intro i hi j hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega)
  omega

end Andrica

end

section

open Finset

namespace Andrica

/-- Count exceptional scales in [M,2M) by counting the empty length-M windows
that they force. A starting point belongs to at most two of the scale blocks. -/
theorem dyadic_exception_count_le (M : ℕ) :
    M * ((Ico M (2 * M)).filter fun m ↦ m ≤
      ((Icc (m ^ 2) (m ^ 2 + 3 * m - 1)).filter fun x ↦ (Ioc x (x + m)).filter Nat.Prime = ∅).card).card ≤
    2 * ((Icc (M ^ 2) (4 * M ^ 2 + 6 * M)).filter fun x ↦ (Ioc x (x + M)).filter Nat.Prime = ∅).card := by
  let block (m : ℕ) := Icc (m ^ 2) (m ^ 2 + 3 * m - 1)
  let windows (m : ℕ) := (block m).filter fun x ↦ (Ioc x (x + m)).filter Nat.Prime = ∅
  let scales := (Ico M (2 * M)).filter fun m ↦ m ≤ (windows m).card
  let starts := (Icc (M ^ 2) (4 * M ^ 2 + 6 * M)).filter fun x ↦ (Ioc x (x + M)).filter Nat.Prime = ∅
  change M * scales.card ≤ 2 * starts.card
  rw [Nat.mul_comm M, Nat.mul_comm 2]
  apply card_mul_le_card_mul (fun m x : ℕ ↦ x ∈ block m)
  · intro m hm
    obtain ⟨hr, hmcount⟩ := mem_filter.mp hm
    obtain ⟨hMm, hm2M⟩ := mem_Ico.mp hr
    apply (hMm.trans hmcount).trans
    apply card_le_card
    intro x hx
    obtain ⟨hb, he⟩ := mem_filter.mp hx
    obtain ⟨hxlo, hxhi⟩ := mem_Icc.mp hb
    apply (mem_bipartiteAbove _).mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.pow_le_pow_left hMm 2).trans hxlo, ?_⟩, ?_⟩, hb⟩
    · have hsq := Nat.pow_le_pow_left hm2M.le 2
      have h := hxhi.trans (Nat.sub_le (m ^ 2 + 3 * m) 1)
      nlinarith only [hsq, hm2M.le, h]
    · apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hwindow, hprime⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hwindow
      exact eq_empty_iff_forall_notMem.mp he p
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, by omega⟩, hprime⟩)
  · intro x _
    refine (card_le_card (t := {x.sqrt - 1, x.sqrt}) ?_).trans card_le_two
    intro m hm
    obtain ⟨_, hb⟩ := (mem_bipartiteBelow _).mp hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hb
    have hlo := Nat.le_sqrt'.2 hl
    have hhi : x.sqrt < m + 2 := Nat.sqrt_lt'.2 (by
      have h := hu.trans (Nat.sub_le (m ^ 2 + 3 * m) 1)
      nlinarith only [h, Nat.zero_le m])
    simp only [mem_insert, mem_singleton]
    omega

end Andrica

end

section

open scoped BigOperators

namespace Andrica

/-- Each failure with smaller prime at least X contributes at least 2√X + 1
    to the total length of gaps of size at least √X. -/
theorem exceptional_card_mul_le_large_gap_mass (X : ℝ) (s : Finset ℕ)
    (lower : ∀ i ∈ s, X ≤ (i.nth Nat.Prime : ℝ)) :
    let p : ℕ → ℝ := fun i => i.nth Nat.Prime
    let gap := fun i => p (i + 1) - p i
    (((s.filter fun i => 1 ≤ Real.sqrt (p (i + 1)) - Real.sqrt (p i)).card : ℝ) *
      (2 * Real.sqrt X + 1)) ≤
      ∑ i ∈ s.filter (fun i => Real.sqrt X ≤ gap i), gap i := by
  dsimp only
  let p : ℕ → ℝ := fun i => i.nth Nat.Prime
  let gap (i : ℕ) := p (i + 1) - p i
  let bad := s.filter fun i => 1 ≤ Real.sqrt (p (i + 1)) - Real.sqrt (p i)
  let large := s.filter fun i => Real.sqrt X ≤ gap i
  change (bad.card : ℝ) * (2 * Real.sqrt X + 1) ≤ ∑ i ∈ large, gap i
  have pnonneg (i : ℕ) : 0 ≤ p i := Nat.cast_nonneg _
  have cost (i : ℕ) (hi : i ∈ bad) : 2 * Real.sqrt X + 1 ≤ gap i := by
    obtain ⟨his, hbad⟩ := Finset.mem_filter.mp hi
    have hs : Real.sqrt (p i) + 1 ≤ Real.sqrt (p (i + 1)) := by linarith
    have hsquare := pow_le_pow_left₀ (by positivity) hs 2
    have hX : Real.sqrt X ≤ Real.sqrt (p i) := Real.sqrt_le_sqrt (lower i his)
    unfold gap
    nlinarith only [hsquare, hX, Real.sq_sqrt (pnonneg i), Real.sq_sqrt (pnonneg (i + 1))]
  have included : bad ⊆ large := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, ?_⟩
    linarith only [cost i hi, Real.sqrt_nonneg X]
  calc
    _ = ∑ _i ∈ bad, (2 * Real.sqrt X + 1) := by simp [mul_add]
    _ ≤ ∑ i ∈ bad, gap i := Finset.sum_le_sum cost
    _ ≤ ∑ i ∈ large, gap i := Finset.sum_le_sum_of_subset_of_nonneg included
      (fun i hi _ => (Real.sqrt_nonneg X).trans (Finset.mem_filter.mp hi).2)

end Andrica

end

open Filter
open scoped BigOperators

namespace AndricaLocalWindows

/-- A strict second-moment bound gives eventual Andrica. The sums count primes
in the overlapping windows on a single strip of 3m starts. -/
theorem eventual_andrica_of_local_two_moments
    (moments : ∀ᶠ m : ℕ in atTop,
      let B := Finset.Icc (m ^ 2) (m ^ 2 + 3 * m - 1)
      let A := fun x => ((Finset.Ioc x (x + m)).filter Nat.Prime).card
      2 * m * (∑ x ∈ B, (A x) ^ 2) < (∑ x ∈ B, A x) ^ 2) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  apply eventual_andrica_of_local_window_count
  filter_upwards [moments, eventually_ge_atTop (1 : ℕ)] with m h hm
  exact local_empty_lt_of_two_moments m hm h

/-- The gap-tail sum clips both ends of the strip, including a gap that starts
before m². An eventual upper bound of m on this sum must be strict. -/
theorem eventual_andrica_of_local_gap_tail
    (tail : ∀ᶠ m : ℕ in atTop,
      let U := m ^ 2 + 3 * m - 1
      (∑ k ∈ Finset.range U.primeCounting,
        (min (U + 1) ((k + 1).nth Nat.Prime - m) - max (m ^ 2) (k.nth Nat.Prime))) < m) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  apply eventual_andrica_of_local_window_count
  filter_upwards [tail, eventually_ge_atTop (2 : ℕ)] with m h hm
  rw [Andrica.empty_window_count_eq_gap_tail _ _ _ (by simpa [pow_two] using hm.trans (Nat.le_mul_self m))]
  exact h

end AndricaLocalWindows

end OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3

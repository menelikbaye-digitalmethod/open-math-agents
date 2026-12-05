import FormalConjectures.OEIS.«111114»

/-!
# Counting upward crossings for A111114

For composite m+1, the denominator stays fixed. Any multiple of π(m) in the
numerator gap (p_m, p_{m+1}] gives a strict rise. If there are finitely many
descents, each subsequent rise consumes at least one unit of total growth.

At the dyadic endpoints, π(k² π(2^k)) ≥ 2^k gives a(2^k) ≤ k². The prime
number theorem predicts p_{2^k}/π(2^k) ~ (log 2)² k², so this upper bound
leaves slack. The other hypothesis is a distribution question about the
number of numerator gaps crossing the divisibility threshold.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_OeisA111114_conjecture_R2

open OeisA111114 Filter
open scoped Classical

private theorem rise_of_multiple_crossing {m t : ℕ}
    (hc : ¬(m + 1).Prime) (hpi : 0 < Nat.primeCounting m)
    (hl : Nat.nth Nat.Prime (m - 1) < t * Nat.primeCounting m)
    (hr : t * Nat.primeCounting m ≤ Nat.nth Nat.Prime m) : a m < a (m + 1) := by
  have hc' : Nat.primeCounting (m + 1) = Nat.primeCounting m := by
    change Nat.count Nat.Prime (m + 1 + 1) = Nat.count Nat.Prime (m + 1)
    rw [Nat.count_succ, if_neg hc, Nat.add_zero]
  unfold a
  rw [hc', Nat.add_sub_cancel]
  exact (Nat.div_lt_iff_lt_mul hpi).mpr hl |>.trans_le ((Nat.le_div_iff_mul_le hpi).mpr hr)

private theorem count_rises_le_of_monotone_tail (f : ℕ → ℕ) (M : ℕ)
    (hm : ∀ n, M ≤ n → f n ≤ f (n + 1)) (N : ℕ) :
    ((Finset.range N).filter (fun n => f n < f (n + 1))).card ≤ M + f N := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : M ≤ n
    · have hfn := hm n hn
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : f n < f (n + 1)
      · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
        omega
      · rw [if_neg h]
        omega
    · have hc := Finset.card_filter_le (Finset.range (n + 1)) (fun j => f j < f (j + 1))
      simp only [Finset.card_range] at hc
      omega

/-- A dyadic prime-counting bound controlling the endpoint value. -/
def H1 : Prop := ∀ᶠ k : ℕ in atTop,
  2 ^ k ≤ Nat.primeCounting (k ^ 2 * Nat.primeCounting (2 ^ k))

/-- At arbitrarily large dyadic cutoffs, at least k²+k distinct composite-successor
numerator gaps contain a multiple of their unchanged denominator. -/
def H2 : Prop := ∃ᶠ k : ℕ in atTop, k ^ 2 + k ≤
  ((Finset.range (2 ^ k)).filter (fun m => 2 ≤ m ∧ ¬ (m + 1).Prime ∧
    ∃ t : ℕ, Nat.nth Nat.Prime (m - 1) < t * Nat.primeCounting m ∧
      t * Nat.primeCounting m ≤ Nat.nth Nat.Prime m)).card

theorem main : H1 → H2 → type_of% @OeisA111114.conjecture := by
  intro hcount hcross
  obtain ⟨K, hK⟩ := eventually_atTop.1 hcount
  apply frequently_atTop.2
  intro M
  by_contra! hmono
  obtain ⟨k, hk, hc⟩ := frequently_atTop.1 hcross (max K (M + 1))
  have hπ := hK k ((le_max_left K (M + 1)).trans hk)
  have hN : 0 < (2 : ℕ) ^ k := by positivity
  have hindex : 2 ^ k - 1 < Nat.count Nat.Prime (k ^ 2 * Nat.primeCounting (2 ^ k) + 1) := by
    change 2 ^ k ≤ Nat.count Nat.Prime (k ^ 2 * Nat.primeCounting (2 ^ k) + 1) at hπ
    omega
  have hnum := Nat.nth_lt_of_lt_count hindex
  have hquot : a (2 ^ k) ≤ k ^ 2 := by
    unfold a
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact Nat.le_of_lt_succ hnum
  have hrises := count_rises_le_of_monotone_tail a M hmono (2 ^ k)
  have hcard : ((Finset.range (2 ^ k)).filter (fun m => 2 ≤ m ∧ ¬ (m + 1).Prime ∧
      ∃ t : ℕ, Nat.nth Nat.Prime (m - 1) < t * Nat.primeCounting m ∧
        t * Nat.primeCounting m ≤ Nat.nth Nat.Prime m)).card ≤
      ((Finset.range (2 ^ k)).filter (fun m => a m < a (m + 1))).card := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hmem, hm₂, hcomposite, t, hl, hr⟩ := Finset.mem_filter.mp hm
    have hpos : 0 < Nat.primeCounting m := by
      by_contra! hz
      have := Nat.primeCounting_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
      omega
    exact Finset.mem_filter.mpr ⟨hmem, rise_of_multiple_crossing hcomposite hpos hl hr⟩
  have hkM := (le_max_right K (M + 1)).trans hk
  omega

end OMA.R_OeisA111114_conjecture_R2

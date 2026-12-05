import OMAStatements.S_mse_4948667
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Data.Set.Countable
import Mathlib.Algebra.Ring.Int.Parity

/-!
The universal non-Pisot parity assertion is false. We construct a real
number at least 100, transcendental over the integers, for which the
integer part of every positive power is even. The only possible odd value
when exponent zero is included is therefore 1.

The nested-interval idea is due to pzq_alex, Math StackExchange answer4948707
(21 July 2024), on question4948667. We make the fixed all-even construction
transcendental by excluding each member of an enumeration of algebraic
reals at a successive stage. Mathlib supplies the countability of algebraic
numbers, the intermediate value theorem, and compact interval intersection.
This is a known-result formalization, not a new mathematical discovery.
-/

open Set

namespace OMA.S_mse_4948667

structure Window (n : ℕ) where
  lo : ℝ
  hi : ℝ
  lower : 100 ≤ lo
  ordered : lo ≤ hi
  base : ℤ
  base_even : Even base
  lo_pow : lo ^ (n + 1) = (base : ℝ)
  hi_pow : hi ^ (n + 1) = (base : ℝ) + 1 / 2

noncomputable def initialWindow : Window 0 where
  lo := 100
  hi := 100 + 1 / 2
  lower := le_rfl
  ordered := by norm_num
  base := 100
  base_even := ⟨50, by norm_num⟩
  lo_pow := by norm_num
  hi_pow := by norm_num

theorem Window.even_floor {n : ℕ} (w : Window n) {x : ℝ}
    (hx : x ∈ Icc w.lo w.hi) : Even ⌊x ^ (n + 1)⌋ := by
  have hlo : (w.base : ℝ) ≤ x ^ (n + 1) := by
    rw [← w.lo_pow]
    exact pow_le_pow_left₀ (by linarith [w.lower]) hx.1 _
  have hhi : x ^ (n + 1) ≤ (w.base : ℝ) + 1 / 2 := by
    rw [← w.hi_pow]
    exact pow_le_pow_left₀ (by linarith [w.lower, hx.1]) hx.2 _
  have hf : ⌊x ^ (n + 1)⌋ = w.base := Int.floor_eq_iff.mpr ⟨hlo, by linarith⟩
  rw [hf]
  exact w.base_even

theorem Window.next_width {n : ℕ} (w : Window n) :
    50 ≤ w.hi ^ (n + 1 + 1) - w.lo ^ (n + 1 + 1) := by
  have hp : 0 ≤ w.lo ^ (n + 1) := pow_nonneg (by linarith [w.lower]) _
  have hmul : 0 ≤ (w.hi - w.lo) * w.lo ^ (n + 1) :=
    mul_nonneg (sub_nonneg.mpr w.ordered) hp
  rw [w.lo_pow] at hmul
  rw [pow_succ w.hi (n + 1), pow_succ w.lo (n + 1), w.hi_pow, w.lo_pow]
  nlinarith [w.lower, w.ordered]

theorem even_strip_avoiding {A B t : ℝ} (hwidth : 50 ≤ B - A) :
    ∃ k : ℤ, Even k ∧ A ≤ (k : ℝ) ∧ (k : ℝ) + 1 / 2 ≤ B ∧
      (t < (k : ℝ) ∨ (k : ℝ) + 1 / 2 < t) := by
  let m : ℤ := 2 * ⌈A / 2⌉
  have hm_even : Even m := ⟨⌈A / 2⌉, by dsimp [m]; ring⟩
  have hm_lo : A ≤ (m : ℝ) := by
    have h := Int.le_ceil (A / 2)
    dsimp [m]
    push_cast
    linarith
  have hm_hi : (m : ℝ) < A + 2 := by
    have h := Int.ceil_lt_add_one (A / 2)
    dsimp [m]
    push_cast
    linarith
  by_cases ht : t ≤ (m : ℝ) + 1 / 2
  · refine ⟨m + 2, hm_even.add (by norm_num), ?_, ?_, Or.inl ?_⟩ <;>
      push_cast <;> linarith
  · exact ⟨m, hm_even, hm_lo, by linarith, Or.inr (lt_of_not_ge ht)⟩

theorem window_step {n : ℕ} (w : Window n) (r : ℝ) :
    ∃ w' : Window (n + 1),
      Icc w'.lo w'.hi ⊆ Icc w.lo w.hi ∧ r ∉ Icc w'.lo w'.hi := by
  obtain ⟨k, hk_even, hk_lo, hk_hi, hk_avoid⟩ :=
    even_strip_avoiding (t := r ^ (n + 1 + 1)) w.next_width
  have hc : ContinuousOn (fun x : ℝ => x ^ (n + 1 + 1)) (Icc w.lo w.hi) :=
    (continuous_id.pow _).continuousOn
  obtain ⟨a, ha, hpa⟩ := intermediate_value_Icc w.ordered hc
    (show (k : ℝ) ∈ Icc (w.lo ^ (n + 1 + 1)) (w.hi ^ (n + 1 + 1))
      from ⟨hk_lo, by linarith⟩)
  obtain ⟨b, hb, hpb⟩ := intermediate_value_Icc w.ordered hc
    (show (k : ℝ) + 1 / 2 ∈
      Icc (w.lo ^ (n + 1 + 1)) (w.hi ^ (n + 1 + 1))
      from ⟨by linarith, hk_hi⟩)
  change a ^ (n + 1 + 1) = (k : ℝ) at hpa
  change b ^ (n + 1 + 1) = (k : ℝ) + 1 / 2 at hpb
  have hab : a ≤ b := by
    apply le_of_pow_le_pow_left₀ (n := n + 1 + 1) (Nat.succ_ne_zero _)
      (by linarith [w.lower, hb.1])
    rw [hpa, hpb]
    linarith
  let w' : Window (n + 1) :=
    { lo := a, hi := b, lower := w.lower.trans ha.1, ordered := hab,
      base := k, base_even := hk_even, lo_pow := hpa, hi_pow := hpb }
  refine ⟨w', ?_, ?_⟩
  · intro x hx
    exact ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  · intro hr
    have hr0 : 0 ≤ r := by
      have : a ≤ r := hr.1
      linarith [w.lower, ha.1]
    have hlow : (k : ℝ) ≤ r ^ (n + 1 + 1) := by
      rw [← hpa]
      exact pow_le_pow_left₀ (by linarith [w.lower, ha.1]) hr.1 _
    have hhigh : r ^ (n + 1 + 1) ≤ (k : ℝ) + 1 / 2 := by
      rw [← hpb]
      exact pow_le_pow_left₀ hr0 hr.2 _
    rcases hk_avoid with h | h <;> linarith

noncomputable def windows (r : ℕ → ℝ) : (n : ℕ) → Window n
  | 0 => initialWindow
  | n + 1 => Classical.choose (window_step (windows r n) (r n))

theorem windows_nested (r : ℕ → ℝ) (n : ℕ) :
    Icc (windows r (n + 1)).lo (windows r (n + 1)).hi ⊆
      Icc (windows r n).lo (windows r n).hi :=
  (Classical.choose_spec (window_step (windows r n) (r n))).1

theorem windows_avoid (r : ℕ → ℝ) (n : ℕ) :
    r n ∉ Icc (windows r (n + 1)).lo (windows r (n + 1)).hi :=
  (Classical.choose_spec (window_step (windows r n) (r n))).2

theorem exists_even_powers_avoiding (r : ℕ → ℝ) :
    ∃ α : ℝ, 100 ≤ α ∧ (∀ n, α ≠ r n) ∧
      ∀ n : ℕ, 0 < n → Even ⌊α ^ n⌋ := by
  let t : ℕ → Set ℝ := fun n => Icc (windows r n).lo (windows r n).hi
  have hne : ∀ n, (t n).Nonempty := fun n =>
    ⟨(windows r n).lo, le_rfl, (windows r n).ordered⟩
  obtain ⟨α, hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t (windows_nested r) hne isCompact_Icc (fun _ => isClosed_Icc)
  have hmem : ∀ n, α ∈ Icc (windows r n).lo (windows r n).hi :=
    Set.mem_iInter.mp hα
  refine ⟨α, (windows r 0).lower.trans (hmem 0).1, ?_, ?_⟩
  · intro n heq
    exact windows_avoid r n (heq ▸ hmem (n + 1))
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact (windows r m).even_floor (hmem m)

end OMA.S_mse_4948667

open scoped Polynomial

namespace OMA.S_mse_4948667

theorem countable_algebraic_reals :
    Set.Countable {x : ℝ | IsAlgebraic ℤ x} := Algebraic.countable ℤ ℝ

theorem exists_transcendental_even_powers
    (hcore : ∀ r : ℕ → ℝ, ∃ α : ℝ, 100 ≤ α ∧
      (∀ n, α ≠ r n) ∧ ∀ n : ℕ, 0 < n → Even ⌊α ^ n⌋) :
    ∃ α : ℝ, 100 ≤ α ∧ Transcendental ℤ α ∧
      ∀ n : ℕ, 0 < n → Even ⌊α ^ n⌋ := by
  obtain ⟨r, hr⟩ := Set.countable_iff_exists_subset_range.mp countable_algebraic_reals
  obtain ⟨α, hα, havoid, heven⟩ := hcore r
  refine ⟨α, hα, ?_, heven⟩
  intro halg
  obtain ⟨n, hn⟩ := hr halg
  exact havoid n hn.symm

theorem finite_odd_values_of_even_powers {α : ℝ}
    (heven : ∀ n : ℕ, 0 < n → Even ⌊α ^ n⌋) :
    Set.Finite {m : ℤ | Odd m ∧ ∃ n : ℕ, ⌊α ^ n⌋ = m} := by
  apply (Set.finite_singleton (1 : ℤ)).subset
  rintro m ⟨hm, n, rfl⟩
  by_cases hn : n = 0
  · simp [hn]
  · exact False.elim ((Int.not_odd_iff_even.mpr (heven n (Nat.pos_of_ne_zero hn))) hm)

end OMA.S_mse_4948667

open OMA.S_mse_4948667

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4948667.main) := by
  intro h
  obtain ⟨α, hα, htrans, heven⟩ :=
    exists_transcendental_even_powers exists_even_powers_avoiding
  have hpisot : ¬ IsPisot α := by
    rintro ⟨_, p, hp, hroot, _⟩
    exact htrans ⟨p, hp.ne_zero, hroot⟩
  exact (h α (by linarith) hpisot).2 (finite_odd_values_of_even_powers heven)

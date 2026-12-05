import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2
import Mathlib

/-!
# Gluing progression-free witnesses that escape to infinity

Step H2 of reduction R3.H2.R15.H2.R2 of Erdős 142 (reduction by @bennybuoy): if for every M
there is a finite set above M with reciprocal sum at least ε and no k-term progression (k ≥ 4),
then there is an infinite set with divergent reciprocal sum and no k-term progression. A
construction; the argument below works for k ≥ 3.

Proof. Colour each x by the parity of ⌊log₂ x⌋ and by whether 2x < 3 · 2^⌊log₂ x⌋. Two numbers
x < y of the same colour never have 3x < 2y ≤ 4x (`ratio_free`): in the same dyadic shell they
are in the same half, and otherwise the shells differ by at least two. Each witness T therefore
has a subset V with a quarter of its reciprocal mass and no two elements of ratio in (3/2, 2]
(`thin`). Choose witnesses T_0, T_1, ... recursively with T_(n+1) above 2 max T_n + 1, and let
S be the union of the thinned V_n. The V_n are disjoint and each has reciprocal sum at least
ε/4, so the reciprocal sum over S diverges. Suppose a, a + d, ..., a + (k-1) d lie in S. Two
consecutive terms x < x + d with x ≥ d cannot lie in different V_n (the later one would exceed
2x), so all terms from the second on lie in one V_n. If the first term is there too, the
progression lies in T_n, which is impossible. Otherwise 2a < a + d, so the second and third
terms x₁ = a + d and x₂ = a + 2d satisfy 3 x₁ < 2 x₂ ≤ 4 x₁, contradicting the thinning.
-/

namespace OMAGlue

/-- Two numbers in the same half of dyadic shells of the same parity never have ratio in
(3/2, 2]. -/
theorem ratio_free (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h1 : Nat.log 2 x % 2 = Nat.log 2 y % 2)
    (h2 : (2 * x < 3 * 2 ^ Nat.log 2 x) ↔ (2 * y < 3 * 2 ^ Nat.log 2 y)) :
    ¬ (3 * x < 2 * y ∧ y ≤ 2 * x) := by
  rintro ⟨h3, h4⟩
  have hy : 0 < y := by omega
  have a1 := Nat.pow_log_le_self 2 hx.ne'
  have a2 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have b1 := Nat.pow_log_le_self 2 hy.ne'
  have b2 : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
  rw [pow_succ] at a2 b2
  have hmono : Nat.log 2 x ≤ Nat.log 2 y := Nat.log_mono_right hxy.le
  rcases Nat.lt_or_ge (Nat.log 2 x + 1) (Nat.log 2 y) with hgap | hgap
  · have h5 : 2 ^ (Nat.log 2 x + 2) ≤ 2 ^ Nat.log 2 y :=
      Nat.pow_le_pow_right (by norm_num) hgap
    rw [pow_add] at h5
    omega
  · have heq : Nat.log 2 y = Nat.log 2 x := by omega
    rw [heq] at b1 b2 h2
    by_cases hl : 2 * x < 3 * 2 ^ Nat.log 2 x
    · have h6 := h2.mp hl
      omega
    · have hl' : ¬ 2 * y < 3 * 2 ^ Nat.log 2 x := fun h => hl (h2.mpr h)
      omega

/-- A quarter of the reciprocal mass of T lies in a subset with no two elements of ratio in
(3/2, 2]. -/
theorem thin (T : Finset ℕ) (ε : ℝ) (hε : ε ≤ ∑ x ∈ T, ((x : ℝ))⁻¹) :
    ∃ V : Finset ℕ, V ⊆ T ∧ ε / 4 ≤ ∑ x ∈ V, ((x : ℝ))⁻¹ ∧
      ∀ x ∈ V, ∀ y ∈ V, 0 < x → x < y → ¬ (3 * x < 2 * y ∧ y ≤ 2 * x) := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → Fin 2 × Bool,
      κ = fun x => (⟨Nat.log 2 x % 2, Nat.mod_lt _ (by norm_num)⟩,
        decide (2 * x < 3 * 2 ^ Nat.log 2 x)) := ⟨_, rfl⟩
  have hfib := Finset.sum_fiberwise T κ (fun x => ((x : ℝ))⁻¹)
  by_contra hcon
  push Not at hcon
  have hall : ∀ j : Fin 2 × Bool,
      ∑ x ∈ T.filter (fun x => κ x = j), ((x : ℝ))⁻¹ < ε / 4 := by
    intro j
    by_contra hj
    push Not at hj
    obtain ⟨x, hx, y, hy, hx0, hxy, h3⟩ := hcon _ (Finset.filter_subset _ _) hj
    have kx := (Finset.mem_filter.mp hx).2
    have ky := (Finset.mem_filter.mp hy).2
    have hk : κ x = κ y := kx.trans ky.symm
    rw [hκ] at hk
    simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hk
    exact ratio_free x y hx0 hxy hk.1 hk.2 h3
  have hlt : ∑ j : Fin 2 × Bool, ∑ x ∈ T.filter (fun x => κ x = j), ((x : ℝ))⁻¹
      < ∑ _j : Fin 2 × Bool, ε / 4 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hall j)
  rw [hfib] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul] at hlt
  push_cast at hlt
  linarith

/-- Gluing finite witnesses that escape to infinity into one infinite set. -/
theorem glue (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ M : ℕ, ∃ T : Finset ℕ, (∀ x ∈ T, M < x) ∧ ε ≤ ∑ x ∈ T, ((x : ℝ))⁻¹ ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) :
    ∃ S : Set ℕ, (¬ Summable (fun x : S => ((x.val : ℝ))⁻¹)) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  classical
  choose T hT1 hT2 hT3 using h
  have hthin : ∀ M, ∃ V : Finset ℕ, V ⊆ T M ∧ ε / 4 ≤ ∑ x ∈ V, ((x : ℝ))⁻¹ ∧
      ∀ x ∈ V, ∀ y ∈ V, 0 < x → x < y → ¬ (3 * x < 2 * y ∧ y ≤ 2 * x) :=
    fun M => thin (T M) ε (hT2 M)
  choose V hV1 hV2 hV3 using hthin
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ n, m (n + 1) = 2 * ((T (m n)).sup id) + 1 :=
    ⟨fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun _ b => 2 * ((T b).sup id) + 1) n,
      fun n => rfl⟩
  have hsup : ∀ n, ∀ x ∈ T (m n), 2 * x < m (n + 1) := by
    intro n x hx
    rw [hm]
    have h1 : x ≤ (T (m n)).sup id := Finset.le_sup (f := id) hx
    omega
  have hne : ∀ M, (T M).Nonempty := by
    intro M
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := hT2 M
    rw [hemp, Finset.sum_empty] at h1
    linarith
  have hstep : ∀ n, m n ≤ m (n + 1) := by
    intro n
    obtain ⟨x, hx⟩ := hne (m n)
    have h1 := hT1 (m n) x hx
    have h2 := hsup n x hx
    omega
  have hmono : Monotone m := monotone_nat_of_le_succ hstep
  have hsep : ∀ n n', n < n' → ∀ x ∈ T (m n), ∀ y ∈ T (m n'), 2 * x < y := by
    intro n n' hnn x hx y hy
    have h1 := hsup n x hx
    have h2 := hmono (Nat.succ_le_of_lt hnn)
    have h3 := hT1 (m n') y hy
    have h2' : m (n + 1) ≤ m n' := h2
    omega
  refine ⟨{x | ∃ n, x ∈ V (m n)}, ?_, ?_⟩
  · intro hsum
    have hsum' := (summable_subtype_iff_indicator (f := fun x : ℕ => ((x : ℝ))⁻¹)
      (s := {x | ∃ n, x ∈ V (m n)})).mp hsum
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ,
        g = Set.indicator {x | ∃ n, x ∈ V (m n)} (fun x : ℕ => ((x : ℝ))⁻¹) := ⟨_, rfl⟩
    rw [← hg] at hsum'
    have hg0 : ∀ x, 0 ≤ g x := by
      intro x
      rw [hg]
      exact Set.indicator_nonneg (fun y _ => by positivity) x
    have hgV : ∀ n, ∀ x ∈ V (m n), g x = ((x : ℝ))⁻¹ := by
      intro n x hx
      rw [hg]
      exact Set.indicator_of_mem (show x ∈ {x | ∃ n, x ∈ V (m n)} from ⟨n, hx⟩) _
    have hdisj : ∀ N : ℕ,
        ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun n => V (m n)) := by
      intro N n _ n' _ hnn
      show Disjoint (V (m n)) (V (m n'))
      rw [Finset.disjoint_left]
      intro x hx hx'
      rcases Nat.lt_or_gt_of_ne hnn with hlt | hgt
      · have h1 := hsep _ _ hlt _ (hV1 _ hx) _ (hV1 _ hx')
        omega
      · have h1 := hsep _ _ hgt _ (hV1 _ hx') _ (hV1 _ hx)
        omega
    have hbound : ∀ N : ℕ, (N : ℝ) * (ε / 4) ≤ ∑' x, g x := by
      intro N
      calc (N : ℝ) * (ε / 4) = ∑ _n ∈ Finset.range N, ε / 4 := by simp
        _ ≤ ∑ n ∈ Finset.range N, ∑ x ∈ V (m n), g x := by
            apply Finset.sum_le_sum
            intro n _
            rw [Finset.sum_congr rfl (hgV n)]
            exact hV2 (m n)
        _ = ∑ x ∈ (Finset.range N).biUnion (fun n => V (m n)), g x :=
            (Finset.sum_biUnion (hdisj N)).symm
        _ ≤ ∑' x, g x := Summable.sum_le_tsum _ (fun x _ => hg0 x) hsum'
    obtain ⟨N, hN⟩ := exists_nat_gt ((∑' x, g x) / (ε / 4))
    have h1 := hbound N
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  · rintro ⟨a, d, hd, hap⟩
    choose! idx hidx using hap
    have hT' : ∀ i < k, a + i * d ∈ T (m (idx i)) := fun i hi => hV1 _ (hidx i hi)
    have hsame : ∀ i, 1 ≤ i → i + 1 < k → idx (i + 1) = idx i := by
      intro i hi1 hik
      have e : a + (i + 1) * d = a + i * d + d := by ring
      have hge : d ≤ a + i * d := by
        have h1 : 1 * d ≤ i * d := Nat.mul_le_mul_right d hi1
        omega
      rcases Nat.lt_trichotomy (idx i) (idx (i + 1)) with hlt | heq | hgt
      · have h1 := hsep _ _ hlt _ (hT' i (by omega)) _ (hT' (i + 1) hik)
        omega
      · exact heq.symm
      · have h1 := hsep _ _ hgt _ (hT' (i + 1) hik) _ (hT' i (by omega))
        omega
    have hall : ∀ i, 1 ≤ i → i < k → idx i = idx 1 := by
      intro i hi1
      induction i, hi1 using Nat.le_induction with
      | base => intro _; rfl
      | succ i hi ih =>
        intro hik
        rw [hsame i hi hik]
        exact ih (by omega)
    rcases Nat.lt_trichotomy (idx 0) (idx 1) with hlt | heq | hgt
    · have h01 := hsep _ _ hlt _ (hT' 0 (by omega)) _ (hT' 1 (by omega))
      have hx1 := hidx 1 (by omega)
      have hx2 := hidx 2 (by omega)
      rw [hall 2 (by omega) (by omega)] at hx2
      have h3 := hV3 (m (idx 1)) _ hx1 _ hx2 (by omega) (by omega)
      apply h3
      constructor <;> omega
    · apply hT3 (m (idx 1))
      refine ⟨a, d, hd, fun i hi => ?_⟩
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        have h1 := hT' 0 (by omega)
        rw [heq] at h1
        exact h1
      · have h1 := hT' i hi
        rw [hall i hpos hi] at h1
        exact h1
    · have h1 := hsep _ _ hgt _ (hT' 1 (by omega)) _ (hT' 0 (by omega))
      omega

end OMAGlue

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2.H2 :=
  fun k hk ε hε h => OMAGlue.glue k (by omega) ε hε h

import OMAReductions.R_oeis_a000041_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a000041.R1.H2.R1.H2`

Proves the local growth bound `p(j) + 2 ≤ 2 * (p(k) + 2)` for all `k ≥ 8191` and
`k ≤ j ≤ k + ⌊√k / 2⌋`, where `p(n) = OMA.S_oeis_a000041.a n = Fintype.card (Nat.Partition n)`.

Self-contained one-circle Fourier saddle-point comparison:
1. Analytic Euler product `∑_{n ≥ 0} p(n) z^n = exp (∑_{m, r ≥ 1} z^{mr} / r)` for `‖z‖ < 1`,
   yielding the real Fourier comparison `exp(-t) * p(n+1) / p(n) ≤ 1 + E / D`.
2. Three decreasing-function Riemann-sum moment bounds for `K_1, K_2, K_3` at `t = √(S / n)`.
3. Exact phase and geometric-sum damping bounds for `ρ(u)` and `ψ(u)` on `[0, π]`.
4. Explicit Gaussian integral bounds `D > 0.37` and `E < 1.70 * t^2`, giving
   `log (p(n+1) / p(n)) ≤ 1.38 / √n` for `n ≥ 8100`.
5. Telescoping over `j - k ≤ √k / 2` steps gives `log (p(j) / p(k)) ≤ 0.69 < log 2`.
-/

namespace OMA.P_A000041_Growth

open Real Finset Filter MeasureTheory
open scoped BigOperators Topology

/- ### Section 1: Analytic Euler Product and Fourier Comparison -/

section EulerFourier

/-- Number of partitions of `n` with all parts at most `M`. -/
private noncomputable def partLe (M n : ℕ) : ℕ :=
  Nat.card { p : n.Partition // ∀ x ∈ p.parts, x ≤ M }

/-- Bijection between partitions of `n` with parts `≤ M` and multiplicity vectors `c : Fin M → ℕ`
    with `∑ m, (m + 1) * c m = n`. -/
private def partLeEquiv (M n : ℕ) :
    { p : n.Partition // ∀ x ∈ p.parts, x ≤ M } ≃
    { c : Fin M → ℕ // ∑ m : Fin M, (m.1 + 1) * c m = n } where
  toFun := fun ⟨p, hp⟩ =>
    ⟨fun m => p.parts.count (m.1 + 1), by
      have hcount_gen : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x ∧ x ≤ M) →
          s.sum = ∑ x ∈ Finset.Icc 1 M, x * s.count x := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          have ha : a ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr (hs a (Multiset.mem_cons_self a s))
          rw [Multiset.sum_cons, ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))]
          rw [← Finset.add_sum_erase _ (fun x => x * s.count x) ha,
            ← Finset.add_sum_erase _ (fun x => x * (a ::ₘ s).count x) ha]
          simp only [Multiset.count_cons_self]
          have her : ∑ x ∈ (Finset.Icc 1 M).erase a, x * (a ::ₘ s).count x =
              ∑ x ∈ (Finset.Icc 1 M).erase a, x * s.count x := by
            apply Finset.sum_congr rfl; intro x hx
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
          rw [her]; ring
      have hcount : p.parts.sum = ∑ x ∈ Finset.Icc 1 M, x * p.parts.count x :=
        hcount_gen p.parts (fun x hx => ⟨Nat.pos_of_ne_zero (p.parts_pos hx).ne', hp x hx⟩)
      calc ∑ m : Fin M, (m.1 + 1) * p.parts.count (m.1 + 1)
          = ∑ x ∈ Finset.Icc 1 M, x * p.parts.count x :=
            Finset.sum_bij (fun m _ => m.1 + 1) (fun m _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun m₁ _ m₂ _ h => Fin.ext (by omega))
              (fun x hx => ⟨⟨x - 1, by have := (Finset.mem_Icc.mp hx).1; have := (Finset.mem_Icc.mp hx).2; omega⟩,
                Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hx).1; omega⟩)
              (fun m _ => rfl)
        _ = p.parts.sum := hcount.symm
        _ = n := p.parts_sum⟩
  invFun := fun ⟨c, hc⟩ =>
    ⟨{ parts := ∑ m : Fin M, Multiset.replicate (c m) (m.1 + 1)
       parts_pos := fun {x} hx => by
         rw [Multiset.mem_sum] at hx
         obtain ⟨m, _, hm⟩ := hx
         rw [Multiset.mem_replicate] at hm
         omega
       parts_sum := by
         rw [Multiset.sum_sum]
         simpa [Multiset.sum_replicate, smul_eq_mul, mul_comm] using hc },
     fun x hx => by
       rw [Multiset.mem_sum] at hx
       obtain ⟨m, _, hm⟩ := hx
       rw [Multiset.mem_replicate] at hm
       omega⟩
  left_inv := fun ⟨p, hp⟩ => by
    apply Subtype.ext
    apply Nat.Partition.ext
    ext x
    rw [Multiset.count_sum']
    by_cases hx : 1 ≤ x ∧ x ≤ M
    · let m₀ : Fin M := ⟨x - 1, by omega⟩
      rw [Finset.sum_eq_single m₀]
      · simp [m₀, show m₀.1 + 1 = x by dsimp [m₀]; omega]
      · intro m _ hm
        rw [Multiset.count_replicate, if_neg]
        intro heq; apply hm; apply Fin.ext; dsimp [m₀]; omega
      · intro hnot; exact absurd (Finset.mem_univ m₀) hnot
    · have h0 : p.parts.count x = 0 := by
        apply Multiset.count_eq_zero_of_notMem
        intro hmem
        exact hx ⟨Nat.pos_of_ne_zero (p.parts_pos hmem).ne', hp x hmem⟩
      rw [h0]
      apply Finset.sum_eq_zero
      intro m _
      rw [Multiset.count_replicate, if_neg]
      intro heq; exact hx ⟨by omega, by omega⟩
  right_inv := fun ⟨c, hc⟩ => by
    apply Subtype.ext
    funext m
    dsimp only
    rw [Multiset.count_sum']
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      rw [Multiset.count_replicate, if_neg]
      intro heq; apply hm'; apply Fin.ext; omega
    · intro hnot; exact absurd (Finset.mem_univ m) hnot

private lemma partLe_le_a (M n : ℕ) : partLe M n ≤ OMA.S_oeis_a000041.a n := by
  unfold partLe OMA.S_oeis_a000041.a
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private lemma partLe_eq_a_of_le {M n : ℕ} (h : n ≤ M) : partLe M n = OMA.S_oeis_a000041.a n := by
  unfold partLe OMA.S_oeis_a000041.a
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := Subtype.val
      invFun := fun p => ⟨p, fun x hx => (Multiset.le_sum_of_mem hx).trans (p.parts_sum.le.trans h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma a_pos (n : ℕ) : 0 < OMA.S_oeis_a000041.a n := by
  unfold OMA.S_oeis_a000041.a
  have : Nonempty n.Partition := ⟨{
    parts := Multiset.replicate n 1
    parts_pos := fun hx => by rw [Multiset.mem_replicate] at hx; omega
    parts_sum := by simp }⟩
  exact Fintype.card_pos

/-- Recurrence for `partLe (M + 1) k` by splitting off the multiplicity of part `M + 1`. -/
private lemma partLe_succ (M k : ℕ) :
    partLe (M + 1) k = ∑ j ∈ Finset.range (k / (M + 1) + 1), partLe M (k - (M + 1) * j) := by
  unfold partLe
  rw [Nat.card_congr (partLeEquiv (M + 1) k)]
  have : ∀ j : Fin (k / (M + 1) + 1),
      Finite { c : Fin M → ℕ // ∑ m : Fin M, (m.1 + 1) * c m = k - (M + 1) * j.1 } :=
    fun j => Finite.of_equiv _ (partLeEquiv M (k - (M + 1) * j.1))
  have hcard_rhs : (∑ j ∈ Finset.range (k / (M + 1) + 1),
      Nat.card { p : (k - (M + 1) * j).Partition // ∀ x ∈ p.parts, x ≤ M }) =
      Nat.card (Σ j : Fin (k / (M + 1) + 1),
        { c : Fin M → ℕ // ∑ m : Fin M, (m.1 + 1) * c m = k - (M + 1) * j.1 }) := by
    rw [Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun j => Nat.card { c : Fin M → ℕ // ∑ m : Fin M, (m.1 + 1) * c m = k - (M + 1) * j })]
    exact Finset.sum_congr rfl fun j _ => Nat.card_congr (partLeEquiv M (k - (M + 1) * j))
  rw [hcard_rhs]
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ =>
        have hjm : (M + 1) * c (Fin.last M) ≤ k := by
          rw [← hc, Fin.sum_univ_castSucc]
          exact Nat.le_add_left _ _
        have hjlt : c (Fin.last M) < k / (M + 1) + 1 := by
          rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos M)]
          simpa [Nat.mul_comm] using hjm
        ⟨⟨c (Fin.last M), hjlt⟩, ⟨fun m => c m.castSucc, by
          change ∑ m : Fin M, (m.1 + 1) * c m.castSucc = k - (M + 1) * c (Fin.last M)
          have hsum := hc
          rw [Fin.sum_univ_castSucc] at hsum
          simp only [Fin.val_castSucc, Fin.val_last] at hsum
          omega⟩⟩
      invFun := fun ⟨j, ⟨c, hc⟩⟩ =>
        ⟨Fin.snoc c j.1, by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          rw [hc]
          have hle : (M + 1) * j.1 ≤ k := by
            have hjle : j.1 ≤ k / (M + 1) := Nat.lt_succ_iff.mp j.isLt
            calc (M + 1) * j.1 ≤ (M + 1) * (k / (M + 1)) := Nat.mul_le_mul_left _ hjle
              _ ≤ k := Nat.mul_div_le k (M + 1)
          exact Nat.sub_add_cancel hle⟩
      left_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro m; simp
      right_inv := fun ⟨j, ⟨c, _⟩⟩ => by
        apply Sigma.ext
        · apply Fin.ext; simp
        · dsimp only
          rw [Subtype.heq_iff_coe_eq (fun _ => by simp [Fin.snoc_last])]
          funext m; simp }

/-- Finite Euler product and absolute summability of `partLe M n * z^n` for `‖z‖ < 1`. -/
private lemma finite_prod_and_summable (M : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (partLe M n : ℝ) * ‖z‖ ^ n) ∧
    ∏ m ∈ Finset.range M, (1 - z ^ (m + 1))⁻¹ =
      ∑' n : ℕ, (partLe M n : ℂ) * z ^ n := by
  induction M with
  | zero =>
    have h0 : partLe 0 0 = 1 := by
      unfold partLe
      rw [Nat.card_congr (partLeEquiv 0 0)]
      haveI : Unique { c : Fin 0 → ℕ // ∑ m : Fin 0, (m.1 + 1) * c m = 0 } :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨c, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      exact Nat.card_unique
    have hpos : ∀ n : ℕ, n ≠ 0 → partLe 0 n = 0 := by
      intro n hn
      unfold partLe
      rw [Nat.card_congr (partLeEquiv 0 n)]
      have hEmp : IsEmpty { c : Fin 0 → ℕ // ∑ m : Fin 0, (m.1 + 1) * c m = n } :=
        ⟨fun ⟨_, hc⟩ => hn (by simpa using hc.symm)⟩
      exact Nat.card_eq_zero.mpr (Or.inl hEmp)
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [hpos n (by simpa using hn)]), ?_⟩
    rw [Finset.prod_range_zero, tsum_eq_single 0]
    · simp [h0]
    · intro n hn; simp [hpos n hn]
  | succ M ih =>
    obtain ⟨hsumR, hprod⟩ := ih
    have hzm : ‖z ^ (M + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero M)
    have hgeomR : Summable (fun j : ℕ => (‖z‖ ^ (M + 1)) ^ j) :=
      summable_geometric_of_lt_one (pow_nonneg (norm_nonneg z) _) (by simpa [norm_pow] using hzm)
    have hprodR : Summable (fun p : ℕ × ℕ => ((partLe M p.1 : ℝ) * ‖z‖ ^ p.1) * (‖z‖ ^ (M + 1)) ^ p.2) :=
      Summable.mul_of_nonneg hsumR hgeomR (fun _ => by positivity) (fun _ => by positivity)
    let g : ℕ × ℕ → ℕ := fun p => p.1 + (M + 1) * p.2
    -- Fiber sum for `ℝ`:
    have hfiberR : ∀ k : ℕ, ∑' p : g ⁻¹' {k},
        ((partLe M p.1.1 : ℝ) * ‖z‖ ^ p.1.1) * (‖z‖ ^ (M + 1)) ^ p.1.2 =
        (partLe (M + 1) k : ℝ) * ‖z‖ ^ k := by
      intro k
      let e : Fin (k / (M + 1) + 1) ≃ g ⁻¹' {k} :=
        { toFun := fun j => ⟨(k - (M + 1) * j.1, j.1), by
            show k - (M + 1) * j.1 + (M + 1) * j.1 = k
            have hjle : j.1 ≤ k / (M + 1) := Nat.lt_succ_iff.mp j.isLt
            exact Nat.sub_add_cancel ((Nat.mul_le_mul_left _ hjle).trans (Nat.mul_div_le k (M + 1)))⟩
          invFun := fun ⟨⟨n, j⟩, h⟩ => ⟨j, by
            have h' : n + (M + 1) * j = k := h
            rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos M)]
            nlinarith⟩
          left_inv := fun ⟨j, _⟩ => Fin.ext rfl
          right_inv := fun ⟨⟨n, j⟩, h⟩ => by
            apply Subtype.ext; apply Prod.ext
            · have h' : n + (M + 1) * j = k := h; dsimp; omega
            · rfl }
      rw [← Equiv.tsum_eq e, tsum_fintype, partLe_succ, Nat.cast_sum, Finset.sum_mul]
      change ∑ j : Fin (k / (M + 1) + 1),
          ((partLe M (k - (M + 1) * j.1) : ℝ) * ‖z‖ ^ (k - (M + 1) * j.1)) * (‖z‖ ^ (M + 1)) ^ j.1 = _
      rw [Fin.sum_univ_eq_sum_range (fun j => ((partLe M (k - (M + 1) * j) : ℝ) * ‖z‖ ^ (k - (M + 1) * j)) * (‖z‖ ^ (M + 1)) ^ j)]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ k / (M + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k - (M + 1) * j + (M + 1) * j = k :=
        Nat.sub_add_cancel ((Nat.mul_le_mul_left _ hjle).trans (Nat.mul_div_le k (M + 1)))
      rw [mul_assoc, ← pow_mul, ← pow_add, hsub]
    have hsumR_succ : Summable (fun k : ℕ => (partLe (M + 1) k : ℝ) * ‖z‖ ^ k) := by
      have hsigR : Summable (fun s : Σ k : ℕ, g ⁻¹' {k} =>
          ((partLe M s.2.1.1 : ℝ) * ‖z‖ ^ s.2.1.1) * (‖z‖ ^ (M + 1)) ^ s.2.1.2) :=
        hprodR.comp_injective (Equiv.sigmaFiberEquiv g).injective
      have hEq : (fun k : ℕ => ∑' p : g ⁻¹' {k},
          ((partLe M p.1.1 : ℝ) * ‖z‖ ^ p.1.1) * (‖z‖ ^ (M + 1)) ^ p.1.2) =
          fun k : ℕ => (partLe (M + 1) k : ℝ) * ‖z‖ ^ k := funext hfiberR
      rw [← hEq]
      exact hsigR.sigma
    refine ⟨hsumR_succ, ?_⟩
    rw [Finset.prod_range_succ, hprod, (tsum_geometric_of_norm_lt_one hzm).symm]
    have hsumC1 : Summable (fun n : ℕ => ‖(partLe M n : ℂ) * z ^ n‖) := by
      simpa [norm_mul, norm_pow] using hsumR
    have hsumC2 : Summable (fun j : ℕ => ‖(z ^ (M + 1)) ^ j‖) := by
      simpa [norm_pow] using hgeomR
    rw [tsum_mul_tsum_of_summable_norm hsumC1 hsumC2]
    have hprodC : Summable (fun p : ℕ × ℕ => ((partLe M p.1 : ℂ) * z ^ p.1) * (z ^ (M + 1)) ^ p.2) :=
      Summable.of_norm (by simpa [norm_mul, norm_pow] using hprodR)
    have hsig : Summable (fun s : Σ k : ℕ, g ⁻¹' {k} =>
        ((partLe M s.2.1.1 : ℂ) * z ^ s.2.1.1) * (z ^ (M + 1)) ^ s.2.1.2) :=
      hprodC.comp_injective (Equiv.sigmaFiberEquiv g).injective
    rw [← Equiv.tsum_eq (Equiv.sigmaFiberEquiv g)]
    refine hsig.tsum_sigma.trans (tsum_congr fun k => ?_)
    let e : Fin (k / (M + 1) + 1) ≃ g ⁻¹' {k} :=
      { toFun := fun j => ⟨(k - (M + 1) * j.1, j.1), by
          show k - (M + 1) * j.1 + (M + 1) * j.1 = k
          have hjle : j.1 ≤ k / (M + 1) := Nat.lt_succ_iff.mp j.isLt
          exact Nat.sub_add_cancel ((Nat.mul_le_mul_left _ hjle).trans (Nat.mul_div_le k (M + 1)))⟩
        invFun := fun ⟨⟨n, j⟩, h⟩ => ⟨j, by
          have h' : n + (M + 1) * j = k := h
          rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos M)]
          nlinarith⟩
        left_inv := fun ⟨j, _⟩ => Fin.ext rfl
        right_inv := fun ⟨⟨n, j⟩, h⟩ => by
          apply Subtype.ext; apply Prod.ext
          · have h' : n + (M + 1) * j = k := h; dsimp; omega
          · rfl }
    rw [← Equiv.tsum_eq e, tsum_fintype, partLe_succ, Nat.cast_sum, Finset.sum_mul]
    change ∑ j : Fin (k / (M + 1) + 1),
        ((partLe M (k - (M + 1) * j.1) : ℂ) * z ^ (k - (M + 1) * j.1)) * (z ^ (M + 1)) ^ j.1 = _
    rw [Fin.sum_univ_eq_sum_range (fun j => ((partLe M (k - (M + 1) * j) : ℂ) * z ^ (k - (M + 1) * j)) * (z ^ (M + 1)) ^ j)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ k / (M + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k - (M + 1) * j + (M + 1) * j = k :=
      Nat.sub_add_cancel ((Nat.mul_le_mul_left _ hjle).trans (Nat.mul_div_le k (M + 1)))
    rw [mul_assoc, ← pow_mul, ← pow_add, hsub]

/-- Single Euler factor as exponential of the log series for `‖w‖ < 1`. -/
private lemma inv_one_sub_eq_exp_tsum {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - w)⁻¹ = Complex.exp (∑' r : ℕ, w ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) := by
  have hlog := (Complex.hasSum_taylorSeries_neg_log' hw).tsum_eq
  have hrew : (∑' r : ℕ, w ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) = -Complex.log (1 - w) := by
    simpa [Nat.cast_add, Nat.cast_one] using hlog
  rw [hrew, Complex.exp_neg, Complex.exp_log]
  intro h0
  have h1 : w = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at hw
  exact lt_irrefl 1 hw

/-- Double series `∑_{m, r} q^((m+1)*(r+1)) / (r+1)` is summable for `0 ≤ q < 1`. -/
private lemma summable_double_log {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℕ × ℕ => q ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℝ)) := by
  have h1 : Summable (fun m : ℕ => q ^ (m + 1) / (1 - q)) := by
    have hg := summable_geometric_of_lt_one hq0 hq1
    exact ((hg.comp_injective Nat.succ_injective).div_const (1 - q))
  have hinner : ∀ m : ℕ, HasSum (fun r : ℕ => q ^ ((m + 1) * (r + 1))) (q ^ (m + 1) / (1 - q ^ (m + 1))) := by
    intro m
    have hqm : q ^ (m + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero m)
    have hg := hasSum_geometric_of_lt_one (pow_nonneg hq0 _) hqm
    have hmul := hg.mul_left (q ^ (m + 1))
    have hfun : (fun r : ℕ => q ^ ((m + 1) * (r + 1))) = fun r : ℕ => q ^ (m + 1) * (q ^ (m + 1)) ^ r := by
      funext r; rw [mul_add, mul_one, add_comm, pow_add, pow_mul]
    rw [hfun, div_eq_mul_inv]
    exact hmul
  have hdom : Summable (fun p : ℕ × ℕ => q ^ ((p.1 + 1) * (p.2 + 1))) := by
    rw [summable_prod_of_nonneg (fun p => pow_nonneg hq0 _)]
    refine ⟨fun m => (hinner m).summable, ?_⟩
    have hts : ∀ m : ℕ, ∑' r : ℕ, q ^ ((m + 1) * (r + 1)) = q ^ (m + 1) / (1 - q ^ (m + 1)) :=
      fun m => (hinner m).tsum_eq
    simp only [hts]
    refine Summable.of_nonneg_of_le (fun m => div_nonneg (pow_nonneg hq0 _)
      (sub_nonneg.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero m)).le)) ?_ h1
    intro m
    apply div_le_div_of_nonneg_left (pow_nonneg hq0 _) (by linarith)
    have : q ^ (m + 1) ≤ q := pow_le_of_le_one hq0 hq1.le (Nat.succ_ne_zero m)
    linarith
  refine Summable.of_nonneg_of_le (fun p => by positivity) ?_ hdom
  intro p
  exact div_le_self (pow_nonneg hq0 _) (by exact_mod_cast Nat.succ_pos p.2)

/-- Summability of `p(n) * q^n` for `0 ≤ q < 1`. -/
private lemma summable_a_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => (OMA.S_oeis_a000041.a n : ℝ) * q ^ n) := by
  have hdouble := summable_double_log hq0 hq1
  let B : ℝ := Real.exp (∑' p : ℕ × ℕ, q ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℝ))
  apply summable_of_sum_range_le (c := B) (fun n => by positivity)
  intro M
  have hz : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  obtain ⟨hsumM, hprodM⟩ := finite_prod_and_summable M hz
  have hprod_eq : (∏ m ∈ Finset.range M, (1 - (q : ℂ) ^ (m + 1))⁻¹) =
      Complex.exp (∑ m ∈ Finset.range M, ∑' r : ℕ, (q : ℂ) ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℂ)) := by
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro m _
    have hqm : ‖(q : ℂ) ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero m)
    rw [inv_one_sub_eq_exp_tsum hqm]
    congr 1; apply tsum_congr; intro r; rw [← pow_mul]
  have hre_prod : (∑' n : ℕ, (partLe M n : ℝ) * q ^ n) =
      Real.exp (∑ m ∈ Finset.range M, ∑' r : ℕ, q ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℝ)) := by
    have h1 := congrArg Complex.re (hprodM.symm.trans hprod_eq)
    have hlhs : (∑' n : ℕ, (partLe M n : ℂ) * (q : ℂ) ^ n).re = ∑' n : ℕ, (partLe M n : ℝ) * q ^ n := by
      rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum _ (Summable.of_norm (by simpa [norm_mul, norm_pow, Real.norm_of_nonneg hq0] using hsumM))]
      apply tsum_congr; intro n; norm_cast
    have hrhs : (Complex.exp (∑ m ∈ Finset.range M, ∑' r : ℕ, (q : ℂ) ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℂ))).re =
        Real.exp (∑ m ∈ Finset.range M, ∑' r : ℕ, q ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℝ)) := by
      have hcast : (∑ m ∈ Finset.range M, ∑' r : ℕ, (q : ℂ) ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℂ)) =
          ((∑ m ∈ Finset.range M, ∑' r : ℕ, q ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro m _
        apply tsum_congr; intro r; push_cast; rfl
      rw [hcast, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hlhs, hrhs] at h1; exact h1
  calc ∑ n ∈ Finset.range M, (OMA.S_oeis_a000041.a n : ℝ) * q ^ n
      = ∑ n ∈ Finset.range M, (partLe M n : ℝ) * q ^ n :=
        Finset.sum_congr rfl fun n hn => by rw [partLe_eq_a_of_le (Nat.le_of_lt (Finset.mem_range.mp hn))]
    _ ≤ ∑' n : ℕ, (partLe M n : ℝ) * q ^ n :=
        Summable.sum_le_tsum (Finset.range M) (fun n _ => by positivity)
          (by simpa [Real.norm_of_nonneg hq0] using hsumM)
    _ = Real.exp (∑ m ∈ Finset.range M, ∑' r : ℕ, q ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℝ)) := hre_prod
    _ ≤ B := by
        apply Real.exp_le_exp.mpr
        rw [hdouble.tsum_prod]
        exact Summable.sum_le_tsum (Finset.range M) (fun m _ => tsum_nonneg fun r => by positivity)
          hdouble.prod

/-- Full analytic Euler product for `‖z‖ < 1`:
    `∑_{n ≥ 0} p(n) z^n = exp (∑_{m, r ≥ 0} z^((m+1)*(r+1)) / (r+1))`. -/
private lemma genFun_eq_exp {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (OMA.S_oeis_a000041.a n : ℂ) * z ^ n =
      Complex.exp (∑' p : ℕ × ℕ, z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)) := by
  have hsumR := summable_a_mul_pow (norm_nonneg z) hz
  have hsumC : Summable (fun n : ℕ => (OMA.S_oeis_a000041.a n : ℂ) * z ^ n) :=
    Summable.of_norm (by simpa [norm_mul, norm_pow] using hsumR)
  have hdoubleR := summable_double_log (norm_nonneg z) hz
  have hdoubleC : Summable (fun p : ℕ × ℕ => z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)) :=
    Summable.of_norm (by
      have hnorm : ∀ p : ℕ × ℕ, ‖z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)‖ =
          ‖z‖ ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℝ) := fun p => by
        rw [norm_div, norm_pow, Complex.norm_natCast]
      simpa only [hnorm] using hdoubleR)
  -- Show both sides are the limit as `M → ∞` of the finite Euler product `∏_{m < M} (1 - z^(m+1))⁻¹`.
  have hlim1 : Tendsto (fun M : ℕ => ∏ m ∈ Finset.range M, (1 - z ^ (m + 1))⁻¹) atTop
      (𝓝 (∑' n : ℕ, (OMA.S_oeis_a000041.a n : ℂ) * z ^ n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail := hsumR.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N, hN⟩ := htail ε hε
    refine ⟨N, fun M hM => ?_⟩
    obtain ⟨hsumM, hprodM⟩ := finite_prod_and_summable M hz
    rw [dist_eq_norm, hprodM]
    have hsumMC : Summable (fun n : ℕ => (partLe M n : ℂ) * z ^ n) :=
      Summable.of_norm (by simpa [norm_mul, norm_pow] using hsumM)
    rw [← hsumMC.tsum_sub hsumC]
    have hnorm_le : ‖∑' n : ℕ, ((partLe M n : ℂ) * z ^ n - (OMA.S_oeis_a000041.a n : ℂ) * z ^ n)‖ ≤
        ∑' n : ℕ, ‖(partLe M n : ℂ) * z ^ n - (OMA.S_oeis_a000041.a n : ℂ) * z ^ n‖ :=
      norm_tsum_le_tsum_norm (hsumMC.sub hsumC).norm
    have hterm_le : ∀ n : ℕ, ‖(partLe M n : ℂ) * z ^ n - (OMA.S_oeis_a000041.a n : ℂ) * z ^ n‖ ≤
        if n < M then 0 else (OMA.S_oeis_a000041.a n : ℝ) * ‖z‖ ^ n := by
      intro n
      split_ifs with hlt
      · rw [partLe_eq_a_of_le (Nat.le_of_lt hlt), sub_self, norm_zero]
      · rw [← sub_mul, norm_mul, norm_pow]
        have hle : partLe M n ≤ OMA.S_oeis_a000041.a n := partLe_le_a M n
        have hsub : ‖(partLe M n : ℂ) - (OMA.S_oeis_a000041.a n : ℂ)‖ ≤ (OMA.S_oeis_a000041.a n : ℝ) := by
          have : (partLe M n : ℂ) - (OMA.S_oeis_a000041.a n : ℂ) =
              -(((OMA.S_oeis_a000041.a n - partLe M n : ℕ) : ℂ)) := by
            rw [Nat.cast_sub hle]; ring
          rw [this, norm_neg, Complex.norm_natCast]
          exact_mod_cast Nat.sub_le _ _
        exact mul_le_mul_of_nonneg_right hsub (pow_nonneg (norm_nonneg z) _)
    have hite_sum : Summable (fun n : ℕ => if n < M then (0 : ℝ) else (OMA.S_oeis_a000041.a n : ℝ) * ‖z‖ ^ n) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl]) hsumR
    have htsum_le := hnorm_le.trans (Summable.tsum_le_tsum hterm_le (hsumMC.sub hsumC).norm hite_sum)
    have hsplit : (∑ n ∈ Finset.range M, (OMA.S_oeis_a000041.a n : ℝ) * ‖z‖ ^ n) +
        (∑' n : ℕ, if n < M then (0 : ℝ) else (OMA.S_oeis_a000041.a n : ℝ) * ‖z‖ ^ n) =
        ∑' n : ℕ, (OMA.S_oeis_a000041.a n : ℝ) * ‖z‖ ^ n := by
      have h1 := hsumR.sum_add_tsum_compl (s := Finset.range M)
      rw [← h1]
      congr 1
      rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range M : Set ℕ)ᶜ) (fun n hn => by
        simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hn
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]; exact hn.1)]
      apply tsum_congr
      rintro ⟨n, hn⟩
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range] at hn
      rw [if_neg hn]
    have hdist := hN M hM
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsumR.sum_le_tsum (Finset.range M) (fun _ _ => by positivity))), neg_sub] at hdist
    linarith
  have hlim2 : Tendsto (fun M : ℕ => ∏ m ∈ Finset.range M, (1 - z ^ (m + 1))⁻¹) atTop
      (𝓝 (Complex.exp (∑' p : ℕ × ℕ, z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)))) := by
    have hrew : (fun M : ℕ => ∏ m ∈ Finset.range M, (1 - z ^ (m + 1))⁻¹) =
        fun M : ℕ => Complex.exp (∑ m ∈ Finset.range M, ∑' r : ℕ, z ^ ((m + 1) * (r + 1)) / ((r + 1 : ℕ) : ℂ)) := by
      funext M
      rw [Complex.exp_sum]
      apply Finset.prod_congr rfl
      intro m _
      have hqm : ‖z ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero m)
      rw [inv_one_sub_eq_exp_tsum hqm]
      congr 1; apply tsum_congr; intro r; rw [← pow_mul]
    rw [hrew, hdoubleC.tsum_prod]
    exact Complex.continuous_exp.continuousAt.tendsto.comp hdoubleC.prod.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim1 hlim2

/-- Log-modulus `log ρ(u)` of the normalized generating function on the circle `|z| = exp(-t)`. -/
private noncomputable def logRho (t u : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
    (Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) - 1)

/-- Normalized modulus `ρ(u) = exp(logRho t u)`. -/
private noncomputable def rho (t u : ℝ) : ℝ := Real.exp (logRho t u)

/-- Phase `ψ(u)` of `P(e^{-t + iu}) / P(e^{-t}) * e^{-inu}`. -/
private noncomputable def psi (t : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
    Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) - (n : ℝ) * u

private lemma logRho_neg (t u : ℝ) : logRho t (-u) = logRho t u := by
  unfold logRho; apply tsum_congr; intro p; simp [mul_neg, Real.cos_neg]

private lemma rho_neg (t u : ℝ) : rho t (-u) = rho t u := by
  simp [rho, logRho_neg]

private lemma psi_neg (t : ℝ) (n : ℕ) (u : ℝ) : psi t n (-u) = -psi t n u := by
  unfold psi
  have hcongr : (∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * -u)) =
      -(∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) := by
    rw [← tsum_neg]
    apply tsum_congr; intro p; simp [mul_neg, Real.sin_neg]
  rw [hcongr]; ring

private lemma rho_pos (t u : ℝ) : 0 < rho t u := Real.exp_pos _

/-- Normalized generating function identity on the circle `|z| = exp(-t)`. -/
private lemma norm_genFun_circle {t : ℝ} (ht : 0 < t) (n : ℕ) (u : ℝ) :
    (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) *
      (Real.exp (-t) : ℂ) ^ k * Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * u * Complex.I)) /
    ((∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k : ℝ) : ℂ) =
    (rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I) := by
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set z : ℂ := (Real.exp (-t) : ℂ) * Complex.exp ((u : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hq1
  have hq_norm : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  have hP_pos : 0 < ∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k := by
    have hsumR := summable_a_mul_pow hq0 hq1
    have h0 : (0 : ℝ) < (OMA.S_oeis_a000041.a 0 : ℝ) * (Real.exp (-t)) ^ 0 := by
      simp [a_pos 0]
    exact lt_of_lt_of_le h0 (hsumR.le_tsum 0 fun _ _ => by positivity)
  have hden_eq : ((∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k : ℝ) : ℂ) =
      Complex.exp (∑' p : ℕ × ℕ, ((Real.exp (-t) : ℂ) ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ))) := by
    rw [← genFun_eq_exp hq_norm, Complex.ofReal_tsum]
    apply tsum_congr; intro k; push_cast; rfl
  have hnum_eq : (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) *
      (Real.exp (-t) : ℂ) ^ k * Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * u * Complex.I)) =
      (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) * z ^ k) * Complex.exp ((-(n : ℝ) * u : ℂ) * Complex.I) := by
    rw [← tsum_mul_right]
    apply tsum_congr; intro k
    simp only [z, mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hnum_eq, genFun_eq_exp hz, hden_eq, mul_div_right_comm, ← Complex.exp_sub, ← Complex.exp_add]
  have hdoubleR := summable_double_log hq0 hq1
  have hdoubleZ : Summable (fun p : ℕ × ℕ => z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)) :=
    Summable.of_norm (by
      have hnz : ‖z‖ = Real.exp (-t) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnorm : ∀ p : ℕ × ℕ, ‖z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)‖ =
          Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℝ) := fun p => by
        rw [norm_div, norm_pow, hnz, Complex.norm_natCast]
      simpa only [hnorm] using hdoubleR)
  have hdoubleQ : Summable (fun p : ℕ × ℕ => (Real.exp (-t) : ℂ) ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)) :=
    Summable.of_norm (by
      have hnorm : ∀ p : ℕ × ℕ, ‖(Real.exp (-t) : ℂ) ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)‖ =
          Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℝ) := fun p => by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0, Complex.norm_natCast]
      simpa only [hnorm] using hdoubleR)
  rw [← hdoubleZ.tsum_sub hdoubleQ]
  rw [show (rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I) =
      Complex.exp ((logRho t u : ℂ) + (psi t n u : ℂ) * Complex.I) by
    rw [Complex.exp_add, rho, Complex.ofReal_exp]]
  congr 1
  -- Match real and imaginary parts inside `exp`.
  have hcos_sum : Summable (fun p : ℕ × ℕ =>
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) - 1)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hdoubleR.mul_left 2)
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
        Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcos := Real.abs_cos_le_one (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)
    rw [abs_le] at hcos ⊢
    constructor <;> linarith
  have hsin_sum : Summable (fun p : ℕ × ℕ =>
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hdoubleR
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
        Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  unfold logRho psi
  rw [Complex.ofReal_sub, sub_mul, ← add_sub_assoc]
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_right]
  have hcos_sumC : Summable (fun p : ℕ × ℕ =>
      ((Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        (Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) - 1) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.hasSum hcos_sum.hasSum).summable
  have hsin_sumC : Summable (fun p : ℕ × ℕ =>
      ((Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.hasSum hsin_sum.hasSum).summable).mul_right Complex.I
  rw [← hcos_sumC.tsum_add hsin_sumC]
  have htsum_eq : (∑' p : ℕ × ℕ,
      (z ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ) -
        (Real.exp (-t) : ℂ) ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ))) =
      ∑' p : ℕ × ℕ,
        (((Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
          (Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) - 1) : ℝ) : ℂ) +
        ((Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
          Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * Complex.I) := by
    apply tsum_congr; intro p
    have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
        Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp]
    simp only [z, mul_pow, ← Complex.exp_nat_mul]
    have heuler : Complex.exp (↑((p.1 + 1) * (p.2 + 1)) * (↑u * Complex.I)) =
        (Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) : ℂ) +
        (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) : ℂ) * Complex.I := by
      rw [show (↑((p.1 + 1) * (p.2 + 1)) : ℂ) * (↑u * Complex.I) =
          ((((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]; push_cast; rfl
    rw [heuler]; push_cast; ring
  rw [htsum_eq]; push_cast; ring

/-- Real Fourier integral for `p(n)` on `[0, π]`. -/
private lemma fourier_integral_a {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.pi * (OMA.S_oeis_a000041.a n : ℝ) * Real.exp (-t * (n : ℝ)) /
      (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k) =
    ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u) := by
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsumR := summable_a_mul_pow hq0 hq1
  set Pq : ℝ := ∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k
  have hPq_pos : 0 < Pq := by
    have h0 : (0 : ℝ) < (OMA.S_oeis_a000041.a 0 : ℝ) * (Real.exp (-t)) ^ 0 := by simp [a_pos 0]
    exact lt_of_lt_of_le h0 (hsumR.le_tsum 0 fun _ _ => by positivity)
  -- Integrate the uniformly convergent Fourier series over `[-π, π]`.
  have hterm_int : ∀ k : ℕ,
      ∫ u in (-Real.pi)..Real.pi,
        (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
          Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * u * Complex.I) =
      if k = n then (2 * Real.pi : ℂ) * (OMA.S_oeis_a000041.a n : ℂ) * (Real.exp (-t) : ℂ) ^ n else 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul]
    by_cases hkn : k = n
    · subst hkn
      simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, ↓reduceIte]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, Complex.real_smul, mul_one]
      push_cast; ring
    · rw [if_neg hkn]
      have hne : ((k : ℤ) - (n : ℤ) : ℂ) * Complex.I ≠ 0 := by
        apply mul_ne_zero _ Complex.I_ne_zero
        intro h0
        have : (k : ℤ) = (n : ℤ) := sub_eq_zero.mp (by exact_mod_cast h0)
        exact hkn (Int.ofNat.inj this)
      have hderiv : ∀ u : ℝ, HasDerivAt
          (fun x : ℝ => Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (x : ℂ) * Complex.I) /
            (((k : ℤ) - (n : ℤ) : ℂ) * Complex.I))
          (Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)) u := by
        intro u
        have h1 : HasDerivAt (fun x : ℝ => ((k : ℤ) - (n : ℤ) : ℂ) * (x : ℂ) * Complex.I)
            (((k : ℤ) - (n : ℤ) : ℂ) * Complex.I) u := by
          have hc := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul ((k : ℤ) - (n : ℤ) : ℂ)).mul_const Complex.I
          simpa [mul_one] using hc
        have h2 := (h1.cexp).div_const (((k : ℤ) - (n : ℤ) : ℂ) * Complex.I)
        rwa [mul_div_cancel_right₀ _ hne] at h2
      have hint : ∫ u in (-Real.pi)..Real.pi,
          Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hper : Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
            Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.exp_eq_exp_iff_exists_int]
          exact ⟨(k : ℤ) - (n : ℤ), by push_cast; ring⟩
        rw [hper, sub_self]
      rw [hint, mul_zero]
  -- Interchange `∫` and `∑'` on `(-π, π]` using `MeasureTheory.integral_tsum`.
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (fun u : ℝ =>
      (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
        Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)) μ := by
    intro k; exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hnorm_sum : ∑' k : ℕ, ∫⁻ u, ‖(OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
      Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)‖ₑ ∂μ ≠ ⊤ := by
    have hconst : ∀ k : ℕ, ∫⁻ u, ‖(OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
        Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)‖ₑ ∂μ =
        ENNReal.ofReal ((OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k * (2 * Real.pi)) := by
      intro k
      have hpt : ∀ u : ℝ, ‖(OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
          Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)‖ₑ =
          ENNReal.ofReal ((OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k) := by
        intro u
        rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hq0]
        have hexp1 : ‖Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
          rw [show ((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I =
              ((((k : ℤ) - (n : ℤ) : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp1, mul_one]
      simp_rw [hpt]
      rw [MeasureTheory.lintegral_const]
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hconst]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsumR.mul_right (2 * Real.pi))]
    exact ENNReal.ofReal_ne_top
  have hint_eq : ∫ u in (-Real.pi)..Real.pi,
      (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
        Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * (OMA.S_oeis_a000041.a n : ℂ) * (Real.exp (-t) : ℂ) ^ n := by
    rw [intervalIntegral.integral_of_le hle_pi]
    change ∫ u, (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
      Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)) ∂μ = _
    rw [MeasureTheory.integral_tsum hf_meas hnorm_sum]
    have hterm' : ∀ k : ℕ, ∫ u, (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
        Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I) ∂μ =
        if k = n then (2 * Real.pi : ℂ) * (OMA.S_oeis_a000041.a n : ℂ) * (Real.exp (-t) : ℂ) ^ n else 0 := by
      intro k
      rw [← intervalIntegral.integral_of_le hle_pi]
      exact hterm_int k
    simp_rw [hterm']
    rw [tsum_ite_eq]
  -- Divide by `Pq`, rewrite using `norm_genFun_circle`, and take real parts.
  have hdiv_int : ∫ u in (-Real.pi)..Real.pi,
      ((rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * (OMA.S_oeis_a000041.a n : ℂ) * (Real.exp (-t) : ℂ) ^ n / (Pq : ℂ) := by
    have hcongr : ∀ u : ℝ, (rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I) =
        (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
          Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)) / (Pq : ℂ) :=
      fun u => (norm_genFun_circle ht n u).symm
    simp_rw [hcongr]
    rw [intervalIntegral.integral_div, hint_eq]
  have hre_int : ∫ u in (-Real.pi)..Real.pi, rho t u * Real.cos (psi t n u) =
      2 * Real.pi * (OMA.S_oeis_a000041.a n : ℝ) * Real.exp (-t * (n : ℝ)) / Pq := by
    have hint_c : IntervalIntegrable (fun u : ℝ => (rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi := by
      have hcont : Continuous (fun u : ℝ => (rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I)) := by
        have hrew : (fun u : ℝ => (rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I)) =
            fun u : ℝ => (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
              Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)) / (Pq : ℂ) :=
          funext fun u => (norm_genFun_circle ht n u).symm
        rw [hrew]
        refine Continuous.div_const ?_ _
        refine continuous_tsum (fun k => by fun_prop) hsumR (fun k u => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
        have hexp1 : ‖Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
          rw [show ((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I =
              ((((k : ℤ) - (n : ℤ) : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp1, mul_one]
      exact hcont.intervalIntegrable _ _
    have hre1 := congrArg Complex.re hdiv_int
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c] at hre1
    have hlhs : (∫ u in (-Real.pi)..Real.pi,
        Complex.reCLM ((rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I))) =
        ∫ u in (-Real.pi)..Real.pi, rho t u * Real.cos (psi t n u) := by
      apply intervalIntegral.integral_congr; intro u _
      simp [Complex.reCLM_apply, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hrhs : ((2 * Real.pi : ℂ) * (OMA.S_oeis_a000041.a n : ℂ) * (Real.exp (-t) : ℂ) ^ n / (Pq : ℂ)).re =
        2 * Real.pi * (OMA.S_oeis_a000041.a n : ℝ) * Real.exp (-t * (n : ℝ)) / Pq := by
      have hexp : Real.exp (-t) ^ n = Real.exp (-t * (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hcast : ((2 * Real.pi : ℂ) * (OMA.S_oeis_a000041.a n : ℂ) * (Real.exp (-t) : ℂ) ^ n / (Pq : ℂ)) =
          ((2 * Real.pi * (OMA.S_oeis_a000041.a n : ℝ) * Real.exp (-t * (n : ℝ)) / Pq : ℝ) : ℂ) := by
        rw [← hexp]; push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre1; exact hre1
  -- Fold `[-π, π]` to `[0, π]` by evenness of `u ↦ rho t u * cos (psi t n u)`.
  have heven : ∫ u in (-Real.pi)..Real.pi, rho t u * Real.cos (psi t n u) =
      2 * ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u) := by
    have hcont_re : Continuous (fun u : ℝ => rho t u * Real.cos (psi t n u)) := by
      have hrew : (fun u : ℝ => rho t u * Real.cos (psi t n u)) =
          fun u : ℝ => ((rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I)).re := by
        funext u; simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      rw [hrew]
      refine Complex.continuous_re.comp ?_
      have hrew2 : (fun u : ℝ => (rho t u : ℂ) * Complex.exp ((psi t n u : ℂ) * Complex.I)) =
          fun u : ℝ => (∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
            Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)) / (Pq : ℂ) :=
        funext fun u => (norm_genFun_circle ht n u).symm
      rw [hrew2]
      refine Continuous.div_const ?_ _
      refine continuous_tsum (fun k => by fun_prop) hsumR (fun k u => ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
      have hexp1 : ‖Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
        rw [show ((k : ℤ) - (n : ℤ) : ℂ) * (u : ℂ) * Complex.I =
            ((((k : ℤ) - (n : ℤ) : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, mul_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_re.intervalIntegrable (-Real.pi) 0) (hcont_re.intervalIntegrable 0 Real.pi)]
    have hneg : ∫ u in (-Real.pi)..(0 : ℝ), rho t u * Real.cos (psi t n u) =
        ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u) := by
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (f := fun u : ℝ => rho t u * Real.cos (psi t n u))
      simp only [neg_zero] at h1
      have h2 : ∫ u in (-Real.pi)..(0 : ℝ), rho t u * Real.cos (psi t n u) =
          ∫ u in (0 : ℝ)..Real.pi, rho t (-u) * Real.cos (psi t n (-u)) := h1.symm
      rw [h2]
      apply intervalIntegral.integral_congr; intro u _
      dsimp only; rw [rho_neg, psi_neg, Real.cos_neg]
    rw [hneg, two_mul]
  rw [heven] at hre_int
  have h2 : 2 * Real.pi * (OMA.S_oeis_a000041.a n : ℝ) * Real.exp (-t * (n : ℝ)) / Pq =
      2 * (Real.pi * (OMA.S_oeis_a000041.a n : ℝ) * Real.exp (-t * (n : ℝ)) / Pq) := by ring
  linarith

private lemma psi_succ (t : ℝ) (n : ℕ) (u : ℝ) : psi t (n + 1) u = psi t n u - u := by
  unfold psi; push_cast; ring

/-- Key one-step ratio bound:
    `exp(-t) * p(n+1) / p(n) ≤ 1 + (∫_0^π ρ |cos(ψ - u) - cos ψ|) / (∫_0^π ρ cos ψ)`
    whenever `∫_0^π ρ cos ψ > 0`. -/
private lemma one_step_ratio_bound {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hD_pos : 0 < ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u))
    (hcont_E : Continuous (fun u : ℝ => rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|))
    (hcont_D : Continuous (fun u : ℝ => rho t u * Real.cos (psi t n u)))
    (hcont_N : Continuous (fun u : ℝ => rho t u * Real.cos (psi t n u - u))) :
    Real.exp (-t) * ((OMA.S_oeis_a000041.a (n + 1) : ℝ) / (OMA.S_oeis_a000041.a n : ℝ)) ≤
      1 + (∫ u in (0 : ℝ)..Real.pi, rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|) /
        (∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u)) := by
  have h1 := fourier_integral_a ht n
  have h2 := fourier_integral_a ht (n + 1)
  simp_rw [psi_succ] at h2
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a000041.a n : ℝ) := by exact_mod_cast a_pos n
  have hPq_pos : 0 < ∑' k : ℕ, (OMA.S_oeis_a000041.a k : ℝ) * (Real.exp (-t)) ^ k := by
    have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsumR := summable_a_mul_pow hq0 hq1
    have h0 : (0 : ℝ) < (OMA.S_oeis_a000041.a 0 : ℝ) * (Real.exp (-t)) ^ 0 := by simp [a_pos 0]
    exact lt_of_lt_of_le h0 (hsumR.le_tsum 0 fun _ _ => by positivity)
  have hratio : Real.exp (-t) * ((OMA.S_oeis_a000041.a (n + 1) : ℝ) / (OMA.S_oeis_a000041.a n : ℝ)) =
      (∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u - u)) /
      (∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u)) := by
    rw [← h1, ← h2]
    have hexp : Real.exp (-t * ((n + 1 : ℕ) : ℝ)) = Real.exp (-t) * Real.exp (-t * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp_ne : Real.exp (-t * (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [ha_pos.ne', hPq_pos.ne', hpi, hexp_ne]
  rw [hratio]
  have hdiff : ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u - u) ≤
      (∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u)) +
      (∫ u in (0 : ℝ)..Real.pi, rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|) := by
    rw [← intervalIntegral.integral_add (hcont_D.intervalIntegrable _ _) (hcont_E.intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
      (hcont_N.intervalIntegrable _ _)
      ((hcont_D.add hcont_E).intervalIntegrable _ _)
    intro u _
    have hr := (rho_pos t u).le
    have hle : Real.cos (psi t n u - u) ≤
        Real.cos (psi t n u) + |Real.cos (psi t n u - u) - Real.cos (psi t n u)| := by
      linarith [le_abs_self (Real.cos (psi t n u - u) - Real.cos (psi t n u))]
    have hmul := mul_le_mul_of_nonneg_left hle hr
    simpa [mul_add] using hmul
  rw [show 1 + (∫ u in (0 : ℝ)..Real.pi, rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|) /
      (∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u)) =
      ((∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u)) +
        ∫ u in (0 : ℝ)..Real.pi, rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|) /
      (∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u)) by field_simp [hD_pos.ne']]
  exact div_le_div_of_nonneg_right hdiff hD_pos.le

end EulerFourier

/- ### Section 2: Moment Bounds for K_1, K_2, K_3 -/

section Moments

/-- `S = ∑_{ℓ ≥ 1} 1 / ℓ^2 = π^2 / 6`. -/
private noncomputable def zetaTwo : ℝ :=
  ∑' l : ℕ, (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2

private lemma summable_zetaTwo : Summable (fun l : ℕ => (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [one_div, Real.summable_nat_pow_inv]
  exact h.comp_injective Nat.succ_injective

private lemma one_lt_zetaTwo : (1 : ℝ) < zetaTwo := by
  unfold zetaTwo
  have hle := summable_zetaTwo.sum_le_tsum (Finset.range 2) (fun _ _ => by positivity)
  have h2 : ∑ l ∈ Finset.range 2, (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2 = 5 / 4 := by
    simp [Finset.sum_range_succ]; norm_num
  linarith

private lemma zetaTwo_pos : 0 < zetaTwo := by linarith [one_lt_zetaTwo]

private lemma zetaTwo_lt : zetaTwo < 33 / 20 := by
  unfold zetaTwo
  rw [← summable_zetaTwo.sum_add_tsum_nat_add 10]
  have hhead : ∑ l ∈ Finset.range 10, (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2 < 155 / 100 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have htail_tele : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 10 : ℕ) : ℝ) - (1 : ℝ) / ((k + 11 : ℕ) : ℝ)) (1 / 10) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + 10 : ℕ) : ℝ) - (1 : ℝ) / ((k + 11 : ℕ) : ℝ)) =
          1 / 10 - 1 / ((N + 10 : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 10 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun N : ℕ => ((N + 10 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 10)
        have hfun : (fun N : ℕ => (1 : ℝ) / ((N + 10 : ℕ) : ℝ)) =
            (fun r : ℝ => r⁻¹) ∘ (fun N : ℕ => ((N + 10 : ℕ) : ℝ)) := by
          funext N; simp [one_div]
        rw [hfun]
        exact tendsto_inv_atTop_zero.comp hnat
      have hsub := tendsto_const_nhds (x := (1 / 10 : ℝ)).sub h0
      simpa only [sub_zero] using hsub
    · intro k
      have h1 : (0 : ℝ) < ((k + 10 : ℕ) : ℝ) := by positivity
      have h2 : ((k + 10 : ℕ) : ℝ) ≤ ((k + 11 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 10)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have htail_le : ∑' k : ℕ, (1 : ℝ) / ((k + 10 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 10 := by
    rw [← htail_tele.tsum_eq]
    refine Summable.tsum_le_tsum ?_ (summable_zetaTwo.comp_injective (add_left_injective 10)) htail_tele.summable
    intro k
    have h1 : (0 : ℝ) < ((k + 10 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((k + 11 : ℕ) : ℝ) := by positivity
    have hsub : (1 : ℝ) / ((k + 10 : ℕ) : ℝ) - (1 : ℝ) / ((k + 11 : ℕ) : ℝ) =
        1 / (((k + 10 : ℕ) : ℝ) * ((k + 11 : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']; push_cast; ring
    rw [hsub]
    apply one_div_le_one_div_of_le (by positivity)
    have hle : ((k + 10 : ℕ) : ℝ) ≤ ((k + 11 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 10)
    have hsq : ((k + 10 + 1 : ℕ) : ℝ) ^ 2 = ((k + 11 : ℕ) : ℝ) * ((k + 11 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hle h2.le
  linarith

/-- Universal summability of `m^s * r^s * exp(-t * m * r)` on `ℕ × ℕ` for `t > 0`. -/
private lemma summable_double_pow_exp {t : ℝ} (ht : 0 < t) (s : ℕ) :
    Summable (fun p : ℕ × ℕ =>
      ((p.1 + 1 : ℕ) : ℝ) ^ s * ((p.2 + 1 : ℕ) : ℝ) ^ s *
        Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))) := by
  let C : ℝ := ((s + 2).factorial : ℝ) / t ^ (s + 2)
  have hprod : Summable (fun p : ℕ × ℕ =>
      C * ((1 : ℝ) / ((p.1 + 1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ) ^ 2))) :=
    (Summable.mul_of_nonneg summable_zetaTwo summable_zetaTwo
      (fun _ => by positivity) (fun _ => by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun p => by positivity) ?_ hprod
  intro p
  set m : ℝ := ((p.1 + 1 : ℕ) : ℝ)
  set r : ℝ := ((p.2 + 1 : ℕ) : ℝ)
  have hm : 0 < m := by positivity
  have hr : 0 < r := by positivity
  have harg : 0 ≤ t * m * r := by positivity
  have hexp := Real.pow_div_factorial_le_exp (t * m * r) harg (s + 2)
  have hfac_pos : (0 : ℝ) < ((s + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (s + 2)
  have hexp_pos : 0 < Real.exp (t * m * r) := Real.exp_pos _
  have hinv : Real.exp (-t * m * r) ≤ ((s + 2).factorial : ℝ) / (t * m * r) ^ (s + 2) := by
    rw [show -t * m * r = -(t * m * r) by ring, Real.exp_neg]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hexp_pos.le)
    rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
    rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos] at hmul
    linarith
  have hbound : m ^ s * r ^ s * Real.exp (-t * m * r) ≤
      m ^ s * r ^ s * (((s + 2).factorial : ℝ) / (t * m * r) ^ (s + 2)) :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  refine hbound.trans_eq ?_
  dsimp only [C]
  have hpow : (t * m * r) ^ (s + 2) = t ^ (s + 2) * (m ^ s * m ^ 2) * (r ^ s * r ^ 2) := by
    rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  rw [hpow]
  field_simp [ht.ne', hm.ne', hr.ne']

/-- Moments `K1, K2, K3` of the partition generating function log-derivative. -/
private noncomputable def K1 (t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ) * Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))

private noncomputable def K2 (t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2 + 1 : ℕ) : ℝ) *
    Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))

private noncomputable def K3 (t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))

private lemma summable_K1 {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ => ((p.1 + 1 : ℕ) : ℝ) * Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (summable_double_pow_exp ht 1)
  intro p
  have hr : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.2
  have hle : ((p.1 + 1 : ℕ) : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) ^ 1 * ((p.2 + 1 : ℕ) : ℝ) ^ 1 := by
    simpa using le_mul_of_one_le_right (by positivity) hr
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma summable_K2 {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ => ((p.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2 + 1 : ℕ) : ℝ) *
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (summable_double_pow_exp ht 2)
  intro p
  have hr : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.2
  have hle : ((p.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2 + 1 : ℕ) : ℝ) ≤
      ((p.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma summable_K3 {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ => ((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (summable_double_pow_exp ht 3)
  intro p
  have hr : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.2
  have hle : ((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 ≤
      ((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) ^ 3 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpow : ((p.2 + 1 : ℕ) : ℝ) ^ 3 = ((p.2 + 1 : ℕ) : ℝ) ^ 2 * ((p.2 + 1 : ℕ) : ℝ) := by ring
    rw [hpow]; exact le_mul_of_one_le_right (by positivity) hr
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Profile functions `f1, f2, f3` on `(0, ∞)`. -/
private noncomputable def f1 (x : ℝ) : ℝ := x / (Real.exp x - 1)
private noncomputable def f2 (x : ℝ) : ℝ := (x / 2 / Real.sinh (x / 2)) ^ 2
private noncomputable def f3 (x : ℝ) : ℝ := 2 * (x / 2) ^ 3 * Real.cosh (x / 2) / (Real.sinh (x / 2)) ^ 3

private lemma tsum_geom_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' r : ℕ, q ^ (r + 1) = q / (1 - q) := by
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have hfun : (fun r : ℕ => q ^ (r + 1)) = fun r : ℕ => q * q ^ r := by
    funext r; rw [pow_succ']
  rw [hfun, div_eq_mul_inv]
  exact hg.tsum_eq

private lemma tsum_nat_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * q ^ (r + 1) = q / (1 - q) ^ 2 := by
  have hsum : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * q ^ (r + 1)) := by
    have h1 := summable_geometric_of_lt_one hq0 hq1
    -- `r + 1 ≤ C * (1 / √q)^r` or use `summable_double_pow_exp` for `q > 0`
    by_cases hq : q = 0
    · subst hq; simp
    · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
      set a := -Real.log q
      have ha : 0 < a := neg_pos.mpr (Real.log_neg hqpos hq1)
      have hdom := (summable_double_pow_exp ha 1).comp_injective (Prod.mk_right_injective 0)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hdom
      intro r
      have hexp : Real.exp (-a * ((0 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) = q ^ (r + 1) := by
        simp only [a, Nat.cast_zero, zero_add, Nat.cast_one, mul_one, neg_neg]
        rw [Real.exp_mul, Real.exp_log hqpos, Real.rpow_natCast]
      dsimp only [Function.comp_apply]
      rw [hexp]
      simp
  have hshift : (1 - q) * (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * q ^ (r + 1)) = ∑' r : ℕ, q ^ (r + 1) := by
    rw [sub_mul, one_mul, ← tsum_mul_left]
    have hsum2 : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * q ^ (r + 2)) :=
      (hsum.mul_left q).congr fun r => by rw [pow_succ']; ring
    have hsum_succ : Summable (fun r : ℕ => ((r + 1 + 1 : ℕ) : ℝ) * q ^ (r + 1 + 1)) :=
      hsum.comp_injective Nat.succ_injective
    have hmul_eq : ∑' r : ℕ, q * (((r + 1 : ℕ) : ℝ) * q ^ (r + 1)) =
        ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * q ^ (r + 2) := by
      apply tsum_congr; intro r; rw [pow_succ']; ring
    rw [hmul_eq, hsum.tsum_eq_zero_add, add_sub_assoc, ← hsum_succ.tsum_sub hsum2]
    have hdiff : ∑' r : ℕ, (((r + 1 + 1 : ℕ) : ℝ) * q ^ (r + 1 + 1) - ((r + 1 : ℕ) : ℝ) * q ^ (r + 2)) =
        ∑' r : ℕ, q ^ (r + 2) := by
      apply tsum_congr; intro r; push_cast; ring
    rw [hdiff]
    have hg : Summable (fun r : ℕ => q ^ (r + 1)) := (summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective
    rw [hg.tsum_eq_zero_add]
    simp
  rw [tsum_geom_succ hq0 hq1] at hshift
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  field_simp [hne] at hshift ⊢
  linarith

private lemma tsum_nat_sq_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 1) = q * (1 + q) / (1 - q) ^ 3 := by
  have hsum : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 1)) := by
    by_cases hq : q = 0
    · subst hq; simp
    · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
      set a := -Real.log q
      have ha : 0 < a := neg_pos.mpr (Real.log_neg hqpos hq1)
      have hdom := (summable_double_pow_exp ha 2).comp_injective (Prod.mk_right_injective 0)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hdom
      intro r
      have hexp : Real.exp (-a * ((0 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) = q ^ (r + 1) := by
        simp only [a, Nat.cast_zero, zero_add, Nat.cast_one, mul_one, neg_neg]
        rw [Real.exp_mul, Real.exp_log hqpos, Real.rpow_natCast]
      dsimp only [Function.comp_apply]
      rw [hexp]
      simp
  have hsum1 : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * q ^ (r + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hsum
    intro r
    have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hq0 _)
  have hg : Summable (fun r : ℕ => q ^ (r + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective
  have hshift : (1 - q) * (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 1)) =
      2 * (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * q ^ (r + 1)) - ∑' r : ℕ, q ^ (r + 1) := by
    rw [sub_mul, one_mul, ← tsum_mul_left]
    have hsum2 : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 2)) :=
      (hsum.mul_left q).congr fun r => by rw [pow_succ']; ring
    have hsum_succ : Summable (fun r : ℕ => ((r + 1 + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 1 + 1)) :=
      hsum.comp_injective Nat.succ_injective
    have hmul_eq : ∑' r : ℕ, q * (((r + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 1)) =
        ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 2) := by
      apply tsum_congr; intro r; rw [pow_succ']; ring
    rw [hmul_eq, hsum.tsum_eq_zero_add, add_sub_assoc, ← hsum_succ.tsum_sub hsum2]
    have hdiff : ∑' r : ℕ, (((r + 1 + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 1 + 1) - ((r + 1 : ℕ) : ℝ) ^ 2 * q ^ (r + 2)) =
        ∑' r : ℕ, (2 * (((r + 1 + 1 : ℕ) : ℝ) * q ^ (r + 1 + 1)) - q ^ (r + 1 + 1)) := by
      apply tsum_congr; intro r; push_cast; ring
    have hsum1_s : Summable (fun r : ℕ => 2 * (((r + 1 + 1 : ℕ) : ℝ) * q ^ (r + 1 + 1))) :=
      (hsum1.comp_injective Nat.succ_injective).mul_left 2
    have hg_s : Summable (fun r : ℕ => q ^ (r + 1 + 1)) :=
      hg.comp_injective Nat.succ_injective
    rw [hdiff, hsum1_s.tsum_sub hg_s, tsum_mul_left]
    rw [hsum1.tsum_eq_zero_add, hg.tsum_eq_zero_add]
    simp; ring
  rw [tsum_nat_mul_geom hq0 hq1, tsum_geom_succ hq0 hq1] at hshift
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  field_simp [hne] at hshift ⊢
  linarith

private lemma f1_eq_tsum {x : ℝ} (hx : 0 < x) :
    f1 x = ∑' r : ℕ, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
  have hq0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [tsum_mul_left]
  have hpow : (fun r : ℕ => Real.exp (-((r + 1 : ℕ) : ℝ) * x)) = fun r : ℕ => (Real.exp (-x)) ^ (r + 1) := by
    funext r; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hpow, tsum_geom_succ hq0 hq1]
  unfold f1
  have h1 : Real.exp x - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hx]
  have h2 : 1 - Real.exp (-x) ≠ 0 := by linarith
  rw [Real.exp_neg]
  field_simp [h1, h2, (Real.exp_pos x).ne']

private lemma f2_eq_tsum {x : ℝ} (hx : 0 < x) :
    f2 x = ∑' r : ℕ, x ^ 2 * ((r + 1 : ℕ) : ℝ) * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
  have hq0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : (fun r : ℕ => x ^ 2 * ((r + 1 : ℕ) : ℝ) * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) =
      fun r : ℕ => x ^ 2 * (((r + 1 : ℕ) : ℝ) * (Real.exp (-x)) ^ (r + 1)) := by
    funext r; rw [← Real.exp_nat_mul, mul_assoc]; congr 2; ring
  rw [hrew, tsum_mul_left, tsum_nat_mul_geom hq0 hq1]
  unfold f2
  rw [Real.sinh_eq]
  have hsh : Real.exp (x / 2) - Real.exp (-(x / 2)) ≠ 0 := by
    have : Real.exp (-(x / 2)) < Real.exp (x / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have h2 : 1 - Real.exp (-x) ≠ 0 := by linarith
  have hexp_half : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_id : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hsq : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 * Real.exp (-x) = (1 - Real.exp (-x)) ^ 2 := by
    rw [hexp_half]
    calc (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 * (Real.exp (-(x / 2)) * Real.exp (-(x / 2)))
        = ((Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (-(x / 2))) ^ 2 := by ring
      _ = (Real.exp (x / 2) * Real.exp (-(x / 2)) - Real.exp (-(x / 2)) * Real.exp (-(x / 2))) ^ 2 := by ring
      _ = (1 - Real.exp (-(x / 2)) * Real.exp (-(x / 2))) ^ 2 := by rw [hexp_id]
  field_simp [hsh, h2]
  nlinarith [hsq]

private lemma f3_eq_tsum {x : ℝ} (hx : 0 < x) :
    f3 x = ∑' r : ℕ, x ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
  have hq0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : (fun r : ℕ => x ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) =
      fun r : ℕ => x ^ 3 * (((r + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-x)) ^ (r + 1)) := by
    funext r; rw [← Real.exp_nat_mul, mul_assoc]; congr 2; ring
  rw [hrew, tsum_mul_left, tsum_nat_sq_mul_geom hq0 hq1]
  unfold f3
  rw [Real.sinh_eq, Real.cosh_eq]
  have hsh : Real.exp (x / 2) - Real.exp (-(x / 2)) ≠ 0 := by
    have : Real.exp (-(x / 2)) < Real.exp (x / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have h2 : 1 - Real.exp (-x) ≠ 0 := by linarith
  have hexp_half : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_id : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  set a := Real.exp (x / 2)
  set b := Real.exp (-(x / 2))
  have hab : a * b = 1 := hexp_id
  have h1 : (a - b) * b = 1 - b ^ 2 := by linear_combination hab
  have h3 : (a + b) * b = 1 + b ^ 2 := by linear_combination hab
  rw [hexp_half]
  have h2' : 1 - b ^ 2 ≠ 0 := by rwa [← hexp_half]
  change 2 * (x / 2) ^ 3 * ((a + b) / 2) / ((a - b) / 2) ^ 3 = x ^ 3 * (b ^ 2 * (1 + b ^ 2) / (1 - b ^ 2) ^ 3)
  field_simp [hsh, h2']
  have hc1 : (a - b) ^ 3 * b ^ 3 = (1 - b ^ 2) ^ 3 := by
    calc (a - b) ^ 3 * b ^ 3 = ((a - b) * b) ^ 3 := by ring
      _ = (1 - b ^ 2) ^ 3 := by rw [h1]
  have hc2 : (a + b) * b * (1 - b ^ 2) ^ 3 = (1 + b ^ 2) * ((a - b) ^ 3 * b ^ 3) := by
    rw [h3, hc1]
  have hb : b ≠ 0 := (Real.exp_pos _).ne'
  have hc3 : (a + b) * (1 - b ^ 2) ^ 3 = (1 + b ^ 2) * (a - b) ^ 3 * b ^ 2 := by
    apply mul_right_cancel₀ hb
    linarith [hc2]
  linear_combination hc3

private lemma f1_le_one {x : ℝ} (hx : 0 < x) : f1 x ≤ 1 := by
  unfold f1
  have hpos : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx]
  rw [div_le_one hpos]
  linarith [Real.add_one_le_exp x]

private lemma f1_antitone : AntitoneOn f1 (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    have hx' : 0 < x := Set.mem_Ioi.mp hx
    exact (continuousAt_id.div ((Real.continuous_exp.continuousAt).sub continuousAt_const)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx')).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 0 < x := Set.mem_Ioi.mp hx
    exact (differentiableAt_id.div ((Real.hasDerivAt_exp x).differentiableAt.sub (differentiableAt_const 1))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx')).ne').differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 0 < x := Set.mem_Ioi.mp hx
    have hpos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx')
    have hd : HasDerivAt f1 ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x := by
        simpa using (Real.hasDerivAt_exp x).sub_const 1
      exact h1.div h2 hpos.ne'
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hle := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun z : ℝ => z * Real.cosh z - Real.sinh z) (y * Real.sinh y) y := by
        have h1 : HasDerivAt (fun z : ℝ => z * Real.cosh z) (1 * Real.cosh y + y * Real.sinh y) y :=
          (hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)
        have h2 := Real.hasDerivAt_sinh y
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      exact mul_nonneg (Set.mem_Ioi.mp hy).le (Real.sinh_nonneg_iff.mpr (Set.mem_Ioi.mp hy).le)
  have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hu) hu
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma f2_antitone : AntitoneOn f2 (Set.Ioi 0) := by
  have hbase : AntitoneOn (fun u : ℝ => u / Real.sinh u) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro u hu
      exact (continuousAt_id.div Real.continuous_sinh.continuousAt
        (Real.sinh_pos_iff.mpr (Set.mem_Ioi.mp hu)).ne').continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (differentiableAt_id.div (Real.hasDerivAt_sinh u).differentiableAt
        (Real.sinh_pos_iff.mpr (Set.mem_Ioi.mp hu)).ne').differentiableWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
      have hd : HasDerivAt (fun z : ℝ => z / Real.sinh z) ((1 * Real.sinh u - u * Real.cosh u) / Real.sinh u ^ 2) u :=
        (hasDerivAt_id u).div (Real.hasDerivAt_sinh u) hsh.ne'
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      linarith [sinh_le_mul_cosh (Set.mem_Ioi.mp hu).le]
  intro x hx y hy hxy
  unfold f2
  have hx2 : 0 < x / 2 := half_pos (Set.mem_Ioi.mp hx)
  have hy2 : 0 < y / 2 := half_pos (Set.mem_Ioi.mp hy)
  have hle := hbase hx2 hy2 (by linarith)
  have hnn : 0 ≤ (y / 2) / Real.sinh (y / 2) := div_nonneg hy2.le (Real.sinh_pos_iff.mpr hy2).le
  exact pow_le_pow_left₀ hnn hle 2

private lemma f3_antitone : AntitoneOn f3 (Set.Ioi 0) := by
  have haux : ∀ u : ℝ, 0 ≤ u → 3 * Real.sinh u * Real.cosh u ≤ 3 * u + 2 * u * Real.sinh u ^ 2 := by
    intro u hu
    have hmono : MonotoneOn (fun y : ℝ => 3 * y + 2 * y * Real.sinh y ^ 2 - 3 * Real.sinh y * Real.cosh y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous _).continuousOn
      · exact (by fun_prop : Differentiable ℝ _).differentiableOn
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun z : ℝ => 3 * z + 2 * z * Real.sinh z ^ 2 - 3 * Real.sinh z * Real.cosh z)
            (4 * Real.sinh y * (y * Real.cosh y - Real.sinh y)) y := by
          have h1 : HasDerivAt (fun z : ℝ => 3 * z) 3 y := by simpa using (hasDerivAt_id' y).const_mul 3
          have h2 : HasDerivAt (fun z : ℝ => 2 * z * Real.sinh z ^ 2)
              (2 * Real.sinh y ^ 2 + 2 * y * (2 * Real.sinh y * Real.cosh y)) y := by
            have ha : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
            have hb : HasDerivAt (fun z : ℝ => Real.sinh z ^ 2) (2 * Real.sinh y * Real.cosh y) y :=
              ((Real.hasDerivAt_sinh y).pow 2).congr_deriv (by norm_num)
            exact ha.mul hb
          have h3 : HasDerivAt (fun z : ℝ => 3 * Real.sinh z * Real.cosh z)
              (3 * Real.cosh y * Real.cosh y + 3 * Real.sinh y * Real.sinh y) y := by
            have ha : HasDerivAt (fun z : ℝ => 3 * Real.sinh z) (3 * Real.cosh y) y :=
              (Real.hasDerivAt_sinh y).const_mul 3
            exact ha.mul (Real.hasDerivAt_cosh y)
          exact ((h1.add h2).sub h3).congr_deriv (by
            have hcs := Real.cosh_sq_sub_sinh_sq y
            nlinarith [hcs])
        rw [hd.deriv]
        have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr hy0))
          (sub_nonneg.mpr (sinh_le_mul_cosh hy0))
    have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hu) hu
    simp only [mul_zero, Real.sinh_zero, sq, zero_mul, add_zero, sub_zero] at h0
    linarith
  have hbase : AntitoneOn (fun u : ℝ => u ^ 3 * Real.cosh u / Real.sinh u ^ 3) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro u hu
      exact (((continuousAt_id.pow 3).mul Real.continuous_cosh.continuousAt).div
        (Real.continuous_sinh.continuousAt.pow 3)
        (pow_ne_zero 3 (Real.sinh_pos_iff.mpr (Set.mem_Ioi.mp hu)).ne')).continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (((differentiableAt_id.pow 3).mul (Real.hasDerivAt_cosh u).differentiableAt).div
        ((Real.hasDerivAt_sinh u).differentiableAt.pow 3)
        (pow_ne_zero 3 (Real.sinh_pos_iff.mpr (Set.mem_Ioi.mp hu)).ne')).differentiableWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
      have hd : HasDerivAt (fun z : ℝ => z ^ 3 * Real.cosh z / Real.sinh z ^ 3)
          (((3 * u ^ 2 * Real.cosh u + u ^ 3 * Real.sinh u) * Real.sinh u ^ 3 -
            u ^ 3 * Real.cosh u * (3 * Real.sinh u ^ 2 * Real.cosh u)) / (Real.sinh u ^ 3) ^ 2) u := by
        have hnum : HasDerivAt (fun z : ℝ => z ^ 3 * Real.cosh z) (3 * u ^ 2 * Real.cosh u + u ^ 3 * Real.sinh u) u := by
          have ha : HasDerivAt (fun z : ℝ => z ^ 3) (3 * u ^ 2) u :=
            (hasDerivAt_pow 3 u).congr_deriv (by norm_num)
          exact ha.mul (Real.hasDerivAt_cosh u)
        have hden : HasDerivAt (fun z : ℝ => Real.sinh z ^ 3) (3 * Real.sinh u ^ 2 * Real.cosh u) u :=
          ((Real.hasDerivAt_sinh u).pow 3).congr_deriv (by norm_num)
        exact hnum.div hden (pow_ne_zero 3 hsh.ne')
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hfac : (3 * u ^ 2 * Real.cosh u + u ^ 3 * Real.sinh u) * Real.sinh u ^ 3 -
          u ^ 3 * Real.cosh u * (3 * Real.sinh u ^ 2 * Real.cosh u) =
          u ^ 2 * Real.sinh u ^ 2 * (3 * Real.sinh u * Real.cosh u - (3 * u + 2 * u * Real.sinh u ^ 2)) := by
        have hcs := Real.cosh_sq_sub_sinh_sq u
        linear_combination -3 * u ^ 3 * Real.sinh u ^ 2 * hcs
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (haux u (Set.mem_Ioi.mp hu).le))
  intro x hx y hy hxy
  unfold f3
  have hx2 : 0 < x / 2 := half_pos (Set.mem_Ioi.mp hx)
  have hy2 : 0 < y / 2 := half_pos (Set.mem_Ioi.mp hy)
  have hle := hbase hx2 hy2 (by linarith)
  have hrew : ∀ z : ℝ, 2 * (z / 2) ^ 3 * Real.cosh (z / 2) / Real.sinh (z / 2) ^ 3 =
      2 * ((z / 2) ^ 3 * Real.cosh (z / 2) / Real.sinh (z / 2) ^ 3) := fun z => by ring
  rw [hrew x, hrew y]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

/-- Elementary antiderivative integrals of `x^s * exp(-r * x)` on `[0, R]`. -/
private lemma integral_x_exp_le {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, x * Real.exp (-r * x) = (1 - (r * R + 1) * Real.exp (-r * R)) / r ^ 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -((r * y + 1) * Real.exp (-r * y)) / r ^ 2) (x * Real.exp (-r * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => r * y + 1) r x := by
      simpa using ((hasDerivAt_id x).const_mul r).add_const 1
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-r * y)) (Real.exp (-r * x) * (-r)) x := by
      have ha : HasDerivAt (fun y : ℝ => -r * y) (-r) x := by simpa using (hasDerivAt_id x).const_mul (-r)
      exact ha.exp
    have h3 := (h1.mul h2).neg.div_const (r ^ 2)
    exact h3.congr_deriv (by field_simp [hr.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, zero_add, Real.exp_zero, mul_one]
  ring

private lemma integral_x2_exp_le {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, x ^ 2 * Real.exp (-r * x) ≤ 2 / r ^ 3 := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => -(((r * y) ^ 2 + 2 * r * y + 2) * Real.exp (-r * y)) / r ^ 3)
      (x ^ 2 * Real.exp (-r * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (r * y) ^ 2 + 2 * r * y + 2) (2 * r ^ 2 * x + 2 * r) x := by
      have ha : HasDerivAt (fun y : ℝ => (r * y) ^ 2) (2 * r ^ 2 * x) x :=
        (((hasDerivAt_id' x).const_mul r).pow 2).congr_deriv (by norm_num; ring)
      have hb : HasDerivAt (fun y : ℝ => 2 * r * y) (2 * r) x := by
        simpa using (hasDerivAt_id' x).const_mul (2 * r)
      exact (ha.add hb).add_const 2
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-r * y)) (Real.exp (-r * x) * (-r)) x := by
      have ha : HasDerivAt (fun y : ℝ => -r * y) (-r) x := by simpa using (hasDerivAt_id' x).const_mul (-r)
      exact ha.exp
    have h3 := (h1.mul h2).neg.div_const (r ^ 3)
    exact h3.congr_deriv (by field_simp [hr.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.exp_zero, mul_one, neg_div, sub_neg_eq_add]
  have hnn : 0 ≤ ((r * R) ^ 2 + 2 * r * R + 2) * Real.exp (-r * R) / r ^ 3 := by positivity
  linarith

private lemma integral_x3_exp_le {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, x ^ 3 * Real.exp (-r * x) ≤ 6 / r ^ 4 := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => -(((r * y) ^ 3 + 3 * (r * y) ^ 2 + 6 * r * y + 6) * Real.exp (-r * y)) / r ^ 4)
      (x ^ 3 * Real.exp (-r * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (r * y) ^ 3 + 3 * (r * y) ^ 2 + 6 * r * y + 6)
        (3 * r ^ 3 * x ^ 2 + 6 * r ^ 2 * x + 6 * r) x := by
      have ha : HasDerivAt (fun y : ℝ => (r * y) ^ 3) (3 * r ^ 3 * x ^ 2) x :=
        (((hasDerivAt_id' x).const_mul r).pow 3).congr_deriv (by norm_num; ring)
      have hb : HasDerivAt (fun y : ℝ => 3 * (r * y) ^ 2) (6 * r ^ 2 * x) x :=
        ((((hasDerivAt_id' x).const_mul r).pow 2).const_mul 3).congr_deriv (by norm_num; ring)
      have hc : HasDerivAt (fun y : ℝ => 6 * r * y) (6 * r) x := by
        simpa using (hasDerivAt_id' x).const_mul (6 * r)
      exact ((ha.add hb).add hc).add_const 6
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-r * y)) (Real.exp (-r * x) * (-r)) x := by
      have ha : HasDerivAt (fun y : ℝ => -r * y) (-r) x := by simpa using (hasDerivAt_id' x).const_mul (-r)
      exact ha.exp
    have h3 := (h1.mul h2).neg.div_const (r ^ 4)
    exact h3.congr_deriv (by field_simp [hr.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    zero_add, Real.exp_zero, mul_one, neg_div, sub_neg_eq_add]
  have hnn : 0 ≤ ((r * R) ^ 3 + 3 * (r * R) ^ 2 + 6 * r * R + 6) * Real.exp (-r * R) / r ^ 4 := by positivity
  linarith

/-- Right Riemann sum bound for a nonnegative antitone function on `(0, ∞)` integrable on `(0, R]`. -/
private lemma right_riemann_le_lintegral {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_nn : ∀ x > 0, 0 ≤ f x) {t : ℝ} (ht : 0 < t) (M : ℕ) :
    ENNReal.ofReal (t * ∑ m ∈ Finset.range M, f (((m + 1 : ℕ) : ℝ) * t)) ≤
      ∫⁻ x in Set.Ioc (0 : ℝ) ((M : ℝ) * t), ENNReal.ofReal (f x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add,
      ENNReal.ofReal_add (mul_nonneg ht.le (Finset.sum_nonneg fun m _ => hf_nn _ (by positivity)))
        (mul_nonneg ht.le (hf_nn _ (by positivity)))]
    have hsplit : Set.Ioc (0 : ℝ) (((M + 1 : ℕ) : ℝ) * t) =
        Set.Ioc (0 : ℝ) ((M : ℝ) * t) ∪ Set.Ioc ((M : ℝ) * t) (((M + 1 : ℕ) : ℝ) * t) := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union]
      have hle : (M : ℝ) * t ≤ ((M + 1 : ℕ) : ℝ) * t := by
        apply mul_le_mul_of_nonneg_right _ ht.le; exact_mod_cast Nat.le_succ M
      constructor
      · intro ⟨h0, h1⟩
        by_cases hx : x ≤ (M : ℝ) * t
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr ⟨lt_of_not_ge hx, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · exact ⟨h0, h1.trans hle⟩
        · exact ⟨lt_of_le_of_lt (by positivity) h0, h1⟩
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((M : ℝ) * t)) (Set.Ioc ((M : ℝ) * t) (((M + 1 : ℕ) : ℝ) * t)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2.1
    rw [hsplit, MeasureTheory.lintegral_union measurableSet_Ioc hdisj]
    refine add_le_add ih ?_
    have hconst : ENNReal.ofReal (t * f (((M + 1 : ℕ) : ℝ) * t)) =
        ∫⁻ _ in Set.Ioc ((M : ℝ) * t) (((M + 1 : ℕ) : ℝ) * t), ENNReal.ofReal (f (((M + 1 : ℕ) : ℝ) * t)) := by
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
      rw [show ((M + 1 : ℕ) : ℝ) * t - (M : ℝ) * t = t by push_cast; ring]
      rw [← ENNReal.ofReal_mul (hf_nn _ (by positivity)), mul_comm]
    rw [hconst]
    refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hx.1
    exact ENNReal.ofReal_le_ofReal (hf_anti hxpos (Set.mem_Ioi.mpr (by positivity)) hx.2)

/-- Moment bounds for `K1`, `K2`, `K3` for all `t > 0`. -/
private lemma K1_le {t : ℝ} (ht : 0 < t) : K1 t ≤ zetaTwo / t ^ 2 := by
  have hsum := summable_K1 ht
  have hK1_eq : K1 t = t⁻¹ * ∑' m : ℕ, f1 (((m + 1 : ℕ) : ℝ) * t) := by
    unfold K1
    rw [hsum.tsum_prod, ← tsum_mul_left]
    apply tsum_congr; intro m
    rw [f1_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    have hmul : t⁻¹ * (((m + 1 : ℕ) : ℝ) * t * Real.exp (-((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t))) =
        ((m + 1 : ℕ) : ℝ) * Real.exp (-t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
      rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
      field_simp [ht.ne']
    exact hmul.symm
  rw [hK1_eq]
  have hsum_f : Summable (fun m : ℕ => f1 (((m + 1 : ℕ) : ℝ) * t)) := by
    have hmul := hsum.prod.mul_left t
    refine hmul.congr fun m => ?_
    rw [f1_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
    ring
  have hbound : ∑' m : ℕ, f1 (((m + 1 : ℕ) : ℝ) * t) ≤ zetaTwo / t := by
    rw [le_div_iff₀ ht, mul_comm]
    rw [← tsum_mul_left]
    apply (hsum_f.mul_left t).tsum_le_of_sum_range_le
    intro M
    rw [← Finset.mul_sum]
    have hle := right_riemann_le_lintegral f1_antitone (fun x hx => by
      unfold f1; exact div_nonneg hx.le (by linarith [Real.one_lt_exp_iff.mpr hx])) ht M
    have hlint : ∫⁻ x in Set.Ioc (0 : ℝ) ((M : ℝ) * t), ENNReal.ofReal (f1 x) ≤ ENNReal.ofReal zetaTwo := by
      have hrew : ∀ x ∈ Set.Ioc (0 : ℝ) ((M : ℝ) * t),
          ENNReal.ofReal (f1 x) = ∑' r : ℕ, ENNReal.ofReal (x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) := by
        intro x hx
        rw [f1_eq_tsum hx.1, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg hx.1.le (Real.exp_pos _).le)]
        have hq0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
        have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hx.1])
        have hpow : (fun r : ℕ => x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) =
            fun r : ℕ => x * (Real.exp (-x)) ^ (r + 1) := by
          funext r; rw [← Real.exp_nat_mul]; congr 2; ring
        rw [hpow]
        exact ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective).mul_left x
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hrew]
      rw [MeasureTheory.lintegral_tsum (f := fun r x => ENNReal.ofReal (x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)))
        (fun r => (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.aemeasurable)]
      unfold zetaTwo
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_zetaTwo]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous _).integrableOn_Ioc)
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => mul_nonneg hx.1.le (Real.exp_pos _).le)]
      rw [← intervalIntegral.integral_of_le (by positivity)]
      rw [integral_x_exp_le (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ (((r + 1 : ℕ) : ℝ) * ((M : ℝ) * t) + 1) * Real.exp (-((r + 1 : ℕ) : ℝ) * ((M : ℝ) * t)) := by positivity
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff zetaTwo_pos.le).mp (hle.trans hlint)
  calc t⁻¹ * ∑' m : ℕ, f1 (((m + 1 : ℕ) : ℝ) * t) ≤ t⁻¹ * (zetaTwo / t) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht.le)
    _ = zetaTwo / t ^ 2 := by field_simp [ht.ne']

private lemma K1_ge {t : ℝ} (ht : 0 < t) : zetaTwo / t ^ 2 - 1 / t ≤ K1 t := by
  have hsum := summable_K1 ht
  have hK1_eq : K1 t = t⁻¹ * ∑' m : ℕ, f1 (((m + 1 : ℕ) : ℝ) * t) := by
    unfold K1
    rw [hsum.tsum_prod, ← tsum_mul_left]
    apply tsum_congr; intro m
    rw [f1_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    have hmul : t⁻¹ * (((m + 1 : ℕ) : ℝ) * t * Real.exp (-((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t))) =
        ((m + 1 : ℕ) : ℝ) * Real.exp (-t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
      rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
      field_simp [ht.ne']
    exact hmul.symm
  have hsum_f : Summable (fun m : ℕ => f1 (((m + 1 : ℕ) : ℝ) * t)) := by
    have hmul := hsum.prod.mul_left t
    refine hmul.congr fun m => ?_
    rw [f1_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
    ring
  suffices hgoal : zetaTwo ≤ t + t * ∑' m : ℕ, f1 (((m + 1 : ℕ) : ℝ) * t) by
    rw [hK1_eq]
    have hdiv := div_le_div_of_nonneg_right hgoal (sq_nonneg t)
    have h1 : (t + t * ∑' m : ℕ, f1 (((m + 1 : ℕ) : ℝ) * t)) / t ^ 2 =
        1 / t + t⁻¹ * ∑' m : ℕ, f1 (((m + 1 : ℕ) : ℝ) * t) := by field_simp [ht.ne']
    linarith
  -- Show every finite partial sum `∑_{r < N} 1/(r+1)^2 ≤ t + t * ∑' m, f1((m+1)t)` by letting `M → ∞`.
  apply summable_zetaTwo.tsum_le_of_sum_range_le
  intro N
  have hlim : Tendsto (fun M : ℕ => ∑ r ∈ Finset.range N,
      (1 - (((r + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) * t) + 1) *
        Real.exp (-((r + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) * t))) / ((r + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (∑ r ∈ Finset.range N, (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2)) := by
    refine tendsto_finset_sum _ fun r _ => ?_
    have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have harg : Tendsto (fun M : ℕ => ((r + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) * t)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const ht |>.const_mul_atTop hr
    have hzero : Tendsto (fun y : ℝ => (y + 1) * Real.exp (-y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      simpa [add_mul, one_mul] using h1.add h2
    have hcomp := hzero.comp harg
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hcomp
    have hdiv := hsub.div_const (((r + 1 : ℕ) : ℝ) ^ 2)
    rw [sub_zero] at hdiv
    exact hdiv.congr fun M => by
      dsimp only [Function.comp_apply]
      rw [show -(((r + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) * t)) = -((r + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) * t) by ring]
  refine le_of_tendsto hlim (Eventually.of_forall fun M => ?_)
  set R : ℝ := ((M + 1 : ℕ) : ℝ) * t
  have hR : 0 ≤ R := by positivity
  -- Bound the finite sum of integrals by `∫_0^R f1 ≤ t + t * ∑_{m < M} f1((m+1)t)`.
  have hfin_le : ∑ r ∈ Finset.range N,
      (1 - (((r + 1 : ℕ) : ℝ) * R + 1) * Real.exp (-((r + 1 : ℕ) : ℝ) * R)) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
      t + t * ∑ m ∈ Finset.range M, f1 (((m + 1 : ℕ) : ℝ) * t) := by
    have hsum_int : ∑ r ∈ Finset.range N,
        (1 - (((r + 1 : ℕ) : ℝ) * R + 1) * Real.exp (-((r + 1 : ℕ) : ℝ) * R)) / ((r + 1 : ℕ) : ℝ) ^ 2 =
        ∫ x in (0 : ℝ)..R, ∑ r ∈ Finset.range N, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
      rw [intervalIntegral.integral_finset_sum (fun r _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl; intro r _
      exact (integral_x_exp_le (by positivity) hR).symm
    rw [hsum_int]
    -- Split `∫_0^((M+1)*t)` into `[0, t]` + `∑_{m < M} [(m+1)t, (m+2)t]`.
    have hsplit : ∀ k : ℕ, ∫ x in (0 : ℝ)..(((k + 1 : ℕ) : ℝ) * t),
        ∑ r ∈ Finset.range N, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x) ≤
        t + t * ∑ m ∈ Finset.range k, f1 (((m + 1 : ℕ) : ℝ) * t) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, Finset.range_zero, Finset.sum_empty,
          mul_zero, add_zero]
        have h1 : ∫ x in (0 : ℝ)..t, ∑ r ∈ Finset.range N, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x) ≤
            ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on ht.le
            ((by fun_prop : Continuous _).intervalIntegrable _ _) (intervalIntegrable_const)
          intro x hx
          by_cases hx0 : x = 0
          · subst hx0; simp
          · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
            have hq0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
            have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            have hsr : Summable (fun r : ℕ => x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) := by
              have hpow : (fun r : ℕ => x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) =
                  fun r : ℕ => x * (Real.exp (-x)) ^ (r + 1) := by
                funext r; rw [← Real.exp_nat_mul]; congr 2; ring
              rw [hpow]
              exact ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective).mul_left x
            calc ∑ r ∈ Finset.range N, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)
                ≤ ∑' r : ℕ, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x) :=
                  hsr.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
              _ = f1 x := (f1_eq_tsum hxpos).symm
              _ ≤ 1 := f1_le_one hxpos
        simpa [intervalIntegral.integral_const] using h1
      | succ k ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous _).intervalIntegrable 0 (((k + 1 : ℕ) : ℝ) * t))
          ((by fun_prop : Continuous _).intervalIntegrable (((k + 1 : ℕ) : ℝ) * t) (((k + 2 : ℕ) : ℝ) * t))]
        rw [Finset.sum_range_succ, mul_add, ← add_assoc]
        refine add_le_add ih ?_
        have hle_ab : ((k + 1 : ℕ) : ℝ) * t ≤ ((k + 2 : ℕ) : ℝ) * t := by
          apply mul_le_mul_of_nonneg_right _ ht.le; exact_mod_cast Nat.le_succ (k + 1)
        have hstep : ∫ x in (((k + 1 : ℕ) : ℝ) * t)..(((k + 2 : ℕ) : ℝ) * t),
            ∑ r ∈ Finset.range N, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x) ≤
            ∫ _ in (((k + 1 : ℕ) : ℝ) * t)..(((k + 2 : ℕ) : ℝ) * t), f1 (((k + 1 : ℕ) : ℝ) * t) := by
          apply intervalIntegral.integral_mono_on hle_ab
            ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
          intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
          have hq0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
          have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have hsr : Summable (fun r : ℕ => x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) := by
            have hpow : (fun r : ℕ => x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) =
                fun r : ℕ => x * (Real.exp (-x)) ^ (r + 1) := by
              funext r; rw [← Real.exp_nat_mul]; congr 2; ring
            rw [hpow]
            exact ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective).mul_left x
          calc ∑ r ∈ Finset.range N, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x)
              ≤ ∑' r : ℕ, x * Real.exp (-((r + 1 : ℕ) : ℝ) * x) :=
                hsr.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
            _ = f1 x := (f1_eq_tsum hxpos).symm
            _ ≤ f1 (((k + 1 : ℕ) : ℝ) * t) := f1_antitone (Set.mem_Ioi.mpr (by positivity)) hxpos hx.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
        have hlen : ((k + 2 : ℕ) : ℝ) * t - ((k + 1 : ℕ) : ℝ) * t = t := by push_cast; ring
        rw [hlen] at hstep
        exact hstep
    exact hsplit M
  refine hfin_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht.le))
  exact hsum_f.sum_le_tsum (Finset.range M) (fun m _ => by
    unfold f1
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * t := by positivity
    exact div_nonneg hm.le (sub_pos.mpr (Real.one_lt_exp_iff.mpr hm)).le)

private lemma K2_le {t : ℝ} (ht : 0 < t) : K2 t ≤ 2 * zetaTwo / t ^ 3 := by
  have hsum := summable_K2 ht
  have hK2_eq : K2 t = (t ^ 2)⁻¹ * ∑' m : ℕ, f2 (((m + 1 : ℕ) : ℝ) * t) := by
    unfold K2
    rw [hsum.tsum_prod, ← tsum_mul_left]
    apply tsum_congr; intro m
    rw [f2_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    have hmul : (t ^ 2)⁻¹ * ((((m + 1 : ℕ) : ℝ) * t) ^ 2 * ((r + 1 : ℕ) : ℝ) *
        Real.exp (-((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t))) =
        ((m + 1 : ℕ) : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) *
          Real.exp (-t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
      rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
      field_simp [ht.ne']
    exact hmul.symm
  rw [hK2_eq]
  have hsum_f : Summable (fun m : ℕ => f2 (((m + 1 : ℕ) : ℝ) * t)) := by
    have hmul := hsum.prod.mul_left (t ^ 2)
    refine hmul.congr fun m => ?_
    rw [f2_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
    ring
  have hbound : ∑' m : ℕ, f2 (((m + 1 : ℕ) : ℝ) * t) ≤ 2 * zetaTwo / t := by
    rw [le_div_iff₀ ht, mul_comm, ← tsum_mul_left]
    apply (hsum_f.mul_left t).tsum_le_of_sum_range_le
    intro M
    rw [← Finset.mul_sum]
    have hle := right_riemann_le_lintegral f2_antitone (fun _ _ => sq_nonneg _) ht M
    have hlint : ∫⁻ x in Set.Ioc (0 : ℝ) ((M : ℝ) * t), ENNReal.ofReal (f2 x) ≤ ENNReal.ofReal (2 * zetaTwo) := by
      have hrew : ∀ x ∈ Set.Ioc (0 : ℝ) ((M : ℝ) * t),
          ENNReal.ofReal (f2 x) = ∑' r : ℕ, ENNReal.ofReal (x ^ 2 * ((r + 1 : ℕ) : ℝ) * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) := by
        intro x hx
        rw [f2_eq_tsum hx.1, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (mul_nonneg (sq_nonneg x) (by positivity)) (Real.exp_pos _).le)]
        have hdom := (summable_double_pow_exp hx.1 1).comp_injective (Prod.mk_right_injective 0)
        refine (hdom.mul_left (x ^ 2)).congr fun r => ?_
        have h1 : x ^ 2 * (((0 + 1 : ℕ) : ℝ) ^ 1 * ((r + 1 : ℕ) : ℝ) ^ 1 *
            Real.exp (-x * ((0 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ))) =
            x ^ 2 * ((r + 1 : ℕ) : ℝ) * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
          simp only [Nat.cast_zero, zero_add, Nat.cast_one, pow_one, one_mul, mul_one]
          rw [show -x * ((r + 1 : ℕ) : ℝ) = -((r + 1 : ℕ) : ℝ) * x by ring]
          ring
        exact h1
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hrew]
      rw [MeasureTheory.lintegral_tsum (f := fun r x => ENNReal.ofReal (x ^ 2 * ((r + 1 : ℕ) : ℝ) * Real.exp (-((r + 1 : ℕ) : ℝ) * x)))
        (fun r => (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.aemeasurable)]
      rw [show 2 * zetaTwo = ∑' r : ℕ, 2 / ((r + 1 : ℕ) : ℝ) ^ 2 by
        unfold zetaTwo; rw [← tsum_mul_left]; apply tsum_congr; intro r; ring]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (by
        simpa [div_eq_mul_inv] using summable_zetaTwo.mul_left 2)]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous _).integrableOn_Ioc)
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          mul_nonneg (mul_nonneg (sq_nonneg x) (by positivity)) (Real.exp_pos _).le)]
      rw [← intervalIntegral.integral_of_le (by positivity)]
      have hmul_int : ∫ x in (0 : ℝ)..((M : ℝ) * t), x ^ 2 * ((r + 1 : ℕ) : ℝ) * Real.exp (-((r + 1 : ℕ) : ℝ) * x) =
          ((r + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..((M : ℝ) * t), x ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro x _; ring
      rw [hmul_int]
      apply ENNReal.ofReal_le_ofReal
      calc ((r + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..((M : ℝ) * t), x ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x)
          ≤ ((r + 1 : ℕ) : ℝ) * (2 / ((r + 1 : ℕ) : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (integral_x2_exp_le (by positivity) (by positivity)) (by positivity)
        _ = 2 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
            have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hr]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) zetaTwo_pos.le)).mp (hle.trans hlint)
  calc (t ^ 2)⁻¹ * ∑' m : ℕ, f2 (((m + 1 : ℕ) : ℝ) * t) ≤ (t ^ 2)⁻¹ * (2 * zetaTwo / t) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 * zetaTwo / t ^ 3 := by field_simp [ht.ne']

private lemma K3_le {t : ℝ} (ht : 0 < t) : K3 t ≤ 6 * zetaTwo / t ^ 4 := by
  have hsum := summable_K3 ht
  have hK3_eq : K3 t = (t ^ 3)⁻¹ * ∑' m : ℕ, f3 (((m + 1 : ℕ) : ℝ) * t) := by
    unfold K3
    rw [hsum.tsum_prod, ← tsum_mul_left]
    apply tsum_congr; intro m
    rw [f3_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    have hmul : (t ^ 3)⁻¹ * ((((m + 1 : ℕ) : ℝ) * t) ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t))) =
        ((m + 1 : ℕ) : ℝ) ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
      rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
      field_simp [ht.ne']
    exact hmul.symm
  rw [hK3_eq]
  have hsum_f : Summable (fun m : ℕ => f3 (((m + 1 : ℕ) : ℝ) * t)) := by
    have hmul := hsum.prod.mul_left (t ^ 3)
    refine hmul.congr fun m => ?_
    rw [f3_eq_tsum (by positivity), ← tsum_mul_left]
    apply tsum_congr; intro r
    rw [show -((r + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * t) = -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) by ring]
    ring
  have hbound : ∑' m : ℕ, f3 (((m + 1 : ℕ) : ℝ) * t) ≤ 6 * zetaTwo / t := by
    rw [le_div_iff₀ ht, mul_comm, ← tsum_mul_left]
    apply (hsum_f.mul_left t).tsum_le_of_sum_range_le
    intro M
    rw [← Finset.mul_sum]
    have hle := right_riemann_le_lintegral f3_antitone (fun x hx => by
      unfold f3
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (half_pos hx).le 3)) (Real.cosh_pos _).le)
        (pow_nonneg (Real.sinh_pos_iff.mpr (half_pos hx)).le 3)) ht M
    have hlint : ∫⁻ x in Set.Ioc (0 : ℝ) ((M : ℝ) * t), ENNReal.ofReal (f3 x) ≤ ENNReal.ofReal (6 * zetaTwo) := by
      have hrew : ∀ x ∈ Set.Ioc (0 : ℝ) ((M : ℝ) * t),
          ENNReal.ofReal (f3 x) = ∑' r : ℕ, ENNReal.ofReal (x ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x)) := by
        intro x hx
        rw [f3_eq_tsum hx.1, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (mul_nonneg (pow_nonneg hx.1.le 3) (by positivity)) (Real.exp_pos _).le)]
        have hdom := (summable_double_pow_exp hx.1 2).comp_injective (Prod.mk_right_injective 0)
        refine (hdom.mul_left (x ^ 3)).congr fun r => ?_
        have h1 : x ^ 3 * (((0 + 1 : ℕ) : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-x * ((0 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ))) =
            x ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
          simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, one_mul, mul_one]
          rw [show -x * ((r + 1 : ℕ) : ℝ) = -((r + 1 : ℕ) : ℝ) * x by ring]
          ring
        exact h1
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hrew]
      rw [MeasureTheory.lintegral_tsum (f := fun r x => ENNReal.ofReal (x ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x)))
        (fun r => (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.aemeasurable)]
      rw [show 6 * zetaTwo = ∑' r : ℕ, 6 / ((r + 1 : ℕ) : ℝ) ^ 2 by
        unfold zetaTwo; rw [← tsum_mul_left]; apply tsum_congr; intro r; ring]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (by
        simpa [div_eq_mul_inv] using summable_zetaTwo.mul_left 6)]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous _).integrableOn_Ioc)
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          mul_nonneg (mul_nonneg (pow_nonneg hx.1.le 3) (by positivity)) (Real.exp_pos _).le)]
      rw [← intervalIntegral.integral_of_le (by positivity)]
      have hmul_int : ∫ x in (0 : ℝ)..((M : ℝ) * t), x ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((r + 1 : ℕ) : ℝ) * x) =
          ((r + 1 : ℕ) : ℝ) ^ 2 * ∫ x in (0 : ℝ)..((M : ℝ) * t), x ^ 3 * Real.exp (-((r + 1 : ℕ) : ℝ) * x) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro x _; ring
      rw [hmul_int]
      apply ENNReal.ofReal_le_ofReal
      calc ((r + 1 : ℕ) : ℝ) ^ 2 * ∫ x in (0 : ℝ)..((M : ℝ) * t), x ^ 3 * Real.exp (-((r + 1 : ℕ) : ℝ) * x)
          ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (6 / ((r + 1 : ℕ) : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left (integral_x3_exp_le (by positivity) (by positivity)) (by positivity)
        _ = 6 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
            have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hr]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) zetaTwo_pos.le)).mp (hle.trans hlint)
  calc (t ^ 3)⁻¹ * ∑' m : ℕ, f3 (((m + 1 : ℕ) : ℝ) * t) ≤ (t ^ 3)⁻¹ * (6 * zetaTwo / t) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 6 * zetaTwo / t ^ 4 := by field_simp [ht.ne']

end Moments

/- ### Section 3: Phase, Lower Modulus, and Geometric-Sum Damping Bounds -/

section PhaseDamping

private lemma continuous_logRho {t : ℝ} (ht : 0 < t) : Continuous (logRho t) := by
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdoubleR := summable_double_log hq0 hq1
  unfold logRho
  refine continuous_tsum (fun p => by fun_prop) (hdoubleR.mul_left 2) (fun p u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
      Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcos := Real.abs_cos_le_one (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)
  rw [abs_le] at hcos ⊢; constructor <;> linarith

private lemma continuous_rho {t : ℝ} (ht : 0 < t) : Continuous (rho t) :=
  Real.continuous_exp.comp (continuous_logRho ht)

private lemma continuous_psi {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (psi t n) := by
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdoubleR := summable_double_log hq0 hq1
  unfold psi
  refine Continuous.sub ?_ (by fun_prop)
  refine continuous_tsum (fun p => by fun_prop) hdoubleR (fun p u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
      Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

private lemma abs_sin_sub_le {x : ℝ} (hx : 0 ≤ x) : |Real.sin x - x| ≤ x ^ 3 / 6 := by
  have hle1 : Real.sin x ≤ x := Real.sin_le hx
  rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  have hmono : MonotoneOn (fun y : ℝ => y ^ 3 / 6 - (y - Real.sin y)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro y hy
      have hd : HasDerivAt (fun z : ℝ => z ^ 3 / 6 - (z - Real.sin z)) (y ^ 2 / 2 - (1 - Real.cos y)) y := by
        have h1 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y :=
          ((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by norm_num; ring)
        have h2 : HasDerivAt (fun z : ℝ => z - Real.sin z) (1 - Real.cos y) y :=
          (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)
        exact h1.sub h2
      rw [hd.deriv]
      linarith [one_sub_cos_le y]
  have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hx) hx
  simp at h0
  linarith

private lemma one_sub_cos_ge_quartic {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  have hmono : MonotoneOn (fun y : ℝ => 1 - Real.cos y - (y ^ 2 / 2 - y ^ 4 / 24)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun z : ℝ => 1 - Real.cos z - (z ^ 2 / 2 - z ^ 4 / 24))
          (Real.sin y - y + y ^ 3 / 6) y := by
        have h1 : HasDerivAt (fun z : ℝ => 1 - Real.cos z) (Real.sin y) y :=
          ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
          ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by norm_num)
        have h3 : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (y ^ 3 / 6) y :=
          ((hasDerivAt_pow 4 y).div_const 24).congr_deriv (by norm_num; ring)
        exact (h1.sub (h2.sub h3)).congr_deriv (by ring)
      rw [hd.deriv]
      have habs := abs_sin_sub_le (Set.mem_Ioi.mp hy).le
      rw [abs_le] at habs
      linarith
  have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hx) hx
  simp at h0
  linarith

/-- Lower modulus bound: `rho t u ≥ exp(-5 * v^2 / 3)` where `v = u / (t * √t)`. -/
private lemma rho_ge_gauss {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Real.exp (-5 / 3 * (u / (t * Real.sqrt t)) ^ 2) ≤ rho t u := by
  unfold rho
  apply Real.exp_le_exp.mpr
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdoubleR := summable_double_log hq0 hq1
  have hsum_log : Summable (fun p : ℕ × ℕ =>
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) - 1)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hdoubleR.mul_left 2)
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
        Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcos := Real.abs_cos_le_one (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)
    rw [abs_le] at hcos ⊢; constructor <;> linarith
  have hK2s := (summable_K2 ht).mul_left (-(u ^ 2 / 2))
  have hle : -(u ^ 2 / 2) * K2 t ≤ logRho t u := by
    unfold K2 logRho
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum ?_ hK2s hsum_log
    intro p
    have hc := one_sub_cos_le (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)
    have hr_pos : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
    have he_nn : 0 ≤ Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (show -((((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) ^ 2 / 2) ≤
        Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) - 1 by linarith) he_nn
    refine (le_of_eq ?_).trans hmul
    field_simp [hr_pos.ne']
  have hK2b : K2 t ≤ (10 / 3) / t ^ 3 := by
    calc K2 t ≤ 2 * zetaTwo / t ^ 3 := K2_le ht
      _ ≤ (10 / 3) / t ^ 3 := div_le_div_of_nonneg_right (by linarith [zetaTwo_lt]) (by positivity)
  have hsq : (t * Real.sqrt t) ^ 2 = t ^ 3 := by
    rw [mul_pow, Real.sq_sqrt ht.le]; ring
  calc -5 / 3 * (u / (t * Real.sqrt t)) ^ 2 = -(u ^ 2 / 2) * ((10 / 3) / t ^ 3) := by
        rw [div_pow, hsq]; ring
    _ ≤ -(u ^ 2 / 2) * K2 t := by nlinarith [sq_nonneg u, hK2b]
    _ ≤ logRho t u := hle

/-- Phase bound: for `t = √(S / n)` and `u ≥ 0`, `|psi t n u| ≤ √t * (v + 5/3 * v^3)`. -/
private lemma abs_psi_le {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t = Real.sqrt (zetaTwo / (n : ℝ)))
    {u : ℝ} (hu : 0 ≤ u) :
    |psi t n u| ≤ Real.sqrt t * (u / (t * Real.sqrt t) + 5 / 3 * (u / (t * Real.sqrt t)) ^ 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_pos : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr (div_pos zetaTwo_pos hn_pos)
  have ht_sq : zetaTwo / t ^ 2 = (n : ℝ) := by
    rw [ht, Real.sq_sqrt (div_nonneg zetaTwo_pos.le hn_pos.le)]
    field_simp [zetaTwo_pos.ne', hn_pos.ne']
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdoubleR := summable_double_log hq0 hq1
  have hsin_sum : Summable (fun p : ℕ × ℕ =>
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hdoubleR
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
        Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hlin_sum : Summable (fun p : ℕ × ℕ =>
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) := by
    refine ((summable_K1 ht_pos).mul_right u).congr fun p => ?_
    have hr : ((p.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr]
  have hlin_val : ∑' p : ℕ × ℕ,
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) = K1 t * u := by
    unfold K1; rw [← tsum_mul_right]
    apply tsum_congr; intro p
    have hr : ((p.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr]
  have hpsi_eq : psi t n u = (K1 t - (n : ℝ)) * u +
      ∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
          ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) := by
    unfold psi
    have hdiff := hsin_sum.tsum_sub hlin_sum
    have hrew : ∑' p : ℕ × ℕ, (Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
        Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) =
        ∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
          ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) := by
      apply tsum_congr; intro p; ring
    rw [hrew, hlin_val] at hdiff
    linarith
  have hrem_le : |∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
        ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)| ≤ u ^ 3 / 6 * K3 t := by
    have hK3s := (summable_K3 ht_pos).mul_left (u ^ 3 / 6)
    have hrem_norm : Summable (fun p : ℕ × ℕ =>
        ‖Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
          ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hK3s
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hs := abs_sin_sub_le (show 0 ≤ ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u by positivity)
      have hr : ((p.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
            |Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
              ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u|
          ≤ Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
            ((((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = u ^ 3 / 6 * (((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))) := by field_simp [hr]
    have hnorm_tsum : |∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
          ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)| ≤
        ∑' p : ℕ × ℕ, ‖Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
        (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
          ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)‖ :=
      norm_tsum_le_tsum_norm hrem_norm
    refine hnorm_tsum.trans ?_
    unfold K3; rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum ?_ hrem_norm hK3s
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hs := abs_sin_sub_le (show 0 ≤ ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u by positivity)
    have hr : ((p.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
          |Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
            ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u|
        ≤ Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
          ((((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = u ^ 3 / 6 * (((p.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ))) := by field_simp [hr]
  have hK1_diff : |K1 t - (n : ℝ)| ≤ 1 / t := by
    have h1 := K1_le ht_pos
    have h2 := K1_ge ht_pos
    rw [ht_sq] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hK3_b : K3 t ≤ 10 / t ^ 4 := by
    calc K3 t ≤ 6 * zetaTwo / t ^ 4 := K3_le ht_pos
      _ ≤ 10 / t ^ 4 := div_le_div_of_nonneg_right (by linarith [zetaTwo_lt]) (by positivity)
  rw [hpsi_eq]
  have htri := abs_add_le ((K1 t - (n : ℝ)) * u)
    (∑' p : ℕ × ℕ, Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (Real.sin (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u) -
        ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u))
  rw [abs_mul, abs_of_nonneg hu] at htri
  have h1 : |K1 t - (n : ℝ)| * u ≤ (1 / t) * u := mul_le_mul_of_nonneg_right hK1_diff hu
  have h2 : u ^ 3 / 6 * K3 t ≤ u ^ 3 / 6 * (10 / t ^ 4) :=
    mul_le_mul_of_nonneg_left hK3_b (by positivity)
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hrhs_eq : Real.sqrt t * (u / (t * Real.sqrt t) + 5 / 3 * (u / (t * Real.sqrt t)) ^ 3) =
      (1 / t) * u + u ^ 3 / 6 * (10 / t ^ 4) := by
    have hpow3 : (t * Real.sqrt t) ^ 3 = t ^ 4 * Real.sqrt t := by
      calc (t * Real.sqrt t) ^ 3 = t ^ 3 * Real.sqrt t ^ 2 * Real.sqrt t := by ring
        _ = t ^ 4 * Real.sqrt t := by rw [hsq]; ring
    rw [div_pow, hpow3]
    field_simp [ht_pos.ne', hsqrt_ne]; ring
  linarith

/-- Exact geometric sum for fixed `r'`:
    `∑_{m ≥ 1} exp(-m * y) * (1 - cos(m * θ)) = (1/2) * ((1 + a)/(1 - a)) * (1 - cos θ) / ((cosh y - 1) + (1 - cos θ))`. -/
private lemma geom_cos_sum {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    ∑' m : ℕ, Real.exp (-y * ((m + 1 : ℕ) : ℝ)) * (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
      (1 / 2) * ((1 + Real.exp (-y)) / (1 - Real.exp (-y))) *
        (1 - Real.cos θ) / ((Real.cosh y - 1) + (1 - Real.cos θ)) := by
  set a : ℝ := Real.exp (-y)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set w : ℂ := (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw : ‖w‖ < 1 := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ha1
  have hgeomC := (hasSum_geometric_of_norm_lt_one hw).mul_left w
  have hpowC : (fun m : ℕ => w ^ (m + 1)) = fun m : ℕ => w * w ^ m := by
    funext m; rw [pow_succ']
  have htsumC : ∑' m : ℕ, w ^ (m + 1) = w / (1 - w) := by
    rw [hpowC, div_eq_mul_inv]; exact hgeomC.tsum_eq
  have hreC : (∑' m : ℕ, w ^ (m + 1)).re = ∑' m : ℕ, a ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
    have hsumW : Summable (fun m : ℕ => w ^ (m + 1)) := by
      rw [hpowC]; exact hgeomC.summable
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumW]
    apply tsum_congr; intro m
    simp only [Complex.reCLM_apply, w, mul_pow, ← Complex.exp_nat_mul]
    rw [show ((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        ((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [← Complex.ofReal_pow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  have hre_rhs : (w / (1 - w)).re = (a * Real.cos θ - a ^ 2) / (1 - 2 * a * Real.cos θ + a ^ 2) := by
    have h1w : 1 - w = (((1 - a * Real.cos θ : ℝ) : ℂ) + ((-a * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      simp only [w, Complex.exp_mul_I]; push_cast; ring
    have hw_eq : w = (((a * Real.cos θ : ℝ) : ℂ) + ((a * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      simp only [w, Complex.exp_mul_I]; push_cast; ring
    have hden_eq : Complex.normSq (1 - w) = 1 - 2 * a * Real.cos θ + a ^ 2 := by
      rw [h1w, Complex.normSq_add_mul_I]
      have hcs := Real.sin_sq_add_cos_sq θ
      nlinarith [hcs]
    rw [Complex.div_re, hden_eq, h1w, hw_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    have hcs := Real.sin_sq_add_cos_sq θ
    have hnum : a * Real.cos θ * (1 - a * Real.cos θ) / (1 - 2 * a * Real.cos θ + a ^ 2) +
        a * Real.sin θ * (-a * Real.sin θ) / (1 - 2 * a * Real.cos θ + a ^ 2) =
        (a * Real.cos θ - a ^ 2) / (1 - 2 * a * Real.cos θ + a ^ 2) := by
      rw [← add_div]; congr 1; nlinarith [hcs]
    exact hnum
  have hcos_tsum : ∑' m : ℕ, a ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
      (a * Real.cos θ - a ^ 2) / (1 - 2 * a * Real.cos θ + a ^ 2) := by
    rw [← hreC, htsumC, hre_rhs]
  have hsum_a : Summable (fun m : ℕ => a ^ (m + 1)) :=
    (summable_geometric_of_lt_one ha0.le ha1).comp_injective Nat.succ_injective
  have hsum_ac : Summable (fun m : ℕ => a ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_a
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0.le _)]
    exact mul_le_of_le_one_right (pow_nonneg ha0.le _) (Real.abs_cos_le_one _)
  have hrew : (fun m : ℕ => Real.exp (-y * ((m + 1 : ℕ) : ℝ)) * (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ))) =
      fun m : ℕ => a ^ (m + 1) - a ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
    funext m
    have hexp : Real.exp (-y * ((m + 1 : ℕ) : ℝ)) = a ^ (m + 1) := by
      simp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp]; ring
  rw [hrew, hsum_a.tsum_sub hsum_ac, tsum_geom_succ ha0.le ha1, hcos_tsum]
  have h1a : 1 - a ≠ 0 := by linarith
  have hden_pos : 0 < 1 - 2 * a * Real.cos θ + a ^ 2 := by
    have hcos := Real.cos_le_one θ
    nlinarith [sq_nonneg (1 - a)]
  have hcosh_eq : Real.cosh y - 1 + (1 - Real.cos θ) = (1 - 2 * a * Real.cos θ + a ^ 2) / (2 * a) := by
    rw [Real.cosh_eq]
    have ha_inv : Real.exp y = a⁻¹ := by simp [a, Real.exp_neg]
    rw [ha_inv]
    field_simp [ha0.ne']; ring
  rw [hcosh_eq]
  have hden_ne2 : 1 - a * Real.cos θ * 2 + a ^ 2 ≠ 0 := by linarith [hden_pos]
  field_simp [h1a, hden_pos.ne', hden_ne2, ha0.ne']
  ring

/-- `2 / y ≤ (1 + exp(-y)) / (1 - exp(-y))` for `y > 0`. -/
private lemma two_div_le_coth {y : ℝ} (hy : 0 < y) :
    2 / y ≤ (1 + Real.exp (-y)) / (1 - Real.exp (-y)) := by
  have h1 : 0 < 1 - Real.exp (-y) := by linarith [Real.exp_lt_one_iff.mpr (show -y < 0 by linarith)]
  rw [div_le_div_iff₀ hy h1]
  have hmono2 : MonotoneOn (fun z : ℝ => (z - 1) * Real.exp z + 1) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro z hz
      rw [interior_Ici] at hz
      have hd : HasDerivAt (fun w : ℝ => (w - 1) * Real.exp w + 1) (z * Real.exp z) z := by
        have h1 := ((hasDerivAt_id' z).sub_const 1).mul (Real.hasDerivAt_exp z)
        exact (h1.add_const 1).congr_deriv (by ring)
      rw [hd.deriv]; exact mul_nonneg (Set.mem_Ioi.mp hz).le (Real.exp_pos z).le
  have hmono1 : MonotoneOn (fun z : ℝ => (z - 2) * Real.exp z + z + 2) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro z hz
      rw [interior_Ici] at hz
      have hd : HasDerivAt (fun w : ℝ => (w - 2) * Real.exp w + w + 2) ((z - 1) * Real.exp z + 1) z := by
        have h1 := ((hasDerivAt_id' z).sub_const 2).mul (Real.hasDerivAt_exp z)
        exact ((h1.add (hasDerivAt_id' z)).add_const 2).congr_deriv (by ring)
      rw [hd.deriv]
      have h0 := hmono2 Set.self_mem_Ici (Set.mem_Ici.mpr (Set.mem_Ioi.mp hz).le) (Set.mem_Ioi.mp hz).le
      simp at h0; exact h0
  have h0 := hmono1 Set.self_mem_Ici (Set.mem_Ici.mpr hy.le) hy.le
  simp at h0
  have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-y)).le
  rw [zero_mul] at hmul
  have hid : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [hmul, hid]

/-- `cosh y - 1 ≤ 501 / 1000 * y^2` for `0 ≤ y ≤ 1 / 35`. -/
private lemma cosh_sub_one_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 35) :
    Real.cosh y - 1 ≤ 501 / 1000 * y ^ 2 := by
  have hcosh_hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 35 → Real.cosh z ≤ 1002 / 1000 := by
    intro z hz0 hz1
    rw [Real.cosh_eq]
    have hez := Real.exp_bound (x := z) (by rw [abs_of_nonneg hz0]; linarith) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hez
    rw [abs_le, abs_of_nonneg hz0] at hez
    have heneg := Real.exp_bound (x := -z) (by rw [abs_neg, abs_of_nonneg hz0]; linarith) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at heneg
    rw [abs_le, abs_neg, abs_of_nonneg hz0] at heneg
    norm_num at hez heneg
    nlinarith [sq_nonneg z]
  have hmono1 : MonotoneOn (fun z : ℝ => 1002 / 1000 * z - Real.sinh z) (Set.Icc 0 (1 / 35)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 35))
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro z hz
      rw [interior_Icc] at hz
      have hd : HasDerivAt (fun w : ℝ => 1002 / 1000 * w - Real.sinh w) (1002 / 1000 - Real.cosh z) z := by
        have h1 : HasDerivAt (fun w : ℝ => 1002 / 1000 * w) (1002 / 1000) z := by
          simpa using (hasDerivAt_id z).const_mul (1002 / 1000)
        exact h1.sub (Real.hasDerivAt_sinh z)
      rw [hd.deriv]
      linarith [hcosh_hi z hz.1.le hz.2.le]
  have hmono2 : MonotoneOn (fun z : ℝ => 501 / 1000 * z ^ 2 - (Real.cosh z - 1)) (Set.Icc 0 (1 / 35)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 35))
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro z hz
      rw [interior_Icc] at hz
      have hd : HasDerivAt (fun w : ℝ => 501 / 1000 * w ^ 2 - (Real.cosh w - 1))
          (1002 / 1000 * z - Real.sinh z) z := by
        have h1 : HasDerivAt (fun w : ℝ => 501 / 1000 * w ^ 2) (1002 / 1000 * z) z :=
          ((hasDerivAt_pow 2 z).const_mul (501 / 1000)).congr_deriv (by norm_num; ring)
        have h2 : HasDerivAt (fun w : ℝ => Real.cosh w - 1) (Real.sinh z) z := by
          simpa using (Real.hasDerivAt_cosh z).sub_const 1
        exact h1.sub h2
      rw [hd.deriv]
      have h0 := hmono1 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 35)) ⟨hz.1.le, hz.2.le⟩ hz.1.le
      simp at h0; linarith
  have h0 := hmono2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 35)) ⟨hy0, hy1⟩ hy0
  simp at h0; linarith

/-- Keep a single `r` term from `-logRho t u`. -/
private lemma neg_logRho_ge_single {t : ℝ} (ht : 0 < t) (u : ℝ) (r : ℕ) :
    (1 / ((r + 1 : ℕ) : ℝ)) * (1 / (((r + 1 : ℕ) : ℝ) * t)) *
      (1 - Real.cos (((r + 1 : ℕ) : ℝ) * u)) /
      ((Real.cosh (((r + 1 : ℕ) : ℝ) * t) - 1) + (1 - Real.cos (((r + 1 : ℕ) : ℝ) * u))) ≤
    -logRho t u := by
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdoubleR := summable_double_log hq0 hq1
  have hneg_sum : Summable (fun p : ℕ × ℕ =>
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (1 - Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u))) := by
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
      ?_ (hdoubleR.mul_left 2)
    intro p
    have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
        Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.neg_one_le_cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)]
  have hneg_eq : -logRho t u = ∑' p : ℕ × ℕ,
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (1 - Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) := by
    unfold logRho; rw [← tsum_neg]; apply tsum_congr; intro p; ring
  rw [hneg_eq, ← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
  have hswap := hneg_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hrew_swap := hswap.tsum_prod
  dsimp only [Function.comp_apply] at hrew_swap
  rw [hrew_swap]
  have hle_single := hswap.prod.le_tsum r (fun r' _ => tsum_nonneg fun m =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
  refine le_trans ?_ hle_single
  have hfac : ∑' m : ℕ, Real.exp (-t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) *
      (1 - Real.cos (((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * u)) =
      (1 / ((r + 1 : ℕ) : ℝ)) *
      ∑' m : ℕ, Real.exp (-(((r + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ)) *
        (1 - Real.cos (((m + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * u))) := by
    rw [← tsum_mul_left]; apply tsum_congr; intro m
    rw [show -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) = -(((r + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ) by ring,
        show ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * u = ((m + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * u) by ring]
    ring
  dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [hfac, geom_cos_sum (by positivity) (((r + 1 : ℕ) : ℝ) * u)]
  have hcoth := two_div_le_coth (show 0 < ((r + 1 : ℕ) : ℝ) * t by positivity)
  have hnum_nn : 0 ≤ 1 - Real.cos (((r + 1 : ℕ) : ℝ) * u) := sub_nonneg.mpr (Real.cos_le_one _)
  have hden_pos : 0 < (Real.cosh (((r + 1 : ℕ) : ℝ) * t) - 1) + (1 - Real.cos (((r + 1 : ℕ) : ℝ) * u)) := by
    have hch : 1 < Real.cosh (((r + 1 : ℕ) : ℝ) * t) := by
      have hy : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * t := by positivity
      rw [Real.cosh_eq]
      have h1 := Real.add_one_lt_exp hy.ne'
      have h2 := Real.add_one_le_exp (-(((r + 1 : ℕ) : ℝ) * t))
      linarith
    linarith
  have hmul : (1 / 2) * (2 / (((r + 1 : ℕ) : ℝ) * t)) ≤
      (1 / 2) * ((1 + Real.exp (-(((r + 1 : ℕ) : ℝ) * t))) / (1 - Real.exp (-(((r + 1 : ℕ) : ℝ) * t)))) :=
    mul_le_mul_of_nonneg_left hcoth (by norm_num)
  have hsimp : (1 / 2) * (2 / (((r + 1 : ℕ) : ℝ) * t)) = 1 / (((r + 1 : ℕ) : ℝ) * t) := by ring
  rw [hsimp] at hmul
  have hstep1 := mul_le_mul_of_nonneg_right hmul hnum_nn
  have hstep2 := div_le_div_of_nonneg_right hstep1 hden_pos.le
  have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ))
  simpa [mul_div_assoc, mul_assoc] using hstep3

/-- Keep `r = 0` and `r = 1` (i.e. `r' = 1, 2`) from `-logRho t u`. -/
private lemma neg_logRho_ge_two {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (1 / t) * (1 - Real.cos u) / ((Real.cosh t - 1) + (1 - Real.cos u)) +
    (1 / 2) * (1 / (2 * t)) * (1 - Real.cos (2 * u)) / ((Real.cosh (2 * t) - 1) + (1 - Real.cos (2 * u))) ≤
    -logRho t u := by
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdoubleR := summable_double_log hq0 hq1
  have hneg_sum : Summable (fun p : ℕ × ℕ =>
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (1 - Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u))) := by
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
      ?_ (hdoubleR.mul_left 2)
    intro p
    have hexp : Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) =
        Real.exp (-t) ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.neg_one_le_cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)]
  have hneg_eq : -logRho t u = ∑' p : ℕ × ℕ,
      Real.exp (-t * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) / ((p.2 + 1 : ℕ) : ℝ) *
      (1 - Real.cos (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * u)) := by
    unfold logRho; rw [← tsum_neg]; apply tsum_congr; intro p; ring
  rw [hneg_eq, ← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
  have hswap := hneg_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hrew_swap := hswap.tsum_prod
  dsimp only [Function.comp_apply] at hrew_swap
  rw [hrew_swap]
  have hle_two := hswap.prod.sum_le_tsum (Finset.range 2) (fun r' _ => tsum_nonneg fun m =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
  refine le_trans ?_ hle_two
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  have hterm : ∀ r : ℕ,
      (1 / ((r + 1 : ℕ) : ℝ)) * (1 / (((r + 1 : ℕ) : ℝ) * t)) *
        (1 - Real.cos (((r + 1 : ℕ) : ℝ) * u)) /
        ((Real.cosh (((r + 1 : ℕ) : ℝ) * t) - 1) + (1 - Real.cos (((r + 1 : ℕ) : ℝ) * u))) ≤
      ∑' m : ℕ, Real.exp (-t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) *
        (1 - Real.cos (((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * u)) := by
    intro r
    have hfac : ∑' m : ℕ, Real.exp (-t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) *
        (1 - Real.cos (((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * u)) =
        (1 / ((r + 1 : ℕ) : ℝ)) *
        ∑' m : ℕ, Real.exp (-(((r + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ)) *
          (1 - Real.cos (((m + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * u))) := by
      rw [← tsum_mul_left]; apply tsum_congr; intro m
      rw [show -t * ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) = -(((r + 1 : ℕ) : ℝ) * t) * ((m + 1 : ℕ) : ℝ) by ring,
          show ((m + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * u = ((m + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * u) by ring]
      ring
    rw [hfac, geom_cos_sum (by positivity) (((r + 1 : ℕ) : ℝ) * u)]
    have hcoth := two_div_le_coth (show 0 < ((r + 1 : ℕ) : ℝ) * t by positivity)
    have hnum_nn : 0 ≤ 1 - Real.cos (((r + 1 : ℕ) : ℝ) * u) := sub_nonneg.mpr (Real.cos_le_one _)
    have hden_pos : 0 < (Real.cosh (((r + 1 : ℕ) : ℝ) * t) - 1) + (1 - Real.cos (((r + 1 : ℕ) : ℝ) * u)) := by
      have hy : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) * t := by positivity
      rw [Real.cosh_eq]
      linarith [Real.add_one_lt_exp hy.ne', Real.add_one_le_exp (-(((r + 1 : ℕ) : ℝ) * t))]
    have hmul : (1 / (((r + 1 : ℕ) : ℝ) * t)) ≤
        (1 / 2) * ((1 + Real.exp (-(((r + 1 : ℕ) : ℝ) * t))) / (1 - Real.exp (-(((r + 1 : ℕ) : ℝ) * t)))) := by
      have h1 := mul_le_mul_of_nonneg_left hcoth (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h2 : (1 / 2 : ℝ) * (2 / (((r + 1 : ℕ) : ℝ) * t)) = 1 / (((r + 1 : ℕ) : ℝ) * t) := by ring
      linarith
    have hstep := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hnum_nn) hden_pos.le)
      (by positivity : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ))
    simpa [mul_div_assoc, mul_assoc] using hstep
  have h0 := hterm 0
  have h1 := hterm 1
  refine le_trans ?_ (add_le_add h0 h1)
  apply add_le_add <;> (apply le_of_eq; norm_num)

/-- Upper modulus bound on `[0, t/2]`: `rho t u ≤ exp(-0.98 * v^2)`. -/
private lemma rho_le_central {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 70) (hu0 : 0 ≤ u) (hu1 : u ≤ t / 2) :
    rho t u ≤ Real.exp (-(98 / 100) * (u / (t * Real.sqrt t)) ^ 2) := by
  unfold rho
  apply Real.exp_le_exp.mpr
  suffices h : (98 / 100) * (u / (t * Real.sqrt t)) ^ 2 ≤ -logRho t u by linarith
  refine le_trans ?_ (neg_logRho_ge_two ht0 u)
  have hu_sm : u ≤ 1 / 35 := by linarith
  have h2u_sm : 2 * u ≤ 1 / 35 := by linarith
  have hcos1_lo : 499 / 1000 * u ^ 2 ≤ 1 - Real.cos u := by
    have hq := one_sub_cos_ge_quartic hu0
    have hu2 : u ^ 2 ≤ (1 / 35) ^ 2 := pow_le_pow_left₀ hu0 hu_sm 2
    nlinarith [sq_nonneg u]
  have hcos1_hi : 1 - Real.cos u ≤ t ^ 2 / 8 := by
    have h1 := one_sub_cos_le u
    nlinarith [sq_nonneg u]
  have hcosh1 : Real.cosh t - 1 ≤ 501 / 1000 * t ^ 2 := cosh_sub_one_le ht0.le (by linarith)
  have hcos2_lo : 499 / 1000 * (2 * u) ^ 2 ≤ 1 - Real.cos (2 * u) := by
    have hq := one_sub_cos_ge_quartic (by linarith : 0 ≤ 2 * u)
    have h2u2 : (2 * u) ^ 2 ≤ (1 / 35) ^ 2 := pow_le_pow_left₀ (by linarith) h2u_sm 2
    nlinarith [sq_nonneg (2 * u)]
  have hcos2_hi : 1 - Real.cos (2 * u) ≤ t ^ 2 / 2 := by
    have h1 := one_sub_cos_le (2 * u)
    nlinarith [sq_nonneg u]
  have hcosh2 : Real.cosh (2 * t) - 1 ≤ 501 / 1000 * (2 * t) ^ 2 := cosh_sub_one_le (by linarith) (by linarith)
  have hden1_pos : 0 < (Real.cosh t - 1) + (1 - Real.cos u) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_lt_exp ht0.ne', Real.add_one_le_exp (-t), Real.cos_le_one u]
  have hden2_pos : 0 < (Real.cosh (2 * t) - 1) + (1 - Real.cos (2 * u)) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_lt_exp (show (2 * t) ≠ 0 by linarith), Real.add_one_le_exp (-(2 * t)), Real.cos_le_one (2 * u)]
  have hterm1 : (499 / 1000) / (626 / 1000) * (u ^ 2 / t ^ 3) ≤
      (1 / t) * (1 - Real.cos u) / ((Real.cosh t - 1) + (1 - Real.cos u)) := by
    have hden1_le : (Real.cosh t - 1) + (1 - Real.cos u) ≤ 626 / 1000 * t ^ 2 := by linarith
    calc (499 / 1000) / (626 / 1000) * (u ^ 2 / t ^ 3)
        = (1 / t) * (499 / 1000 * u ^ 2) / (626 / 1000 * t ^ 2) := by field_simp [ht0.ne']
      _ ≤ (1 / t) * (1 - Real.cos u) / (626 / 1000 * t ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos1_lo (by positivity)) (by positivity)
      _ ≤ (1 / t) * (1 - Real.cos u) / ((Real.cosh t - 1) + (1 - Real.cos u)) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one u))) hden1_pos hden1_le
  have hterm2 : (499 / 1000) / (2504 / 1000) * (u ^ 2 / t ^ 3) ≤
      (1 / 2) * (1 / (2 * t)) * (1 - Real.cos (2 * u)) / ((Real.cosh (2 * t) - 1) + (1 - Real.cos (2 * u))) := by
    have hden2_le : (Real.cosh (2 * t) - 1) + (1 - Real.cos (2 * u)) ≤ 2504 / 1000 * t ^ 2 := by nlinarith
    calc (499 / 1000) / (2504 / 1000) * (u ^ 2 / t ^ 3)
        = (1 / 2) * (1 / (2 * t)) * (499 / 1000 * (2 * u) ^ 2) / (2504 / 1000 * t ^ 2) := by
          field_simp [ht0.ne']
      _ ≤ (1 / 2) * (1 / (2 * t)) * (1 - Real.cos (2 * u)) / (2504 / 1000 * t ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos2_lo (by positivity)) (by positivity)
      _ ≤ (1 / 2) * (1 / (2 * t)) * (1 - Real.cos (2 * u)) / ((Real.cosh (2 * t) - 1) + (1 - Real.cos (2 * u))) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))) hden2_pos hden2_le
  have hsq : (u / (t * Real.sqrt t)) ^ 2 = u ^ 2 / t ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht0.le]; ring
  rw [hsq]
  have hcoeff : (98 / 100 : ℝ) ≤ (499 / 1000) / (626 / 1000) + (499 / 1000) / (2504 / 1000) := by norm_num
  have hnn : 0 ≤ u ^ 2 / t ^ 3 := by positivity
  nlinarith

/-- Upper modulus bound on `[t/2, t]`: `rho t u ≤ exp(-1 / (6 * t))`. -/
private lemma rho_le_mid {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 70) (hu0 : t / 2 ≤ u) (hu1 : u ≤ t) :
    rho t u ≤ Real.exp (-(1 / (6 * t))) := by
  unfold rho
  apply Real.exp_le_exp.mpr
  suffices h : 1 / (6 * t) ≤ -logRho t u by linarith
  have hsingle := neg_logRho_ge_single ht0 u 0
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one, one_mul] at hsingle
  refine le_trans ?_ hsingle
  have hcos_lo : 499 / 1000 * (t / 2) ^ 2 ≤ 1 - Real.cos u := by
    have hq := one_sub_cos_ge_quartic (by linarith : 0 ≤ u)
    have hu2 : u ^ 2 ≤ (1 / 70) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h1 : 499 / 1000 * u ^ 2 ≤ 1 - Real.cos u := by nlinarith [sq_nonneg u]
    nlinarith [sq_nonneg (u - t / 2)]
  have hcosh1 : Real.cosh t - 1 ≤ 501 / 1000 * t ^ 2 := cosh_sub_one_le ht0.le (by linarith)
  have hden_pos : 0 < (Real.cosh t - 1) + (1 - Real.cos u) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_lt_exp ht0.ne', Real.add_one_le_exp (-t), Real.cos_le_one u]
  rw [le_div_iff₀ hden_pos]
  have h1 : 1 / (6 * t) * ((Real.cosh t - 1) + (1 - Real.cos u)) ≤ (1 / t) * (1 - Real.cos u) ↔
      (Real.cosh t - 1) ≤ 5 * (1 - Real.cos u) := by
    constructor <;> intro h
    · have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 6 * t by positivity)
      field_simp [ht0.ne'] at hmul; linarith
    · rw [show (1 / t) * (1 - Real.cos u) = 1 / (6 * t) * (6 * (1 - Real.cos u)) by field_simp [ht0.ne']]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h1]
  nlinarith

/-- Upper modulus bound on `[t, π]`: `rho t u ≤ exp(-1 / (3 * t))`. -/
private lemma rho_le_outer {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 70) (hu0 : t ≤ u) (hu1 : u ≤ Real.pi) :
    rho t u ≤ Real.exp (-(1 / (3 * t))) := by
  unfold rho
  apply Real.exp_le_exp.mpr
  suffices h : 1 / (3 * t) ≤ -logRho t u by linarith
  have hsingle := neg_logRho_ge_single ht0 u 0
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one, one_mul] at hsingle
  refine le_trans ?_ hsingle
  have hcos_mono : Real.cos u ≤ Real.cos t :=
    Real.strictAntiOn_cos.antitoneOn ⟨ht0.le, by linarith [Real.pi_gt_three]⟩ ⟨by linarith, hu1⟩ hu0
  have hcos_lo : 499 / 1000 * t ^ 2 ≤ 1 - Real.cos u := by
    have hq := one_sub_cos_ge_quartic ht0.le
    have ht2 : t ^ 2 ≤ (1 / 70) ^ 2 := pow_le_pow_left₀ ht0.le ht1 2
    nlinarith [sq_nonneg t]
  have hcosh1 : Real.cosh t - 1 ≤ 501 / 1000 * t ^ 2 := cosh_sub_one_le ht0.le (by linarith)
  have hden_pos : 0 < (Real.cosh t - 1) + (1 - Real.cos u) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_lt_exp ht0.ne', Real.add_one_le_exp (-t), Real.cos_le_one u]
  rw [le_div_iff₀ hden_pos]
  have h1 : 1 / (3 * t) * ((Real.cosh t - 1) + (1 - Real.cos u)) ≤ (1 / t) * (1 - Real.cos u) ↔
      (Real.cosh t - 1) ≤ 2 * (1 - Real.cos u) := by
    constructor <;> intro h
    · have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * t by positivity)
      field_simp [ht0.ne'] at hmul; linarith
    · rw [show (1 / t) * (1 - Real.cos u) = 1 / (3 * t) * (3 * (1 - Real.cos u)) by field_simp [ht0.ne']]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h1]
  nlinarith

end PhaseDamping

/- ### Section 4: Explicit Integral Bounds for D and E -/

section IntegralComparison

/-- `z ↦ exp z / z^k` is monotone on `[k, ∞)` for `k ≥ 1`. -/
private lemma exp_div_pow_mono (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : (k : ℝ) ≤ a) (hab : a ≤ b) :
    Real.exp a / a ^ k ≤ Real.exp b / b ^ k := by
  have hmono : MonotoneOn (fun z : ℝ => Real.exp z / z ^ k) (Set.Ici (k : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (k : ℝ))
    · intro z hz
      have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) (Set.mem_Ici.mp hz)
      exact (Real.continuous_exp.continuousAt.div (continuousAt_id.pow k) (pow_ne_zero k hzpos.ne')).continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) (Set.mem_Ioi.mp hz).le
      exact ((Real.hasDerivAt_exp z).differentiableAt.div (differentiableAt_id.pow k) (pow_ne_zero k hzpos.ne')).differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) (Set.mem_Ioi.mp hz).le
      have hd : HasDerivAt (fun w : ℝ => Real.exp w / w ^ k)
          ((Real.exp z * z ^ k - Real.exp z * ((k : ℝ) * z ^ (k - 1))) / (z ^ k) ^ 2) z := by
        have hpow : HasDerivAt (fun w : ℝ => w ^ k) ((k : ℝ) * z ^ (k - 1)) z := hasDerivAt_pow k z
        exact (Real.hasDerivAt_exp z).div hpow (pow_ne_zero k hzpos.ne')
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hfac : Real.exp z * z ^ k - Real.exp z * ((k : ℝ) * z ^ (k - 1)) =
          Real.exp z * z ^ (k - 1) * (z - (k : ℝ)) := by
        have hpow : z ^ k = z ^ (k - 1) * z := by
          conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
        rw [hpow]; ring
      rw [hfac]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (Set.mem_Ioi.mp hz).le)
  exact hmono (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab

/-- Tail decay bounds for `0 < t ≤ 1 / 70`. -/
private lemma exp_neg_inv_6t_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 70) :
    Real.exp (-(1 / (6 * t))) ≤ 6 / 100 * t ^ 2 := by
  have hz : (70 : ℝ) / 6 ≤ 1 / (6 * t) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hmono := exp_div_pow_mono 2 (by norm_num) (by norm_num : (2 : ℝ) ≤ 70 / 6) hz
  have hexp70 : (84000 : ℝ) ≤ Real.exp (70 / 6) := by
    have h1 : (311 / 100 : ℝ) ≤ Real.exp (7 / 6) := by
      have h0 : (0 : ℝ) ≤ 7 / 6 := by norm_num
      have hp := Real.sum_le_exp_of_nonneg h0 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hp
      norm_num at hp ⊢; linarith
    have hpow : (311 / 100 : ℝ) ^ 10 ≤ Real.exp (7 / 6) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
    rw [← Real.exp_nat_mul] at hpow
    have harg : (10 : ℕ) * ((7 : ℝ) / 6) = 70 / 6 := by norm_num
    rw [harg] at hpow
    have hnum : (84000 : ℝ) ≤ (311 / 100 : ℝ) ^ 10 := by norm_num
    linarith
  have hlow : 84000 / (70 / 6 : ℝ) ^ 2 ≤ Real.exp (1 / (6 * t)) / (1 / (6 * t)) ^ 2 :=
    (div_le_div_of_nonneg_right hexp70 (by norm_num)).trans hmono
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp (1 / (6 * t)) := Real.exp_pos _
  have h1 : (1 / (6 * t)) ^ 2 * (84000 / (70 / 6 : ℝ) ^ 2) ≤ Real.exp (1 / (6 * t)) := by
    rw [le_div_iff₀ (by positivity)] at hlow; linarith
  rw [inv_le_comm₀ hexp_pos (by positivity)]
  have h2 : (6 / 100 * t ^ 2)⁻¹ ≤ (1 / (6 * t)) ^ 2 * (84000 / (70 / 6 : ℝ) ^ 2) := by
    field_simp [ht0.ne']; norm_num
  exact h2.trans h1

private lemma exp_neg_inv_3t_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 70) :
    Real.exp (-(1 / (3 * t))) ≤ 35 / 10000 * t ^ 4 := by
  have h1 := exp_neg_inv_6t_le ht0 ht1
  have hsq : Real.exp (-(1 / (3 * t))) = Real.exp (-(1 / (6 * t))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]
  have h2 : Real.exp (-(1 / (6 * t))) ^ 2 ≤ (6 / 100 * t ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  -- Note `(6/100)^2 = 36/10000` is slightly larger than `35/10000`; use `exp_div_pow_mono` with `k=4` directly!
  have hz : (70 : ℝ) / 3 ≤ 1 / (3 * t) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hmono := exp_div_pow_mono 4 (by norm_num) (by norm_num : (4 : ℝ) ≤ 70 / 3) hz
  have hexp70 : (7056000000 : ℝ) ≤ Real.exp (70 / 3) := by
    have h1' : (311 / 100 : ℝ) ≤ Real.exp (7 / 6) := by
      have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 6) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hp
      norm_num at hp ⊢; linarith
    have hpow : (311 / 100 : ℝ) ^ 20 ≤ Real.exp (7 / 6) ^ 20 := pow_le_pow_left₀ (by norm_num) h1' 20
    rw [← Real.exp_nat_mul] at hpow
    have harg : (20 : ℕ) * ((7 : ℝ) / 6) = 70 / 3 := by norm_num
    rw [harg] at hpow
    have hnum : (7056000000 : ℝ) ≤ (311 / 100 : ℝ) ^ 20 := by norm_num
    linarith
  have hlow : 7056000000 / (70 / 3 : ℝ) ^ 4 ≤ Real.exp (1 / (3 * t)) / (1 / (3 * t)) ^ 4 :=
    (div_le_div_of_nonneg_right hexp70 (by norm_num)).trans hmono
  rw [← hsq, Real.exp_neg]
  have hexp_pos : 0 < Real.exp (1 / (3 * t)) := Real.exp_pos _
  have h3 : (1 / (3 * t)) ^ 4 * (7056000000 / (70 / 3 : ℝ) ^ 4) ≤ Real.exp (1 / (3 * t)) := by
    rw [le_div_iff₀ (by positivity)] at hlow; linarith
  rw [inv_le_comm₀ hexp_pos (by positivity)]
  have h4 : (35 / 10000 * t ^ 4)⁻¹ ≤ (1 / (3 * t)) ^ 4 * (7056000000 / (70 / 3 : ℝ) ^ 4) := by
    field_simp [ht0.ne']; norm_num
  exact h4.trans h3

/-- Cubic Taylor lower bound `exp(-x) ≥ 1 - x + x^2 / 2 - x^3 / 6` for `x ≥ 0`. -/
private lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h1 : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ Real.exp (-y) := fun y _ => by linarith [Real.add_one_le_exp (-y)]
  have h2 : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    intro y hy
    have hmono : MonotoneOn (fun z : ℝ => 1 - z + z ^ 2 / 2 - Real.exp (-z)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous _).continuousOn
      · exact (by fun_prop : Differentiable ℝ _).differentiableOn
      · intro z hz
        rw [interior_Ici] at hz
        have hd : HasDerivAt (fun w : ℝ => 1 - w + w ^ 2 / 2 - Real.exp (-w)) (-1 + z + Real.exp (-z)) z := by
          have ha : HasDerivAt (fun w : ℝ => 1 - w) (-1) z :=
            ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).congr_deriv (by ring)
          have hb : HasDerivAt (fun w : ℝ => w ^ 2 / 2) z z :=
            ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by norm_num)
          have hc : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-z)) z :=
            ((hasDerivAt_id' z).fun_neg).exp.congr_deriv (by ring)
          exact ((ha.add hb).sub hc).congr_deriv (by ring)
        rw [hd.deriv]; linarith [h1 z (Set.mem_Ioi.mp hz).le]
    have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hy) hy
    simp at h0; linarith
  have hmono : MonotoneOn (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous _).continuousOn
    · exact (by fun_prop : Differentiable ℝ _).differentiableOn
    · intro z hz
      rw [interior_Ici] at hz
      have hd : HasDerivAt (fun w : ℝ => Real.exp (-w) - (1 - w + w ^ 2 / 2 - w ^ 3 / 6))
          (-Real.exp (-z) + 1 - z + z ^ 2 / 2) z := by
        have ha : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-z)) z :=
          ((hasDerivAt_id' z).fun_neg).exp.congr_deriv (by ring)
        have hb : HasDerivAt (fun w : ℝ => 1 - w + w ^ 2 / 2 - w ^ 3 / 6) (-1 + z - z ^ 2 / 2) z := by
          have h1' : HasDerivAt (fun w : ℝ => 1 - w) (-1) z :=
            ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).congr_deriv (by ring)
          have h2' : HasDerivAt (fun w : ℝ => w ^ 2 / 2) z z :=
            ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by norm_num)
          have h3' : HasDerivAt (fun w : ℝ => w ^ 3 / 6) (z ^ 2 / 2) z :=
            ((hasDerivAt_pow 3 z).div_const 6).congr_deriv (by norm_num; ring)
          exact (h1'.add h2').sub h3'
        exact (ha.sub hb).congr_deriv (by ring)
      rw [hd.deriv]; linarith [h2 z (Set.mem_Ioi.mp hz).le]
  have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hx) hx
  simp at h0; linarith

/-- Gaussian integral upper bounds on `[0, B]` for `c > 0`, `B ≥ 0`. -/
private lemma integral_gauss_le {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∫ v in (0 : ℝ)..B, Real.exp (-c * v ^ 2) ≤ Real.sqrt (Real.pi / c) / 2 := by
  rw [intervalIntegral.integral_of_le hB]
  have hsub : Set.Ioc (0 : ℝ) B ⊆ Set.Ioi (0 : ℝ) := fun x hx => hx.1
  have hint_Ioi : IntegrableOn (fun v : ℝ => Real.exp (-c * v ^ 2)) (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  calc ∫ v in Set.Ioc (0 : ℝ) B, Real.exp (-c * v ^ 2)
      ≤ ∫ v in Set.Ioi (0 : ℝ), Real.exp (-c * v ^ 2) :=
        MeasureTheory.setIntegral_mono_set hint_Ioi (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (ae_of_all _ fun _ hx => hsub hx)
    _ = Real.sqrt (Real.pi / c) / 2 := integral_gaussian_Ioi c

private lemma integral_v2_gauss_le {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∫ v in (0 : ℝ)..B, v ^ 2 * Real.exp (-c * v ^ 2) ≤
      (1 / (2 * c)) * ∫ v in (0 : ℝ)..B, Real.exp (-c * v ^ 2) := by
  have hd : ∀ v : ℝ, HasDerivAt (fun w : ℝ => -(w / (2 * c)) * Real.exp (-c * w ^ 2))
      (v ^ 2 * Real.exp (-c * v ^ 2) - (1 / (2 * c)) * Real.exp (-c * v ^ 2)) v := by
    intro v
    have h1 : HasDerivAt (fun w : ℝ => -(w / (2 * c))) (-(1 / (2 * c))) v :=
      (((hasDerivAt_id' v).div_const (2 * c)).fun_neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun w : ℝ => Real.exp (-c * w ^ 2)) (Real.exp (-c * v ^ 2) * (-2 * c * v)) v :=
      (((hasDerivAt_pow 2 v).const_mul (-c)).congr_deriv (by norm_num; ring)).exp
    exact (h1.mul h2).congr_deriv (by field_simp [hc.ne']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := B) (fun v _ => hd v)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hftc
  simp only [zero_div, neg_zero, zero_mul, sub_zero] at hftc
  have hnp : -(B / (2 * c)) * Real.exp (-c * B ^ 2) ≤ 0 := by
    have : 0 ≤ B / (2 * c) * Real.exp (-c * B ^ 2) := by positivity
    linarith
  linarith

private lemma integral_v4_gauss_le {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∫ v in (0 : ℝ)..B, v ^ 4 * Real.exp (-c * v ^ 2) ≤
      (3 / (2 * c)) * ∫ v in (0 : ℝ)..B, v ^ 2 * Real.exp (-c * v ^ 2) := by
  have hd : ∀ v : ℝ, HasDerivAt (fun w : ℝ => -(w ^ 3 / (2 * c)) * Real.exp (-c * w ^ 2))
      (v ^ 4 * Real.exp (-c * v ^ 2) - (3 / (2 * c)) * (v ^ 2 * Real.exp (-c * v ^ 2))) v := by
    intro v
    have h1 : HasDerivAt (fun w : ℝ => -(w ^ 3 / (2 * c))) (-(3 * v ^ 2 / (2 * c))) v :=
      ((((hasDerivAt_pow 3 v).div_const (2 * c)).fun_neg)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun w : ℝ => Real.exp (-c * w ^ 2)) (Real.exp (-c * v ^ 2) * (-2 * c * v)) v :=
      (((hasDerivAt_pow 2 v).const_mul (-c)).congr_deriv (by norm_num; ring)).exp
    exact (h1.mul h2).congr_deriv (by field_simp [hc.ne']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := B) (fun v _ => hd v)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hftc
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, neg_zero, zero_mul, sub_zero] at hftc
  have hnp : -(B ^ 3 / (2 * c)) * Real.exp (-c * B ^ 2) ≤ 0 := by
    have : 0 ≤ B ^ 3 / (2 * c) * Real.exp (-c * B ^ 2) := by positivity
    linarith
  linarith

/-- Denominator lower bound: `D > 0.37 * t^(3/2)` for `n ≥ 8100` and `t = √(S / n)`. -/
private lemma D_lower_bound {n : ℕ} (hn : 8100 ≤ n) {t : ℝ} (ht : t = Real.sqrt (zetaTwo / (n : ℝ))) :
    (37 / 100) * (t * Real.sqrt t) < ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u) := by
  have hn_pos : 0 < n := by omega
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr (div_pos zetaTwo_pos (by exact_mod_cast hn_pos))
  have ht1 : t ≤ 1 / 70 := by
    rw [ht]
    have hle : zetaTwo / (n : ℝ) ≤ (1 / 70) ^ 2 := by
      have hnR : (8100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      nlinarith [zetaTwo_lt]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  have hst : Real.sqrt t ≤ 1 / 8 := by
    have hle : t ≤ (1 / 8) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  set s : ℝ := t * Real.sqrt t
  have hs0 : 0 < s := by positivity
  -- Change variables `u = s * v`.
  have hsub : ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u) =
      s * ∫ v in (0 : ℝ)..(Real.pi / s), rho t (s * v) * Real.cos (psi t n (s * v)) := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / s) (c := s)
      (f := fun u : ℝ => rho t u * Real.cos (psi t n u))
    have hpi_s : s * (Real.pi / s) = Real.pi := by field_simp [hs0.ne']
    rw [mul_zero, hpi_s, smul_eq_mul] at h
    rw [h hs0.ne', ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  rw [hsub, mul_comm (37 / 100) s]
  refine mul_lt_mul_of_pos_left ?_ hs0
  set B1 : ℝ := 1 / (2 * Real.sqrt t)
  set B2 : ℝ := 1 / Real.sqrt t
  set B3 : ℝ := Real.pi / s
  have h1_B1 : (1 : ℝ) ≤ B1 := by
    dsimp only [B1]; rw [le_div_iff₀ (by positivity)]; linarith
  have hB1_B2 : B1 ≤ B2 := by
    dsimp only [B1, B2]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Real.sqrt_pos.mpr ht0])
  have hB2_B3 : B2 ≤ B3 := by
    dsimp only [B2, B3, s]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hmul := mul_le_mul_of_nonneg_right (show t ≤ Real.pi by linarith) (Real.sqrt_pos.mpr ht0).le
    linarith
  have hcont : Continuous (fun v : ℝ => rho t (s * v) * Real.cos (psi t n (s * v))) :=
    ((continuous_rho ht0).comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp ((continuous_psi ht0 n).comp (continuous_const.mul continuous_id)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 B3),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 1 B1) (hcont.intervalIntegrable B1 B3),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable B1 B2) (hcont.intervalIntegrable B2 B3)]
  -- Piece 1: `[0, 1]` > `0.94 * 0.611 = 0.57434`.
  have hP1 : (574 / 1000 : ℝ) < ∫ v in (0 : ℝ)..1, rho t (s * v) * Real.cos (psi t n (s * v)) := by
    have hlow : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        (94 / 100) * (1 - 5 / 3 * v ^ 2 + (5 / 3 * v ^ 2) ^ 2 / 2 - (5 / 3 * v ^ 2) ^ 3 / 6) ≤
        rho t (s * v) * Real.cos (psi t n (s * v)) := by
      intro v hv
      have hv0 : 0 ≤ v := hv.1
      have hv1 : v ≤ 1 := hv.2
      have hpsi := abs_psi_le hn_pos ht (show 0 ≤ s * v by positivity)
      rw [show s * v / (t * Real.sqrt t) = v by dsimp only [s]; field_simp [hs0.ne']] at hpsi
      have hpsi_b : |psi t n (s * v)| ≤ 1 / 3 := by
        have hv3 : v ^ 3 ≤ 1 := pow_le_one₀ hv0 hv1
        nlinarith [hst]
      have hcos_b : (94 / 100 : ℝ) ≤ Real.cos (psi t n (s * v)) := by
        have hc := one_sub_cos_le (psi t n (s * v))
        have hsq : psi t n (s * v) ^ 2 ≤ (1 / 3) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpsi_b 2
        linarith
      have hrho_b : 1 - 5 / 3 * v ^ 2 + (5 / 3 * v ^ 2) ^ 2 / 2 - (5 / 3 * v ^ 2) ^ 3 / 6 ≤ rho t (s * v) := by
        have hg := rho_ge_gauss ht0 (s * v)
        rw [show s * v / (t * Real.sqrt t) = v by dsimp only [s]; field_simp [hs0.ne']] at hg
        have hc := exp_neg_ge_cubic (show 0 ≤ 5 / 3 * v ^ 2 by positivity)
        have hneg : -(5 / 3 * v ^ 2) = -5 / 3 * v ^ 2 := by ring
        rw [hneg] at hc
        exact hc.trans hg
      have h1 := mul_le_mul_of_nonneg_left hrho_b (by norm_num : (0 : ℝ) ≤ 94 / 100)
      have h2 := mul_le_mul_of_nonneg_left hcos_b (rho_pos t (s * v)).le
      linarith
    have hint_poly : ∫ v in (0 : ℝ)..1, (94 / 100 : ℝ) *
        (1 - 5 / 3 * v ^ 2 + (5 / 3 * v ^ 2) ^ 2 / 2 - (5 / 3 * v ^ 2) ^ 3 / 6) =
        94 / 100 * (347 / 567) := by
      have hd : ∀ v : ℝ, HasDerivAt
          (fun w : ℝ => (94 / 100 : ℝ) * (w - 5 / 9 * w ^ 3 + 5 / 18 * w ^ 5 - 125 / 1134 * w ^ 7))
          ((94 / 100 : ℝ) * (1 - 5 / 3 * v ^ 2 + (5 / 3 * v ^ 2) ^ 2 / 2 - (5 / 3 * v ^ 2) ^ 3 / 6)) v := by
        intro v
        have h1 : HasDerivAt (fun w : ℝ => w) 1 v := hasDerivAt_id' v
        have h2 : HasDerivAt (fun w : ℝ => 5 / 9 * w ^ 3) (5 / 3 * v ^ 2) v :=
          ((hasDerivAt_pow 3 v).const_mul (5 / 9)).congr_deriv (by norm_num; ring)
        have h3 : HasDerivAt (fun w : ℝ => 5 / 18 * w ^ 5) (25 / 18 * v ^ 4) v :=
          ((hasDerivAt_pow 5 v).const_mul (5 / 18)).congr_deriv (by norm_num; ring)
        have h4 : HasDerivAt (fun w : ℝ => 125 / 1134 * w ^ 7) (125 / 162 * v ^ 6) v :=
          ((hasDerivAt_pow 7 v).const_mul (125 / 1134)).congr_deriv (by norm_num; ring)
        exact ((((h1.sub h2).add h3).sub h4).const_mul (94 / 100)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      norm_num
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) (hcont.intervalIntegrable _ _) hlow
    rw [hint_poly] at hmono
    linarith
  -- Piece 2: `|∫_1^B1| ≤ 0.20`.
  have hP2 : -(20 / 100 : ℝ) ≤ ∫ v in (1 : ℝ)..B1, rho t (s * v) * Real.cos (psi t n (s * v)) := by
    have hneg : ∫ v in (1 : ℝ)..B1, (-(v * Real.exp (-(98 / 100) * v ^ 2))) ≤
        ∫ v in (1 : ℝ)..B1, rho t (s * v) * Real.cos (psi t n (s * v)) := by
      apply intervalIntegral.integral_mono_on h1_B1 ((by fun_prop : Continuous _).intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)
      intro v hv
      have hu0 : 0 ≤ s * v := mul_nonneg hs0.le (by linarith [hv.1])
      have hu1 : s * v ≤ t / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hv.2 hs0.le
        have hB1s : s * B1 = t / 2 := by dsimp only [s, B1]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hrho := rho_le_central ht0 ht1 hu0 hu1
      rw [show s * v / (t * Real.sqrt t) = v by dsimp only [s]; field_simp [hs0.ne']] at hrho
      have hcos : -1 ≤ Real.cos (psi t n (s * v)) := Real.neg_one_le_cos _
      have hv1 : (1 : ℝ) ≤ v := hv.1
      have hle1 : -Real.exp (-(98 / 100) * v ^ 2) ≤ rho t (s * v) * Real.cos (psi t n (s * v)) := by
        nlinarith [rho_pos t (s * v), hrho, hcos]
      have hle2 : -(v * Real.exp (-(98 / 100) * v ^ 2)) ≤ -Real.exp (-(98 / 100) * v ^ 2) := by
        nlinarith [Real.exp_pos (-(98 / 100) * v ^ 2)]
      exact hle2.trans hle1
    have hd : ∀ v : ℝ, HasDerivAt (fun w : ℝ => Real.exp (-(98 / 100) * w ^ 2) / (196 / 100))
        (-(v * Real.exp (-(98 / 100) * v ^ 2))) v := by
      intro v
      have ha : HasDerivAt (fun w : ℝ => -(98 / 100) * w ^ 2) (-(196 / 100) * v) v :=
        ((hasDerivAt_pow 2 v).const_mul (-(98 / 100))).congr_deriv (by norm_num; ring)
      exact ((ha.exp).div_const (196 / 100)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hneg
    have hexp_98 : (261 / 100 : ℝ) ≤ Real.exp (98 / 100) := by
      have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 98 / 100) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hp
      norm_num at hp ⊢; linarith
    have hinv98 : Real.exp (-(98 / 100) * 1 ^ 2) / (196 / 100) ≤ 20 / 100 := by
      rw [one_pow, mul_one, Real.exp_neg]
      have h1 : (Real.exp (98 / 100))⁻¹ ≤ (261 / 100)⁻¹ :=
        inv_anti₀ (by norm_num) hexp_98
      linarith
    have hposB1 : 0 ≤ Real.exp (-(98 / 100) * B1 ^ 2) / (196 / 100) := by positivity
    linarith
  -- Piece 3: `|∫_B1^B2| ≤ 0.001`.
  have hP3 : -(1 / 1000 : ℝ) ≤ ∫ v in B1..B2, rho t (s * v) * Real.cos (psi t n (s * v)) := by
    have hneg : ∫ _ in B1..B2, (-(6 / 100 * t ^ 2)) ≤
        ∫ v in B1..B2, rho t (s * v) * Real.cos (psi t n (s * v)) := by
      apply intervalIntegral.integral_mono_on hB1_B2 intervalIntegrable_const (hcont.intervalIntegrable _ _)
      intro v hv
      have hu0 : t / 2 ≤ s * v := by
        have hmul := mul_le_mul_of_nonneg_left hv.1 hs0.le
        have hB1s : s * B1 = t / 2 := by dsimp only [s, B1]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hu1 : s * v ≤ t := by
        have hmul := mul_le_mul_of_nonneg_left hv.2 hs0.le
        have hB2s : s * B2 = t := by dsimp only [s, B2]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hrho := (rho_le_mid ht0 ht1 hu0 hu1).trans (exp_neg_inv_6t_le ht0 ht1)
      have hcos : -1 ≤ Real.cos (psi t n (s * v)) := Real.neg_one_le_cos _
      nlinarith [rho_pos t (s * v)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hneg
    have hlen : B2 - B1 = 1 / (2 * Real.sqrt t) := by dsimp only [B1, B2]; ring
    rw [hlen] at hneg
    have hmul_b : 1 / (2 * Real.sqrt t) * (6 / 100 * t ^ 2) ≤ 1 / 1000 := by
      have hrew : 1 / (2 * Real.sqrt t) * (6 / 100 * t ^ 2) = 3 / 100 * t * Real.sqrt t := by
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
        field_simp [(Real.sqrt_pos.mpr ht0).ne']; nlinarith [hsq]
      rw [hrew]; nlinarith
    linarith
  -- Piece 4: `|∫_B2^B3| ≤ 0.001`.
  have hP4 : -(1 / 1000 : ℝ) ≤ ∫ v in B2..B3, rho t (s * v) * Real.cos (psi t n (s * v)) := by
    have hneg : ∫ _ in B2..B3, (-(35 / 10000 * t ^ 4)) ≤
        ∫ v in B2..B3, rho t (s * v) * Real.cos (psi t n (s * v)) := by
      apply intervalIntegral.integral_mono_on hB2_B3 intervalIntegrable_const (hcont.intervalIntegrable _ _)
      intro v hv
      have hu0 : t ≤ s * v := by
        have hmul := mul_le_mul_of_nonneg_left hv.1 hs0.le
        have hB2s : s * B2 = t := by dsimp only [s, B2]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hu1 : s * v ≤ Real.pi := by
        have hmul := mul_le_mul_of_nonneg_left hv.2 hs0.le
        have hB3s : s * B3 = Real.pi := by dsimp only [B3]; field_simp [hs0.ne']
        linarith
      have hrho := (rho_le_outer ht0 ht1 hu0 hu1).trans (exp_neg_inv_3t_le ht0 ht1)
      have hcos : -1 ≤ Real.cos (psi t n (s * v)) := Real.neg_one_le_cos _
      nlinarith [rho_pos t (s * v)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hneg
    have hlen_le : B3 - B2 ≤ Real.pi / s := by
      have : 0 ≤ B2 := by positivity
      linarith
    have hmul_b : (B3 - B2) * (35 / 10000 * t ^ 4) ≤ 1 / 1000 := by
      have h1 : (B3 - B2) * (35 / 10000 * t ^ 4) ≤ (Real.pi / s) * (35 / 10000 * t ^ 4) :=
        mul_le_mul_of_nonneg_right hlen_le (by positivity)
      have h2 : (Real.pi / s) * (35 / 10000 * t ^ 4) = 35 / 10000 * Real.pi * t ^ 2 * Real.sqrt t := by
        dsimp only [s]
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
        field_simp [ht0.ne', (Real.sqrt_pos.mpr ht0).ne']
        nlinarith [hsq]
      rw [h2] at h1
      have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
      have ht2 : t ^ 2 ≤ (1 / 70) ^ 2 := pow_le_pow_left₀ ht0.le ht1 2
      have hprod : 35 / 10000 * Real.pi * t ^ 2 * Real.sqrt t ≤
          35 / 10000 * (315 / 100) * (1 / 70) ^ 2 * (1 / 8) := by
        gcongr
      linarith
    linarith
  linarith

/-- Numerator upper bound: `E < 1.70 * t^2 * t^(3/2)` for `n ≥ 8100` and `t = √(S / n)`. -/
private lemma E_upper_bound {n : ℕ} (hn : 8100 ≤ n) {t : ℝ} (ht : t = Real.sqrt (zetaTwo / (n : ℝ))) :
    ∫ u in (0 : ℝ)..Real.pi, rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)| <
      (17 / 10) * t ^ 2 * (t * Real.sqrt t) := by
  have hn_pos : 0 < n := by omega
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr (div_pos zetaTwo_pos (by exact_mod_cast hn_pos))
  have ht1 : t ≤ 1 / 70 := by
    rw [ht]
    have hle : zetaTwo / (n : ℝ) ≤ (1 / 70) ^ 2 := by
      have hnR : (8100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      nlinarith [zetaTwo_lt]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  have hst : Real.sqrt t ≤ 1 / 8 := by
    have hle : t ≤ (1 / 8) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  set s : ℝ := t * Real.sqrt t
  have hs0 : 0 < s := by positivity
  have hsub : ∫ u in (0 : ℝ)..Real.pi, rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)| =
      s * ∫ v in (0 : ℝ)..(Real.pi / s), rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / s) (c := s)
      (f := fun u : ℝ => rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|)
    have hpi_s : s * (Real.pi / s) = Real.pi := by field_simp [hs0.ne']
    rw [mul_zero, hpi_s, smul_eq_mul] at h
    rw [h hs0.ne', ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  rw [hsub, mul_comm ((17 / 10) * t ^ 2) s]
  refine mul_lt_mul_of_pos_left ?_ hs0
  set B1 : ℝ := 1 / (2 * Real.sqrt t)
  set B2 : ℝ := 1 / Real.sqrt t
  set B3 : ℝ := Real.pi / s
  have h0_B1 : (0 : ℝ) ≤ B1 := by positivity
  have hB1_B2 : B1 ≤ B2 := by
    dsimp only [B1, B2]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Real.sqrt_pos.mpr ht0])
  have hB2_B3 : B2 ≤ B3 := by
    dsimp only [B2, B3, s]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (show t ≤ Real.pi by linarith [Real.pi_gt_three]) (Real.sqrt_pos.mpr ht0).le
    linarith
  have hcont : Continuous (fun v : ℝ =>
      rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))|) :=
    ((continuous_rho ht0).comp (continuous_const.mul continuous_id)).mul
      (continuous_abs.comp ((Real.continuous_cos.comp
        (((continuous_psi ht0 n).comp (continuous_const.mul continuous_id)).sub (continuous_const.mul continuous_id))).sub
        (Real.continuous_cos.comp ((continuous_psi ht0 n).comp (continuous_const.mul continuous_id)))))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 B1) (hcont.intervalIntegrable B1 B3),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable B1 B2) (hcont.intervalIntegrable B2 B3)]
  -- Piece 1: `[0, B1]` ≤ `1.65 * t^2`.
  have hE1 : ∫ v in (0 : ℝ)..B1, rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤
      (165 / 100) * t ^ 2 := by
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) B1,
        rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤
        t ^ 2 * ((1 + 1 / 140) * (v ^ 2 * Real.exp (-(98 / 100) * v ^ 2)) +
          (5 / 3) * (v ^ 4 * Real.exp (-(98 / 100) * v ^ 2))) := by
      intro v hv
      have hv0 : 0 ≤ v := hv.1
      have hu0 : 0 ≤ s * v := by positivity
      have hu1 : s * v ≤ t / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hv.2 hs0.le
        have hB1s : s * B1 = t / 2 := by dsimp only [s, B1]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hrho := rho_le_central ht0 ht1 hu0 hu1
      rw [show s * v / (t * Real.sqrt t) = v by dsimp only [s]; field_simp [hs0.ne']] at hrho
      have hcos_diff : |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤
          (s * v) ^ 2 / 2 + |psi t n (s * v)| * (s * v) := by
        have hid : Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v)) =
            Real.cos (psi t n (s * v)) * (Real.cos (s * v) - 1) +
            Real.sin (psi t n (s * v)) * Real.sin (s * v) := by
          rw [Real.cos_sub]; ring
        rw [hid]
        have htri := abs_add_le (Real.cos (psi t n (s * v)) * (Real.cos (s * v) - 1))
          (Real.sin (psi t n (s * v)) * Real.sin (s * v))
        rw [abs_mul, abs_mul] at htri
        have h1 : |Real.cos (psi t n (s * v))| * |Real.cos (s * v) - 1| ≤ (s * v) ^ 2 / 2 := by
          have hc1 : |Real.cos (psi t n (s * v))| ≤ 1 := Real.abs_cos_le_one _
          have hc2 : |Real.cos (s * v) - 1| = 1 - Real.cos (s * v) := by
            rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]; ring
          rw [hc2]
          exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _)) hc1).trans (one_sub_cos_le _)
        have h2 : |Real.sin (psi t n (s * v))| * |Real.sin (s * v)| ≤ |psi t n (s * v)| * (s * v) := by
          have hs1 : |Real.sin (psi t n (s * v))| ≤ |psi t n (s * v)| := Real.abs_sin_le_abs
          have hs2 : |Real.sin (s * v)| ≤ s * v := by
            simpa [abs_of_nonneg hu0] using Real.abs_sin_le_abs (x := s * v)
          exact mul_le_mul hs1 hs2 (abs_nonneg _) (abs_nonneg _)
        linarith
      have hpsi := abs_psi_le hn_pos ht hu0
      rw [show s * v / (t * Real.sqrt t) = v by dsimp only [s]; field_simp [hs0.ne']] at hpsi
      have hcomb : (s * v) ^ 2 / 2 + |psi t n (s * v)| * (s * v) ≤
          t ^ 2 * ((1 + 1 / 140) * v ^ 2 + 5 / 3 * v ^ 4) := by
        have h1 : |psi t n (s * v)| * (s * v) ≤ Real.sqrt t * (v + 5 / 3 * v ^ 3) * (s * v) :=
          mul_le_mul_of_nonneg_right hpsi hu0
        have h2 : Real.sqrt t * (v + 5 / 3 * v ^ 3) * (s * v) = t ^ 2 * (v ^ 2 + 5 / 3 * v ^ 4) := by
          dsimp only [s]; have hsq := Real.sq_sqrt ht0.le
          calc Real.sqrt t * (v + 5 / 3 * v ^ 3) * (t * Real.sqrt t * v)
              = t * Real.sqrt t ^ 2 * (v ^ 2 + 5 / 3 * v ^ 4) := by ring
            _ = t ^ 2 * (v ^ 2 + 5 / 3 * v ^ 4) := by rw [hsq]; ring
        have h3 : (s * v) ^ 2 / 2 = t ^ 2 * (t / 2 * v ^ 2) := by
          dsimp only [s]; have hsq := Real.sq_sqrt ht0.le; rw [mul_pow, mul_pow, hsq]; ring
        have h4 : t / 2 ≤ 1 / 140 := by linarith
        have h5 : t ^ 2 * (t / 2 * v ^ 2) ≤ t ^ 2 * (1 / 140 * v ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (sq_nonneg v)) (sq_nonneg t)
        linarith
      calc rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))|
          ≤ Real.exp (-(98 / 100) * v ^ 2) * (t ^ 2 * ((1 + 1 / 140) * v ^ 2 + 5 / 3 * v ^ 4)) :=
            mul_le_mul hrho (hcos_diff.trans hcomb) (abs_nonneg _) (Real.exp_pos _).le
        _ = t ^ 2 * ((1 + 1 / 140) * (v ^ 2 * Real.exp (-(98 / 100) * v ^ 2)) +
            (5 / 3) * (v ^ 4 * Real.exp (-(98 / 100) * v ^ 2))) := by ring
    have hmono := intervalIntegral.integral_mono_on (μ := volume) h0_B1 (hcont.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hI0 : ∫ v in (0 : ℝ)..B1, Real.exp (-(98 / 100) * v ^ 2) ≤ 90 / 100 := by
      have h1 := integral_gauss_le (c := 98 / 100) (by norm_num) h0_B1
      have hpi : Real.pi / (98 / 100) ≤ (90 / 50) ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]
        linarith [Real.pi_lt_d2]
      have h2 := Real.sqrt_le_sqrt hpi
      rw [Real.sqrt_sq (by norm_num)] at h2
      linarith
    have hI2 : ∫ v in (0 : ℝ)..B1, v ^ 2 * Real.exp (-(98 / 100) * v ^ 2) ≤ 46 / 100 := by
      have h1 := integral_v2_gauss_le (c := 98 / 100) (by norm_num) h0_B1
      linarith
    have hI4 : ∫ v in (0 : ℝ)..B1, v ^ 4 * Real.exp (-(98 / 100) * v ^ 2) ≤ 71 / 100 := by
      have h1 := integral_v4_gauss_le (c := 98 / 100) (by norm_num) h0_B1
      linarith
    have htot : (1 + 1 / 140) * (∫ v in (0 : ℝ)..B1, v ^ 2 * Real.exp (-(98 / 100) * v ^ 2)) +
        5 / 3 * (∫ v in (0 : ℝ)..B1, v ^ 4 * Real.exp (-(98 / 100) * v ^ 2)) ≤ 165 / 100 := by
      linarith
    exact hmono.trans ((mul_le_mul_of_nonneg_left htot (sq_nonneg t)).trans_eq (mul_comm _ _))
  -- Piece 2: `[B1, B2]` ≤ `0.01 * t^2`.
  have hE2 : ∫ v in B1..B2, rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤
      (1 / 100) * t ^ 2 := by
    have hle : ∫ v in B1..B2, rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤
        ∫ _ in B1..B2, (6 / 100 * t ^ 2) * t := by
      apply intervalIntegral.integral_mono_on hB1_B2 (hcont.intervalIntegrable _ _) intervalIntegrable_const
      intro v hv
      have hu0 : t / 2 ≤ s * v := by
        have hmul := mul_le_mul_of_nonneg_left hv.1 hs0.le
        have hB1s : s * B1 = t / 2 := by dsimp only [s, B1]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hu1 : s * v ≤ t := by
        have hmul := mul_le_mul_of_nonneg_left hv.2 hs0.le
        have hB2s : s * B2 = t := by dsimp only [s, B2]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hrho := (rho_le_mid ht0 ht1 hu0 hu1).trans (exp_neg_inv_6t_le ht0 ht1)
      have hcos_lip : |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤ t := by
        have h1 := Real.abs_cos_sub_cos_le (psi t n (s * v) - s * v) (psi t n (s * v))
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (show 0 ≤ s * v by linarith)] at h1
        exact h1.trans hu1
      exact mul_le_mul hrho hcos_lip (abs_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : B2 - B1 = 1 / (2 * Real.sqrt t) := by dsimp only [B1, B2]; ring
    rw [hlen] at hle
    have hsimp : 1 / (2 * Real.sqrt t) * ((6 / 100 * t ^ 2) * t) = (3 / 100 * Real.sqrt t) * t ^ 2 := by
      have hsq := Real.sq_sqrt ht0.le
      field_simp [(Real.sqrt_pos.mpr ht0).ne']; nlinarith [hsq]
    rw [hsimp] at hle
    nlinarith [sq_nonneg t]
  -- Piece 3: `[B2, B3]` ≤ `0.01 * t^2`.
  have hE3 : ∫ v in B2..B3, rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤
      (1 / 100) * t ^ 2 := by
    have hle : ∫ v in B2..B3, rho t (s * v) * |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤
        ∫ _ in B2..B3, (35 / 10000 * t ^ 4) * 2 := by
      apply intervalIntegral.integral_mono_on hB2_B3 (hcont.intervalIntegrable _ _) intervalIntegrable_const
      intro v hv
      have hu0 : t ≤ s * v := by
        have hmul := mul_le_mul_of_nonneg_left hv.1 hs0.le
        have hB2s : s * B2 = t := by dsimp only [s, B2]; field_simp [(Real.sqrt_pos.mpr ht0).ne']
        linarith
      have hu1 : s * v ≤ Real.pi := by
        have hmul := mul_le_mul_of_nonneg_left hv.2 hs0.le
        have hB3s : s * B3 = Real.pi := by dsimp only [B3]; field_simp [hs0.ne']
        linarith
      have hrho := (rho_le_outer ht0 ht1 hu0 hu1).trans (exp_neg_inv_3t_le ht0 ht1)
      have hcos2 : |Real.cos (psi t n (s * v) - s * v) - Real.cos (psi t n (s * v))| ≤ 2 := by
        have h1 := Real.abs_cos_le_one (psi t n (s * v) - s * v)
        have h2 := Real.abs_cos_le_one (psi t n (s * v))
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      exact mul_le_mul hrho hcos2 (abs_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen_le : B3 - B2 ≤ Real.pi / s := by
      have : 0 ≤ B2 := by positivity
      linarith
    have h1 : (B3 - B2) * ((35 / 10000 * t ^ 4) * 2) ≤ (Real.pi / s) * ((35 / 10000 * t ^ 4) * 2) :=
      mul_le_mul_of_nonneg_right hlen_le (by positivity)
    have h2 : (Real.pi / s) * ((35 / 10000 * t ^ 4) * 2) = (7 / 1000 * Real.pi * Real.sqrt t) * t ^ 2 := by
      dsimp only [s]; have hsq := Real.sq_sqrt ht0.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp [ht0.ne', hst_ne]
      rw [hsq]; ring
    rw [h2] at h1
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hc : 7 / 1000 * Real.pi * Real.sqrt t ≤ 1 / 100 := by
      nlinarith [Real.pi_pos, Real.sqrt_nonneg t]
    exact hle.trans (h1.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg t)))
  nlinarith [sq_nonneg t]

end IntegralComparison

/- ### Section 5: One-Step Log-Ratio Bound and Main Theorem -/

section MainProof

private lemma log_ratio_le {n : ℕ} (hn : 8100 ≤ n) :
    Real.log ((OMA.S_oeis_a000041.a (n + 1) : ℝ) / (OMA.S_oeis_a000041.a n : ℝ)) ≤
      (138 / 100) / Real.sqrt (n : ℝ) := by
  have hn_pos : 0 < n := by omega
  set t : ℝ := Real.sqrt (zetaTwo / (n : ℝ))
  have ht0 : 0 < t := Real.sqrt_pos.mpr (div_pos zetaTwo_pos (by exact_mod_cast hn_pos))
  have ht1 : t ≤ 1 / 70 := by
    have hle : zetaTwo / (n : ℝ) ≤ (1 / 70) ^ 2 := by
      have hnR : (8100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      nlinarith [zetaTwo_lt]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  have hD := D_lower_bound hn (t := t) rfl
  have hE := E_upper_bound hn (t := t) rfl
  have hD_pos : 0 < ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u) :=
    lt_trans (by positivity) hD
  have hcont_D : Continuous (fun u : ℝ => rho t u * Real.cos (psi t n u)) :=
    (continuous_rho ht0).mul (Real.continuous_cos.comp (continuous_psi ht0 n))
  have hcont_N : Continuous (fun u : ℝ => rho t u * Real.cos (psi t n u - u)) :=
    (continuous_rho ht0).mul (Real.continuous_cos.comp ((continuous_psi ht0 n).sub continuous_id))
  have hcont_E : Continuous (fun u : ℝ => rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|) :=
    (continuous_rho ht0).mul (continuous_abs.comp ((Real.continuous_cos.comp ((continuous_psi ht0 n).sub continuous_id)).sub
      (Real.continuous_cos.comp (continuous_psi ht0 n))))
  have hratio := one_step_ratio_bound ht0 n hD_pos hcont_E hcont_D hcont_N
  have hED : (∫ u in (0 : ℝ)..Real.pi, rho t u * |Real.cos (psi t n u - u) - Real.cos (psi t n u)|) /
      (∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u)) ≤ 5 * t ^ 2 := by
    rw [div_le_iff₀ hD_pos]
    have h1 : (17 / 10) * t ^ 2 * (t * Real.sqrt t) ≤ 5 * t ^ 2 * ((37 / 100) * (t * Real.sqrt t)) := by
      have : 0 ≤ t ^ 2 * (t * Real.sqrt t) := by positivity
      nlinarith
    have h2 : 5 * t ^ 2 * ((37 / 100) * (t * Real.sqrt t)) ≤
        5 * t ^ 2 * ∫ u in (0 : ℝ)..Real.pi, rho t u * Real.cos (psi t n u) :=
      mul_le_mul_of_nonneg_left hD.le (by positivity)
    linarith
  have hrat_le : Real.exp (-t) * ((OMA.S_oeis_a000041.a (n + 1) : ℝ) / (OMA.S_oeis_a000041.a n : ℝ)) ≤
      1 + 5 * t ^ 2 := hratio.trans (by linarith)
  have hpos_rat : 0 < (OMA.S_oeis_a000041.a (n + 1) : ℝ) / (OMA.S_oeis_a000041.a n : ℝ) :=
    div_pos (by exact_mod_cast a_pos (n + 1)) (by exact_mod_cast a_pos n)
  have hlog : Real.log ((OMA.S_oeis_a000041.a (n + 1) : ℝ) / (OMA.S_oeis_a000041.a n : ℝ)) ≤ t + 5 * t ^ 2 := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hpos_rat) hrat_le
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_rat.ne', Real.log_exp] at h1
    have h2 : Real.log (1 + 5 * t ^ 2) ≤ 5 * t ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 5 * t ^ 2 by positivity)]
    linarith
  refine hlog.trans ?_
  have ht_b : t + 5 * t ^ 2 ≤ (15 / 14) * t := by nlinarith
  refine ht_b.trans ?_
  have hsq : ((15 / 14) * t) ^ 2 ≤ ((138 / 100) / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, div_pow ((138 / 100 : ℝ)), Real.sq_sqrt (div_nonneg zetaTwo_pos.le (by positivity)), Real.sq_sqrt (by positivity)]
    have hnum : (15 / 14 : ℝ) ^ 2 * zetaTwo ≤ (138 / 100) ^ 2 := by nlinarith [zetaTwo_lt]
    rw [show (15 / 14 : ℝ) ^ 2 * (zetaTwo / (n : ℝ)) = ((15 / 14 : ℝ) ^ 2 * zetaTwo) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hnn : 0 ≤ (138 / 100) / Real.sqrt (n : ℝ) := by positivity
  nlinarith [sq_nonneg ((15 / 14) * t - (138 / 100) / Real.sqrt (n : ℝ))]

end MainProof

end OMA.P_A000041_Growth

theorem OMA.solution : OMA.R_oeis_a000041_R1_H2_R1.H2 := by
  intro k j hk hkj hj
  have hlog_sum : Real.log ((OMA.S_oeis_a000041.a j : ℝ) / (OMA.S_oeis_a000041.a k : ℝ)) ≤
      ((j - k : ℕ) : ℝ) * ((138 / 100) / Real.sqrt (k : ℝ)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero =>
      simp only [add_zero, Nat.cast_zero, zero_mul]
      rw [div_self (by exact_mod_cast (OMA.P_A000041_Growth.a_pos k).ne'), Real.log_one]
    | succ d ih =>
      have ha1 : (0 : ℝ) < (OMA.S_oeis_a000041.a k : ℝ) := by exact_mod_cast OMA.P_A000041_Growth.a_pos k
      have ha2 : (0 : ℝ) < (OMA.S_oeis_a000041.a (k + d) : ℝ) := by exact_mod_cast OMA.P_A000041_Growth.a_pos (k + d)
      have ha3 : (0 : ℝ) < (OMA.S_oeis_a000041.a (k + d + 1) : ℝ) := by exact_mod_cast OMA.P_A000041_Growth.a_pos (k + d + 1)
      have hdiv : (OMA.S_oeis_a000041.a (k + (d + 1)) : ℝ) / (OMA.S_oeis_a000041.a k : ℝ) =
          ((OMA.S_oeis_a000041.a (k + d) : ℝ) / (OMA.S_oeis_a000041.a k : ℝ)) *
          ((OMA.S_oeis_a000041.a (k + d + 1) : ℝ) / (OMA.S_oeis_a000041.a (k + d) : ℝ)) := by
        rw [← add_assoc]; field_simp [ha1.ne', ha2.ne']
      rw [hdiv, Real.log_mul (div_pos ha2 ha1).ne' (div_pos ha3 ha2).ne']
      have hstep := OMA.P_A000041_Growth.log_ratio_le (n := k + d) (by omega)
      have hsqrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + d : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right k d)
      have hstep' : Real.log ((OMA.S_oeis_a000041.a (k + d + 1) : ℝ) / (OMA.S_oeis_a000041.a (k + d) : ℝ)) ≤
          (138 / 100) / Real.sqrt (k : ℝ) :=
        hstep.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))) hsqrt_le)
      have ih' := ih (by omega) (by omega)
      push_cast; linarith
  have hjk : ((j - k : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) / 2 := by
    have hnat : j - k ≤ Nat.sqrt k / 2 := by omega
    have hnat2 : 2 * (j - k) ≤ Nat.sqrt k := by omega
    have hsq : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le k
    have h2 : (2 : ℝ) * ((j - k : ℕ) : ℝ) ≤ (Nat.sqrt k : ℝ) := by exact_mod_cast hnat2
    linarith
  have hlog2 : Real.log ((OMA.S_oeis_a000041.a j : ℝ) / (OMA.S_oeis_a000041.a k : ℝ)) < Real.log 2 := by
    have h1 : ((j - k : ℕ) : ℝ) * ((138 / 100) / Real.sqrt (k : ℝ)) ≤ 69 / 100 := by
      have hmul := mul_le_mul_of_nonneg_right hjk (by positivity : (0 : ℝ) ≤ (138 / 100) / Real.sqrt (k : ℝ))
      have hsimp : Real.sqrt (k : ℝ) / 2 * ((138 / 100) / Real.sqrt (k : ℝ)) = 69 / 100 := by
        field_simp [(Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < (k : ℝ))).ne']
        ring
      linarith
    have h2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  have hrat2 : (OMA.S_oeis_a000041.a j : ℝ) / (OMA.S_oeis_a000041.a k : ℝ) < 2 := by
    have hpos : 0 < (OMA.S_oeis_a000041.a j : ℝ) / (OMA.S_oeis_a000041.a k : ℝ) :=
      div_pos (by exact_mod_cast OMA.P_A000041_Growth.a_pos j) (by exact_mod_cast OMA.P_A000041_Growth.a_pos k)
    exact (Real.log_lt_log_iff hpos (by norm_num)).mp hlog2
  have hle2 : OMA.S_oeis_a000041.a j ≤ 2 * OMA.S_oeis_a000041.a k := by
    have ha_pos : (0 : ℝ) < (OMA.S_oeis_a000041.a k : ℝ) := by exact_mod_cast OMA.P_A000041_Growth.a_pos k
    have hR : (OMA.S_oeis_a000041.a j : ℝ) < 2 * (OMA.S_oeis_a000041.a k : ℝ) := by
      rwa [div_lt_iff₀ ha_pos] at hrat2
    have hN : OMA.S_oeis_a000041.a j < 2 * OMA.S_oeis_a000041.a k := by exact_mod_cast hR
    omega
  omega

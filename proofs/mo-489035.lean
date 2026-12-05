import OMAStatements.S_mo_489035
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pair of adjacent coefficients at each power of four has sum one.
The first term of each pair controls ordinary divergence, while the mean
value inequality for the two Dirichlet weights gives normal convergence
of the paired series on the open right half-plane. -/

open Filter Finset Set
open scoped Topology

namespace OMA.LandauExample

noncomputable section

private def base (k : ℕ) : ℕ := 4 ^ (k + 1)

private lemma base_pos (k : ℕ) : 0 < base k := by unfold base; positivity
private lemma base_succ (k : ℕ) : base (k + 1) = base k * 4 := by
  simp only [base, pow_succ (4 : ℕ) (k + 1)]

private def position (j : ℕ) : ℕ := base (j / 2) + j % 2
private def weight (j : ℕ) : ℝ :=
  if j % 2 = 0 then (base (j / 2) : ℝ) else 1 - (base (j / 2) : ℝ)

@[simp] private lemma position_even (k : ℕ) : position (2 * k) = base k := by
  simp [position]
@[simp] private lemma position_odd (k : ℕ) : position (2 * k + 1) = base k + 1 := by
  have hd : (2 * k + 1) / 2 = k := by omega
  have hm : (2 * k + 1) % 2 = 1 := by omega
  simp [position, hd, hm]
@[simp] private lemma weight_even (k : ℕ) : weight (2 * k) = (base k : ℝ) := by
  simp [weight]
@[simp] private lemma weight_odd (k : ℕ) : weight (2 * k + 1) = 1 - (base k : ℝ) := by
  have hd : (2 * k + 1) / 2 = k := by omega
  have hm : (2 * k + 1) % 2 = 1 := by omega
  simp [weight, hd, hm]

private lemma parity_cases (j : ℕ) : (∃ k, j = 2*k) ∨ (∃ k, j = 2*k+1) := by
  by_cases h : j % 2 = 0
  · exact Or.inl ⟨j / 2, by omega⟩
  · exact Or.inr ⟨j / 2, by omega⟩

private lemma position_strict : StrictMono position := by
  apply strictMono_nat_of_lt_succ
  intro j
  rcases parity_cases j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp
  · rw [show 2*k+1+1 = 2*(k+1) by omega, position_even, position_odd, base_succ]
    have := base_pos k
    omega

/-- Index of the first occupied integer greater than or equal to a cutoff. -/
private def cut (N : ℕ) : ℕ :=
  Nat.find (show ∃ j, N ≤ position j from ⟨N, position_strict.id_le N⟩)

private lemma cut_le {N j : ℕ} : cut N ≤ j ↔ N ≤ position j := by
  constructor
  · intro h
    exact (Nat.find_spec (p := fun i => N ≤ position i) _).trans (position_strict.monotone h)
  · intro h
    exact Nat.find_min' (p := fun i => N ≤ position i) _ h

private lemma cut_spec (N : ℕ) : N ≤ position (cut N) := cut_le.mp le_rfl

private lemma cut_at (j : ℕ) : cut (position j) = j := by
  apply le_antisymm (cut_le.mpr le_rfl)
  exact position_strict.le_iff_le.mp (cut_spec _)

private lemma cut_mono : Monotone cut := by
  intro n m h
  exact cut_le.mpr (h.trans (cut_spec m))

private lemma cut_next (n : ℕ) :
    cut (n + 1) = if position (cut n) = n then cut n + 1 else cut n := by
  split_ifs with h
  · apply le_antisymm
    · apply cut_le.mpr
      have : position (cut n) < position (cut n + 1) :=
        position_strict (Nat.lt_succ_self (cut n))
      omega
    · by_contra! hl
      have : n+1 ≤ position (cut n) := cut_le.mp (by omega)
      omega
  · refine le_antisymm (cut_le.mpr ?_) (cut_mono (Nat.le_succ n))
    have := cut_spec n
    omega

private lemma cut_tendsto : Tendsto cut atTop atTop := by
  refine tendsto_atTop.2 fun j => eventually_atTop.2 ⟨position j, fun n hn => ?_⟩
  simpa only [cut_at] using cut_mono hn

private def pad {A : Type*} [Zero A] (u : ℕ → A) (n : ℕ) : A :=
  if position (cut n) = n then u (cut n) else 0

private lemma padded_sum {A : Type*} [AddCommMonoid A] (u : ℕ → A) (N : ℕ) :
    ∑ n ∈ range N, pad u n = ∑ j ∈ range (cut N), u j := by
  induction N with
  | zero =>
    have h : cut 0 = 0 := Nat.eq_zero_of_le_zero (cut_le.mpr (Nat.zero_le _))
    simp [h]
  | succ n ih =>
    rw [sum_range_succ, ih, cut_next]
    by_cases h : position (cut n) = n
    · simp [h, pad, sum_range_succ]
    · simp [h, pad]

private lemma even_sum {A : Type*} [AddCommMonoid A] (u : ℕ → A) (k : ℕ) :
    ∑ j ∈ range (2*k), u j = ∑ i ∈ range k, (u (2*i) + u (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    simp [add_assoc]

private def term (s : ℂ) (j : ℕ) : ℂ :=
  (weight j : ℂ) * (position j : ℂ) ^ (-s)

private def block (k : ℕ) (s : ℂ) : ℂ := term s (2*k) + term s (2*k+1)

private lemma weight_limit : Tendsto (fun j => ∑ i ∈ range j, weight i) atTop atTop := by
  have he (k : ℕ) : ∑ i ∈ range (2*k), weight i = (k : ℝ) := by
    rw [even_sum]
    simp
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨K, hK⟩ := exists_nat_ge b
  refine eventually_atTop.2 ⟨2*K, fun j hj => ?_⟩
  rcases parity_cases j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [he]
    exact hK.trans (by exact_mod_cast (show K ≤ k by omega))
  · rw [sum_range_succ, he, weight_even]
    have h : (K : ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    linarith [show (0 : ℝ) ≤ base k by positivity]

private lemma partial_eq (s : ℂ) (N : ℕ) :
    OMA.S_mo_489035.partialSum (pad weight) s N =
      ∑ j ∈ range (cut N), term s j := by
  rw [← padded_sum]
  apply sum_congr rfl
  intro n _
  by_cases h : position (cut n) = n <;> simp [pad, term, h]

private lemma scale_pow (k : ℕ) (a : ℝ) :
    (base k : ℝ) ^ a = ((4 : ℝ) ^ a) ^ (k + 1) := by
  simp only [base, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]

private lemma scale_summable (a : ℝ) (ha : a < 0) :
    Summable (fun k => (base k : ℝ) ^ a) := by
  have h := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) a)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 4) ha)
  simpa only [scale_pow, pow_succ] using h.mul_right ((4 : ℝ) ^ a)

private lemma deriv_diff_bound (x : ℝ) (hx : 0 < x) (s : ℂ) (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * x ^ (-s.re - 1) := by
  have hs' : -s ≠ 0 := by
    apply neg_ne_zero.mpr
    rintro rfl
    simp at hs
  have hder (y : ℝ) (hy : y ∈ Icc x (x + 1)) :
      HasDerivWithinAt (fun z : ℝ => (z : ℂ) ^ (-s))
        ((-s) * (y : ℂ) ^ (-s - 1)) (Icc x (x + 1)) y :=
    (hasDerivAt_ofReal_cpow_const (ne_of_gt (hx.trans_le hy.1)) hs').hasDerivWithinAt
  have hb (y : ℝ) (hy : y ∈ Ico x (x + 1)) :
      ‖(-s) * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le hy.1)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hy.1 (by linarith))
      (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hb (x+1)
    (show x+1 ∈ Icc x (x+1) from ⟨by linarith, le_rfl⟩)
  rw [norm_sub_rev]
  simpa only [add_sub_cancel_left, mul_one] using h

private lemma block_bound (k : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖block k s‖ ≤ (1 + ‖s‖) * (base k : ℝ) ^ (-s.re) := by
  let x : ℝ := base k
  have hx : 0 < x := Nat.cast_pos.mpr (base_pos k)
  let a : ℂ := (x : ℂ) ^ (-s)
  let b : ℂ := ((x + 1 : ℝ) : ℂ) ^ (-s)
  have heq : block k s = b + (x : ℂ) * (a - b) := by
    simp only [block, term, weight_even, weight_odd, position_even, position_odd,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_add,
      Nat.cast_one, a, b, x, Complex.ofReal_add]
    ring
  have hb : ‖b‖ ≤ x ^ (-s.re) := by
    change ‖((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x+1), Complex.neg_re]
    exact Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
  have hdiff : ‖a-b‖ ≤ ‖s‖ * x ^ (-s.re-1) := deriv_diff_bound x hx s hs
  have hmul : x ^ (-s.re-1) * x = x ^ (-s.re) := by
    calc
      x ^ (-s.re-1) * x = x ^ (-s.re-1) * x ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = x ^ (-s.re) := by rw [← Real.rpow_add hx]; congr 1; ring
  calc
    ‖block k s‖ = ‖b + (x : ℂ) * (a-b)‖ := congrArg norm heq
    _ ≤ ‖b‖ + ‖(x : ℂ) * (a-b)‖ := norm_add_le _ _
    _ = ‖b‖ + x * ‖a-b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    _ ≤ x ^ (-s.re) + x * (‖s‖ * x ^ (-s.re-1)) :=
      add_le_add hb (mul_le_mul_of_nonneg_left hdiff hx.le)
    _ = (1 + ‖s‖) * x ^ (-s.re) := by
      calc
        _ = x ^ (-s.re) + ‖s‖ * (x ^ (-s.re-1) * x) := by ring
        _ = _ := by rw [hmul]; ring

private def continuation (s : ℂ) : ℂ := ∑' k, block k s

private lemma block_summable (s : ℂ) (hs : 0 < s.re) : Summable (fun k => block k s) :=
  Summable.of_norm_bounded ((scale_summable (-s.re) (by linarith)).mul_left (1+‖s‖))
    (fun k => block_bound k s hs)

private lemma term_differentiable (j : ℕ) : Differentiable ℂ (fun s => term s j) := by
  have hj : 0 < position j := by
    dsimp [position]
    exact Nat.add_pos_left (base_pos _) _
  exact (differentiable_const (weight j : ℂ)).mul (differentiable_id.neg.const_cpow
    (Or.inl (by exact_mod_cast (ne_of_gt hj))))

private lemma holomorphic :
    DifferentiableOn ℂ continuation {s : ℂ | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let U := {z : ℂ | s.re/2 < z.re} ∩ {z : ℂ | ‖z‖ < ‖s‖+1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hmem : s ∈ U := by
    change s.re/2 < s.re ∧ ‖s‖ < ‖s‖+1
    constructor <;> linarith
  have hloc : DifferentiableOn ℂ continuation U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((scale_summable (-(s.re/2)) (by linarith)).mul_left (1 + (‖s‖+1))) ?_ hU ?_
    · intro k
      exact ((term_differentiable (2*k)).add (term_differentiable (2*k+1))).differentiableOn
    · intro k z hz
      obtain ⟨hr, hn⟩ := hz
      change s.re/2 < z.re at hr
      change ‖z‖ < ‖s‖+1 at hn
      apply (block_bound k z (by linarith)).trans
      apply mul_le_mul (by linarith)
      · apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast (base_pos k)
        · linarith
      · positivity
      · positivity
  exact (hloc.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

private lemma spike_norm (k : ℕ) (s : ℂ) :
    ‖term s (2*k)‖ = (base k : ℝ) ^ (1-s.re) := by
  simp only [term, weight_even, position_even]
  let x : ℝ := base k
  change ‖(x : ℂ) * (x : ℂ) ^ (-s)‖ = x ^ (1-s.re)
  have hx : 0 < x := Nat.cast_pos.mpr (base_pos k)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
  calc
    x * x ^ (-s.re) = x ^ (1:ℝ) * x ^ (-s.re) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx]; rfl

private lemma both_parities {u : ℕ → ℂ} {z : ℂ}
    (he : Tendsto (fun k => u (2*k)) atTop (𝓝 z))
    (ho : Tendsto (fun k => u (2*k+1)) atTop (𝓝 z)) : Tendsto u atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨a, ha⟩ := he ε hε
  obtain ⟨b, hb⟩ := ho ε hε
  refine ⟨2 * max a b, fun n hn => ?_⟩
  rcases parity_cases n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ha k (by omega)
  · exact hb k (by omega)

private lemma paired_limit (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun k => ∑ j ∈ range (2*k), term s j) atTop (𝓝 (continuation s)) := by
  simp only [even_sum]
  exact (block_summable s hs).hasSum.tendsto_sum_nat

private lemma spike_limit (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun k => term s (2*k)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [spike_norm, scale_pow, pow_succ]
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) (1 - s.re))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 4) (by linarith : 1-s.re < 0))
  simpa only [zero_mul] using hg.mul_const ((4:ℝ) ^ (1 - s.re))

private lemma converges (s : ℂ) (hs : 1 < s.re) :
    Tendsto (OMA.S_mo_489035.partialSum (pad weight) s) atTop (𝓝 (continuation s)) := by
  have he := paired_limit s (by linarith : 0 < s.re)
  have ht := spike_limit s hs
  have ho : Tendsto (fun k => ∑ j ∈ range (2*k+1), term s j) atTop (𝓝 (continuation s)) := by
    simpa only [sum_range_succ, add_zero] using he.add ht
  have hall := both_parities (u := fun j => ∑ i ∈ range j, term s i) he ho
  rw [show OMA.S_mo_489035.partialSum (pad weight) s =
    (fun N => ∑ i ∈ range (cut N), term s i) from funext (partial_eq s)]
  exact hall.comp cut_tendsto

private lemma diverges (s : ℂ) (hs : s.re ≤ 1) :
    ¬ ∃ L : ℂ, Tendsto (OMA.S_mo_489035.partialSum (pad weight) s) atTop (𝓝 L) := by
  rintro ⟨L, h⟩
  have hp : Tendsto (fun j => ∑ i ∈ range j, term s i) atTop (𝓝 L) := by
    simpa only [Function.comp_def, partial_eq, cut_at] using h.comp position_strict.tendsto_atTop
  have he : StrictMono (fun k : ℕ => 2*k) := fun i j hij => by dsimp; omega
  have ho : StrictMono (fun k : ℕ => 2*k+1) := fun i j hij => by dsimp; omega
  have hd : Tendsto (fun k => term s (2*k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] using
      (hp.comp ho.tendsto_atTop).sub (hp.comp he.tendsto_atTop)
  obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hd).eventually_lt_const
    (by norm_num : (0:ℝ) < 1)).exists
  rw [spike_norm] at hk
  exact (not_lt_of_ge (Real.one_le_rpow (by exact_mod_cast (base_pos k)) (by linarith))) hk

theorem answer : type_of% @OMA.S_mo_489035.main := by
  refine ⟨pad weight, continuation, ?_, ?_, converges, diverges, holomorphic⟩
  · have hc : cut 0 = 0 := Nat.eq_zero_of_le_zero (cut_le.mpr (Nat.zero_le _))
    norm_num [pad, hc, position, base]
  · simpa only [padded_sum, Function.comp_def] using weight_limit.comp cut_tendsto

end

end OMA.LandauExample

theorem OMA.solution : type_of% @OMA.S_mo_489035.main := OMA.LandauExample.answer

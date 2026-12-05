import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integer quasipolynomial to prime-cyclic convergent-Bertrand reduction for k >= 4

Reduces the prime-cyclic `k`-AP-free bound in `ZMod p` for all `k >= 4`
  `|E| ≤ C * p / (log p * (log log p) ^ 2)`
to integer quasipolynomial bounds `r k N ≤ N * exp (-c * (log log N) ^ A)` (`1 < A`),
split into `k = 4` (`H1`) and `k >= 5` (`H2`), via:
1. Canonical residue lifting `x ↦ x.val + 1 : ZMod p ↪ [1, p]`, which pulls back any
   integer `k`-AP in `[1, p]` to a nontrivial `k`-AP in `ZMod p` (since `0 < d < p`),
   giving `E.card ≤ r k p`.
2. Super-linear asymptotic domination `exp (-c * (log log p) ^ A) ≤ (log p * (log log p) ^ 2)⁻¹`
   for `A > 1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1

open Erdos142 Filter Real

/-- Integer quasipolynomial 4-AP-free extremal density bound. -/
def H1 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r 4 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

/-- Integer quasipolynomial k-AP-free extremal density bound for all `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

/-- Any `k`-AP-free subset of `ZMod p` lifts via `x ↦ x.val + 1` to a `k`-AP-free subset of `[1, p]`. -/
lemma cyclic_card_le_r {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) {E : Finset (ZMod p)}
    (hEfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hScard : S.card = E.card :=
    Finset.card_image_of_injective E fun x y hxy => ZMod.val_injective p (Nat.succ.inj hxy)
  have hSsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt (ZMod.val_lt x)⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    have ha_mem : a ∈ S := by simpa using hmem 0 (by omega)
    have ha1_mem : a + d ∈ S := by simpa using hmem 1 (by omega)
    have ha_bd := Finset.mem_Icc.mp (hSsub ha_mem)
    have ha1_bd := Finset.mem_Icc.mp (hSsub ha1_mem)
    have hdp : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hval
      omega
    refine hEfree ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    obtain ⟨x, hxE, hxeq⟩ := Finset.mem_image.mp (hmem i hi)
    have hx_eq : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
      have hnat : (a - 1) + i * d = x.val := by omega
      have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    rwa [hx_eq]
  rw [← hScard]
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hSsub, hSfree, rfl⟩
  refine ⟨p, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma cyclic_bertrand_of_quasipoly {k : ℕ} (hk : 2 ≤ k)
    (hqp : ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) := by
  obtain ⟨A, c, hA1, hc, hN⟩ := hqp
  refine ⟨1, zero_lt_one, ?_⟩
  have hll_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun x : ℝ => c * x ^ A - 3 * x) atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ (A - 1)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have h1 : Tendsto (fun x : ℝ => c * x ^ (A - 1) - 3) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (hpow.const_mul_atTop hc).atTop_add (tendsto_const_nhds (x := (-3 : ℝ)))
    have h2 : Tendsto (fun x : ℝ => (c * x ^ (A - 1) - 3) * x) atTop atTop := by
      simpa only [id_eq] using h1.atTop_mul_atTop₀ tendsto_id
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxA : x ^ A = x ^ (A - 1) * x := by
      calc
        x ^ A = x ^ ((A - 1) + 1) := by congr 1; ring
        _ = x ^ (A - 1) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
        _ = x ^ (A - 1) * x := by rw [Real.rpow_one]
    rw [hxA]; ring
  filter_upwards [hN, hlog_top.eventually (eventually_gt_atTop (1 : ℝ)),
    hll_top.eventually (eventually_gt_atTop (1 : ℝ)),
    (hdom.comp hll_top).eventually (eventually_gt_atTop (0 : ℝ))] with p hp_r hlog1 hll1 hbig hp_prime E hEfree
  have hcard_le : (E.card : ℝ) ≤ (r k p : ℝ) := by
    exact_mod_cast cyclic_card_le_r hk hp_prime hEfree
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (p : ℝ)) := by linarith
  have hden_pos : 0 < Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2 := by positivity
  have h3x : 3 * Real.log (Real.log (p : ℝ)) < c * Real.log (Real.log (p : ℝ)) ^ A := by
    dsimp only [Function.comp_apply] at hbig
    linarith
  have hll_le_exp : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hden_le_exp : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2 ≤
      Real.exp (3 * Real.log (Real.log (p : ℝ))) := by
    have hexp3 : Real.exp (3 * Real.log (Real.log (p : ℝ))) = Real.log (p : ℝ) ^ 3 := by
      rw [show 3 * Real.log (Real.log (p : ℝ)) = ((3 : ℕ) : ℝ) * Real.log (Real.log (p : ℝ)) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hlog_pos 3)]
    rw [hexp3]
    have hsq : Real.log (Real.log (p : ℝ)) ^ 2 ≤ Real.log (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ hll_pos.le hll_le_exp 2
    nlinarith
  have hexp_inv : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤
      (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2)⁻¹ := by
    have h1 : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2 ≤
        Real.exp (c * Real.log (Real.log (p : ℝ)) ^ A) :=
      hden_le_exp.trans (Real.exp_le_exp.mpr h3x.le)
    rw [show -c * Real.log (Real.log (p : ℝ)) ^ A = -(c * Real.log (Real.log (p : ℝ)) ^ A) by ring,
      Real.exp_neg]
    exact inv_anti₀ hden_pos h1
  calc
    (E.card : ℝ) ≤ (r k p : ℝ) := hcard_le
    _ ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := hp_r
    _ ≤ (p : ℝ) * (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_inv hp_pos.le
    _ = 1 * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) := by
        rw [one_mul, div_eq_mul_inv]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3.H2 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact cyclic_bertrand_of_quasipoly (by decide) h4
  · exact cyclic_bertrand_of_quasipoly (by omega) (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1

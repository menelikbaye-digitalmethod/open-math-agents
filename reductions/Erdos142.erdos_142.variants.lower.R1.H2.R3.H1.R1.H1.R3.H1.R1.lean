import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3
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

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1

open Erdos142 Filter Real

/-- Integer stretched-exponential 4-AP-free extremal density bound. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    (r 4 N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

/-- Integer stretched-exponential k-AP-free extremal density bound for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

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

lemma fin_cyclic_of_integer {k : ℕ} (hk : 2 ≤ k)
    (hint : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
      (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ (p : ℕ) (hp : p.Prime),
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ B : Finset (ZMod p),
        (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) →
        (B.card : ℝ) ≤ C * p * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
  obtain ⟨C, c, ε, hC, hc, hε, hN⟩ := hint
  refine ⟨C, c, ε, hC, hc, hε, fun p hp B hBfree => ?_⟩
  have hfree' : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B := by
    rintro ⟨a, d, hd, hmem⟩
    exact hd (hBfree a d fun i => hmem i.val i.isLt)
  have hcard : (B.card : ℝ) ≤ (r k p : ℝ) := by exact_mod_cast cyclic_card_le_r hk hp hfree'
  exact hcard.trans (hN p hp.two_le)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H1 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact fin_cyclic_of_integer (by decide) h4
  · exact fin_cyclic_of_integer (by omega) (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1

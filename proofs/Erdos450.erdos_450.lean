import FormalConjectures.ErdosProblems.«450»
import Mathlib

/-!
# Exact window thresholds for integers with a divisor between n and 2n

For fixed `n`, membership in `HasMediumDivisor n` is periodic with period
`P = lcm (Ioo n (2 * n))`. Decomposing window length `L = q * P + r` makes the
excess over `ε * (L + 1)` affine in `q`, yielding a finite maximum of explicit
cutoffs as `OMA.answer`.
-/

section
open Finset

namespace OMA.Window

def period (n : ℕ) : ℕ := (Ioo n (2 * n)).lcm id

lemma period_pos (n : ℕ) : 0 < period n :=
  Nat.pos_of_ne_zero <| lcm_ne_zero_iff.2 fun d hd => by simp only [mem_Ioo, id_eq] at hd ⊢; omega

def block (n x L : ℕ) : ℕ :=
  ((Ioo x (x + L + 1)).filter fun m => ((Ioo n (2 * n)).filter (· ∣ m)).Nonempty).card

lemma local_eq (n x L : ℕ) : Erdos450.localCount n x (L + 1) = block n x L := by
  classical
  unfold Erdos450.localCount block
  congr 1; ext m; simp [Erdos450.HasMediumDivisor, Finset.Nonempty, Nat.add_assoc, and_assoc]

lemma block_periodic (n L : ℕ) : Function.Periodic (fun x => block n x L) (period n) := by
  intro x; dsimp only; unfold block; symm
  refine card_bij (fun m _ => m + period n) (fun m hm => ?_) (fun _ _ _ _ h => by omega) (fun m hm => ?_)
  · rw [mem_filter, mem_Ioo] at hm ⊢
    refine ⟨by omega, hm.2.imp fun d hd => ?_⟩
    rw [mem_filter] at hd ⊢
    exact ⟨hd.1, dvd_add hd.2 (dvd_lcm (f := id) hd.1)⟩
  · rw [mem_filter, mem_Ioo] at hm
    refine ⟨m - period n, ?_, by omega⟩
    rw [mem_filter, mem_Ioo]
    refine ⟨by omega, hm.2.imp fun d hd => ?_⟩
    rw [mem_filter] at hd ⊢
    refine ⟨hd.1, (Nat.dvd_add_iff_left (dvd_lcm (f := id) hd.1)).2 ?_⟩
    change d ∣ m - period n + period n
    rw [Nat.sub_add_cancel (by omega)]
    exact hd.2

lemma block_add (n x a b : ℕ) : block n x (a + b) = block n x a + block n (x + a) b := by
  unfold block
  rw [← card_union_of_disjoint, ← filter_union]
  · congr 2; ext m; simp only [mem_union, mem_Ioo]; omega
  · exact disjoint_left.2 fun m h1 h2 => by rw [mem_filter, mem_Ioo] at h1 h2; omega

lemma block_period_decomp (n x q r : ℕ) :
    block n x (q * period n + r) = q * block n x (period n) + block n x r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hp : block n (x + period n) (q * period n + r) = block n x (q * period n + r) := block_periodic n _ x
    rw [show (q + 1) * period n + r = period n + (q * period n + r) by ring, block_add, hp, ih]
    ring

noncomputable def cutoff (P r : ℕ) (a b : ℝ) : ℕ∞ :=
  if b ≤ 0 ∧ 0 ≤ a then 0
  else if a ≤ 0 then ⊤
  else ↑((⌈b / a⌉₊ - 1) * P + r + 2)

lemma cutoff_spec (P r y : ℕ) (hP : 0 < P) (a b : ℝ) :
    cutoff P r a b ≤ (y : ℕ∞) ↔ ∀ q : ℕ, y ≤ q * P + r + 1 → b ≤ (q : ℝ) * a := by
  by_cases h1 : b ≤ 0 ∧ 0 ≤ a
  · simp only [cutoff, if_pos h1, zero_le, true_iff]
    exact fun q _ => h1.1.trans (mul_nonneg (Nat.cast_nonneg _) h1.2)
  · by_cases h2 : a ≤ 0
    · simp only [cutoff, if_neg h1, if_pos h2, not_le.2 (ENat.natCast_lt_top y), false_iff, not_forall, not_le]
      rcases h2.lt_or_eq with ha | rfl
      · obtain ⟨k, hk⟩ := exists_nat_gt ((-b) / (-a))
        refine ⟨max y k, ?_, ?_⟩
        · have := Nat.le_mul_of_pos_right (max y k) hP; omega
        · have hkq : (k : ℝ) ≤ max y k := by exact_mod_cast le_max_right y k
          linarith [(div_lt_iff₀ (neg_pos.2 ha)).1 (hk.trans_le hkq)]
      · refine ⟨y, by have := Nat.le_mul_of_pos_right y hP; omega, ?_⟩
        have : ¬ b ≤ 0 := fun hb => h1 ⟨hb, le_rfl⟩
        linarith
    · have hap : 0 < a := lt_of_not_ge h2
      have hk : 0 < ⌈b / a⌉₊ := Nat.ceil_pos.2 (div_pos (lt_of_not_ge fun hb => h1 ⟨hb, hap.le⟩) hap)
      have hg (q : ℕ) : ⌈b / a⌉₊ ≤ q ↔ b ≤ (q : ℝ) * a := by rw [Nat.ceil_le, div_le_iff₀ hap]
      simp only [cutoff, if_neg h1, if_neg h2, ENat.natCast_le_natCast]
      refine ⟨fun hy q hq => (hg q).1 (by
          by_contra! hs
          have := Nat.mul_le_mul_right P (show q ≤ ⌈b / a⌉₊ - 1 by omega)
          omega),
        fun h => by
          by_contra! hs
          have := (hg (⌈b / a⌉₊ - 1)).2 (h _ (by omega))
          omega⟩

lemma block_ineq (ε : ℝ) (n x q r : ℕ) :
    (block n x (q * period n + r) : ℝ) ≤ ε * (q * period n + r + 1 : ℕ) ↔
      (block n x r : ℝ) - ε * ((r : ℝ) + 1) ≤ (q : ℝ) * (ε * period n - block n x (period n)) := by
  rw [block_period_decomp]; push_cast; constructor <;> intro h <;> nlinarith

end OMA.Window

noncomputable def OMA.answer (ε : ℝ) (n : ℕ) : ℕ∞ :=
  let P := OMA.Window.period n
  univ.sup fun x : Fin P => univ.sup fun r : Fin P =>
    OMA.Window.cutoff P r (ε * P - OMA.Window.block n x P)
      (OMA.Window.block n x r - ε * ((r : ℝ) + 1))

open OMA.Window in
lemma OMA.answer_spec (ε : ℝ) (n y : ℕ) :
    OMA.answer ε n ≤ (y : ℕ∞) ↔ ∀ z ≥ y, Erdos450.UniformlySparse ε n z := by
  simp only [OMA.answer, Finset.sup_le_iff, mem_univ, forall_const, cutoff_spec _ _ _ (period_pos n)]
  refine ⟨fun h z hz x => ?_, fun h x r q hy => (block_ineq ε n x q r).1 (by simpa [local_eq] using h _ hy x)⟩
  cases z with
  | zero => simp [Erdos450.localCount]
  | succ L =>
    let P := period n
    let x' : Fin P := ⟨x % P, Nat.mod_lt _ (period_pos n)⟩
    let r : Fin P := ⟨L % P, Nat.mod_lt _ (period_pos n)⟩
    have hL : L / P * P + (r : ℕ) = L := by simpa [r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div L P
    have hb := (block_ineq ε n x' (L / P) r).2 (h x' r (L / P) (by change y ≤ L / P * P + (r : ℕ) + 1; omega))
    rw [show L / P * period n + (r : ℕ) = L from hL, (block_periodic n L).map_mod_nat x] at hb
    simpa [Nat.succ_eq_add_one, local_eq] using hb

theorem OMA.solution : Erdos450.erdos_450.answer = OMA.answer →
    type_of% @Erdos450.erdos_450 := by
  intro ha ε _ n
  rw [ha, Erdos450.windowThreshold]
  refine le_antisymm ?_ (le_iInf fun y => (OMA.answer_spec ε n y.1).2 y.2)
  generalize h : OMA.answer ε n = K
  cases K with
  | top => exact le_top
  | coe y => exact iInf_le_of_le ⟨y, (OMA.answer_spec ε n y).1 h.le⟩ le_rfl

end

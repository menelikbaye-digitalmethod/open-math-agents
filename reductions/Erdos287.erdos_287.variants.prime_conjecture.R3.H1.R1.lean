import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
Fifth-root roughness for the companion (p+1)/2. A lower sieve weight is supported
on reduced residue classes. The second input is the prime-counting Bombieri–Vinogradov
theorem already proved through the Elliott–Halberstam reductions in this registry.
The residue-class formulation lets the sieve use moduli 4d for its parity condition.
The ZMod endpoint comparison adapts geek312’s work in PR 131156.
-/

open Filter Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1

/-- A lower linear sieve on integers, with mass measured by the totient model. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let D := Icc 1 ⌊(N:ℝ)^(999/2000:ℝ)⌋₊
    let P := (Ioc N (2*N)).filter Nat.Prime
    ∃ (w : ℕ → ℝ) (a : ℕ → ℕ),
    (∀ k ∈ D, |w k| ≤ 1 ∧ (a k).Coprime k) ∧
    (∀ n ∈ Ioc N (2*N),
      (∑ k ∈ D, if Nat.ModEq k n (a k) then w k else 0) ≤
        if N < ((n+1)/2).minFac ^ 5 then (1:ℝ) else 0) ∧
    (101:ℝ)/100*N/(Real.log N)^2 ≤
      ∑ k ∈ D, w k * (P.card : ℝ) / k.totient

/-- Prime-counting Bombieri–Vinogradov with the global prime count as center. -/
def H2 : Prop :=
  ∀ θ : ℝ, θ < 1/2 → ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
    ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, (⨆ u : (ZMod d)ˣ, |(((range (x+1)).filter (fun p : ℕ =>
          p.Prime ∧ (p : ZMod d) = (u : ZMod d))).card : ℝ) -
          (x.primeCounting : ℝ)/(d.totient : ℝ)|)
      ≤ C*x/(Real.log x)^A

lemma err_le_max (x k a : ℕ) (hk : 0 < k) (ha : a.Coprime k) :
    |(((x.primesLE).filter (fun p => Nat.ModEq k p a)).card : ℝ) - (x.primeCounting:ℝ)/k.totient| ≤
    ⨆ u : (ZMod k)ˣ, |(((range (x+1)).filter (fun p : ℕ =>
    p.Prime ∧ (p : ZMod k) = (u : ZMod k))).card : ℝ) - (x.primeCounting:ℝ)/k.totient| := by
  let : NeZero k := ⟨hk.ne'⟩
  let u := ZMod.unitOfCoprime a ha
  have hu : (u : ZMod k) = (a : ZMod k) := by simp [u]
  have hs : (range (x+1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod k) = (u : ZMod k)) =
      x.primesLE.filter (fun p => Nat.ModEq k p a) := by
    ext p
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, Nat.mem_primesLE, hu,
      ZMod.natCast_eq_natCast_iff]
    tauto
  apply le_ciSup_of_le (Finite.bddAbove_range _) u
  rw [hs]

lemma sum_errors (bv : H2) :
    let err := fun (x k a : ℕ) =>
      |(((x.primesLE).filter (fun p => Nat.ModEq k p a)).card : ℝ) - (x.primeCounting:ℝ)/k.totient|
    ∀ᶠ N : ℕ in atTop,
      let D := Icc 1 ⌊(N:ℝ)^(999/2000:ℝ)⌋₊
      ∀ a : ℕ → ℕ, (∀ k ∈ D, (a k).Coprime k) →
      (∑ k ∈ D, (err (2*N) k (a k) + err N k (a k))) ≤
        (1:ℝ)/100*N/(Real.log N)^2 := by
  let moduli := fun N : ℕ => Icc 1 ⌊(N:ℝ)^(999/2000:ℝ)⌋₊
  let err := fun (x k a : ℕ) =>
    |(((x.primesLE).filter (fun p => Nat.ModEq k p a)).card : ℝ) - (x.primeCounting:ℝ)/k.totient|
  let maxErr := fun (x k : ℕ) =>
    ⨆ u : (ZMod k)ˣ, |(((range (x+1)).filter (fun p : ℕ =>
    p.Prime ∧ (p : ZMod k) = (u : ZMod k))).card : ℝ) - (x.primeCounting:ℝ)/k.totient|
  obtain ⟨C,hC,hbv⟩ := bv (999/2000) (by norm_num) 3 (by norm_num)
  filter_upwards [eventually_ge_atTop (max 3 ⌈Real.exp (400*C)⌉₊ : ℕ)] with N hN
  dsimp only
  intro a ha
  have h3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hex : Real.exp (400*C) ≤ N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hlarge : 400*C ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos _) hex
  have endpoint (x : ℕ) (hx : N ≤ x) (h2 : x ≤ 2*N) :
      ∑ k ∈ moduli N, err x k (a k) ≤ (1:ℝ)/200*N/(Real.log N)^2 := by
    have hs : moduli N ⊆ Icc 1 ⌊(x:ℝ)^(999/2000:ℝ)⌋₊ := by
      intro k hk
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨hk1,hk2.trans (Nat.floor_mono
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx) (by norm_num)))⟩
    have hxlog : Real.log N ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (show 0<N by omega)) (by exact_mod_cast hx)
    calc
      _ ≤ ∑ k ∈ moduli N, maxErr x k :=
        sum_le_sum fun k hk => err_le_max x k _ (mem_Icc.mp (hs hk)).1 (ha k hk)
      _ ≤ ∑ k ∈ Icc 1 ⌊(x:ℝ)^(999/2000:ℝ)⌋₊, maxErr x k := by
        apply sum_le_sum_of_subset_of_nonneg hs
        intro k hk _
        exact (abs_nonneg _).trans (err_le_max x k 1 (mem_Icc.mp hk).1 (by simp))
      _ ≤ C*x/(Real.log x)^3 := by
        simpa only [maxErr, Real.rpow_ofNat] using hbv x (by omega)
      _ ≤ (2*C)*N/(Real.log N)^3 := by
        apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hlog.le hxlog 3)
        have hcast : (x:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast h2
        nlinarith [mul_le_mul_of_nonneg_left hcast hC.le]
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hmul := mul_le_mul_of_nonneg_right hlarge
          (show 0 ≤ (N:ℝ) * (Real.log N)^2 by positivity)
        linarith only [hmul]
  rw [sum_add_distrib]
  exact (add_le_add (endpoint (2*N) (by omega) le_rfl) (endpoint N le_rfl (by omega))).trans_eq (by ring)

lemma band_error (N k a : ℕ) :
    let band := fun M : ℕ => (Ioc M (2*M)).filter Nat.Prime
    let err := fun (x k a : ℕ) =>
      |(((x.primesLE).filter (fun p => Nat.ModEq k p a)).card : ℝ) - (x.primeCounting:ℝ)/k.totient|
    |(((band N).filter (fun p => Nat.ModEq k p a)).card : ℝ) -
      ((band N).card : ℝ)/k.totient| ≤ err (2*N) k a + err N k a := by
  let band := fun M : ℕ => (Ioc M (2*M)).filter Nat.Prime
  let err := fun (x k a : ℕ) =>
    |(((x.primesLE).filter (fun p => Nat.ModEq k p a)).card : ℝ) - (x.primeCounting:ℝ)/k.totient|
  let L := N.primesLE
  let P := band N
  let t := fun p => Nat.ModEq k p a
  change |((P.filter t).card:ℝ) - (P.card:ℝ)/k.totient| ≤ err (2*N) k a + err N k a
  have hU : (2*N).primesLE = L ∪ P := by
    ext p
    simp only [L, P, band, mem_union, mem_filter, mem_Ioc, Nat.mem_primesLE]
    constructor
    · intro h
      by_cases hp : p ≤ N
      · exact Or.inl ⟨hp,h.2⟩
      · exact Or.inr ⟨⟨by omega,h.1⟩,h.2⟩
    · rintro (⟨hl,hp⟩ | ⟨⟨_,hu⟩,hp⟩)
      · exact ⟨by omega,hp⟩
      · exact ⟨hu,hp⟩
  have hd : Disjoint L P := by
    rw [Finset.disjoint_left]
    intro p hl hp
    exact (mem_Ioc.mp (mem_filter.mp hp).1).1.not_ge (Nat.mem_primesLE.mp hl).1
  have hd' := hd.mono (filter_subset t L) (filter_subset t P)
  unfold err
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, hU,
    filter_union, card_union_of_disjoint hd', card_union_of_disjoint hd]
  change |((P.filter t).card:ℝ) - (P.card:ℝ)/k.totient| ≤ _
  push_cast
  convert abs_sub ((((L.filter t).card:ℝ) + (P.filter t).card) -
    ((L.card:ℝ) + P.card)/k.totient) (((L.filter t).card:ℝ) - (L.card:ℝ)/k.totient) using 1
  congr 1
  ring

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H1 := by
  intro hw hbv
  let band := fun M : ℕ => (Ioc M (2*M)).filter Nat.Prime
  let moduli := fun M : ℕ => Icc 1 ⌊(M:ℝ)^(999/2000:ℝ)⌋₊
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H1
  filter_upwards [hw, sum_errors hbv] with N hweights herr
  obtain ⟨w,a,hcoef,hminor,hmass⟩ := hweights
  let P := band N
  let keep := fun p : ℕ => N < ((p+1)/2).minFac^5
  let A := fun k => ((P.filter (fun p => Nat.ModEq k p (a k))).card:ℝ)
  let g := fun k : ℕ => (P.card:ℝ)/k.totient
  have hcount : ∑ k ∈ moduli N, w k * A k ≤ ((P.filter keep).card : ℝ) := by
    calc
      _ = ∑ k ∈ moduli N, ∑ p ∈ P, if Nat.ModEq k p (a k) then w k else 0 := by
        apply sum_congr rfl
        intro k _
        rw [← sum_filter]
        simp [A, mul_comm]
      _ = ∑ p ∈ P, ∑ k ∈ moduli N, if Nat.ModEq k p (a k) then w k else 0 := sum_comm
      _ ≤ ∑ p ∈ P, if keep p then (1:ℝ) else 0 :=
        sum_le_sum fun p hp => hminor p (mem_filter.mp hp).1
      _ = _ := by rw [← sum_filter]; simp
  have hmodel : ∑ k ∈ moduli N, w k * g k - ∑ k ∈ moduli N, |A k-g k| ≤
      ∑ k ∈ moduli N, w k * A k := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro k hk
    have h := mul_le_mul_of_nonneg_right (hcoef k hk).1 (abs_nonneg (A k-g k))
    rw [← abs_mul, one_mul] at h
    linarith only [h, neg_abs_le (w k*(A k-g k))]
  have hsum : ∑ k ∈ moduli N, |A k-g k| ≤ (1:ℝ)/100*N/(Real.log N)^2 :=
    (sum_le_sum fun k _ => band_error N k (a k)).trans (herr a fun k hk => (hcoef k hk).2)
  have hmass' : (101:ℝ)/100*N/(Real.log N)^2 ≤ ∑ k ∈ moduli N, w k * g k := by
    simpa only [g, P, mul_div_assoc] using hmass
  have hsub : P.filter keep ⊆ (((Icc N (2*N)).filter Nat.Prime).filter keep) := by
    intro p hp
    obtain ⟨hP,hk⟩ := mem_filter.mp hp
    obtain ⟨hI,hprime⟩ := mem_filter.mp hP
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo.le,hhi⟩,hprime⟩,hk⟩
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hsub))
  calc
    _ = (101:ℝ)/100*N/(Real.log N)^2 - (1:ℝ)/100*N/(Real.log N)^2 := by ring
    _ ≤ _ := (sub_le_sub hmass' hsum).trans (hmodel.trans hcount)

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1

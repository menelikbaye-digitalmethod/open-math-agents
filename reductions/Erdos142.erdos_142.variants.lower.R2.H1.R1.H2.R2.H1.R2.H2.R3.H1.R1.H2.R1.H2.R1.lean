import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1
import Mathlib

/-! Starting from @itsrainingmani's reflection-energy reduction #66692, construct a
    cyclic template from a thickened Behrend set and pull it back by affine maps.
    For b = floor(N/|A|)+1 the argument pays for up to |A| b^floor(log(b)/64)
    increasing 3-term progressions, without a 4-AP-free assumption in that range.

    A second argument colors consecutive blocks cyclically in each occupied factor-two
    difference band. Its largest common color has zero synchronized progressions.

    Behrend's density estimate is supplied by mathlib. For the related technique of
    selecting progression-sparse subsets of arbitrary sets see K. O'Bryant,
    “Thick subsets that do not contain arithmetic progressions”, arXiv:0912.1494.
    The criterion below concerns the synchronized counts and mixed energy of #66692. -/
-- Credit: @CodeWhale44
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1
open Finset Real
open scoped BigOperators Classical

/-- A thickened, progression-free template of size |B| yields an auxiliary
    set for the mixed cubic energy whenever its scale pays for the 3-AP count. -/
def H1 : Prop :=
  ∀ {N q K : ℕ} {A B : Finset ℕ}, 0 < N → A.Nonempty → A ⊆ Icc 1 N →
    0 < q → B.Nonempty → B ⊆ Icc 0 q → ThreeAPFree (B : Set ℕ) →
    (∑ d ∈ Icc 1 N, ((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card)) ≤ A.card*q → 8192*A.card*q^2 < K*N*B.card^2 →
    ∃ D ⊆ Icc 1 N, D.Nonempty ∧
      A.card^3*(A.card*D.card + (∑ d ∈ Icc 1 N, ((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card) * ((D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card))) ≤ K*N*(∑ t ∈ Icc 2 (2*N), ((A.filter fun a => ∃ y ∈ D, a+y=t).card)^3)

/-- If all differences of increasing progressions lie in a few factor-two
    bands, a large auxiliary set avoids every one of those differences. -/
def H2 : Prop :=
  ∀ {N k : ℕ} {A : Finset ℕ}, 0<N → A ⊆ Icc 1 N → ∀ v : Fin k → ℕ,
    (∀ i, 0<v i) →
    (∀ d ∈ Icc 1 N, 0<((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card) → ∃ i, v i ≤ d ∧ d ≤ 2*v i) →
    A.card*(3^k)^2 ≤ 9*N →
    ∃ D ⊆ Icc 1 N, D.Nonempty ∧
      A.card^3*(A.card*D.card+(∑ d ∈ Icc 1 N, ((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card) * ((D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card))) ≤ 36*N*(∑ t ∈ Icc 2 (2*N), ((A.filter fun a => ∃ y ∈ D, a+y=t).card)^3)

/-- Large progression count spread across many multiplicative bands under the original hypotheses. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let F (D : Finset ℕ) (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
    let E (D : Finset ℕ) := ∑ t ∈ Icc 2 (2*N), (F D t).card^3
    let Q (U : Finset ℕ) (d : ℕ) := (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card
    let R (D : Finset ℕ) := ∑ d ∈ Icc 1 N, Q A d * Q D d
    N*E A < A.card^5 →
    let b := N / A.card + 1
    let J := ⌊Real.log (b : ℝ) / 64⌋₊
    A.card*b^J < ∑ d ∈ Icc 1 N, Q A d →
    ¬ (∃ (k : ℕ) (v : Fin k → ℕ), (∀ i, 0<v i) ∧
      (∀ d ∈ Icc 1 N, 0<Q A d → ∃ i, v i ≤ d ∧ d ≤ 2*v i) ∧
      A.card*(3^k)^2 ≤ 9*N) →
    ∃ D ⊆ Icc 1 N, D.Nonempty ∧
      A.card^3*(A.card*D.card + R D) ≤ K*N*E D

theorem roth_at_moving_scale (b J : ℕ) (hb : 0 < b) (hj : 64*(J : ℝ) ≤ log (b : ℝ)) :
    (b^J)^2 ≤ (rothNumberNat (b^J))^2 * b := by
  let q := b^J
  let t := log (b : ℝ)
  let s := √((J : ℝ)*t)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ht : 0 ≤ t := Real.log_nonneg hb1
  have hJ : (0 : ℝ) ≤ J := by positivity
  have hs : s = √(log (q : ℝ)) := by simp [s,t,q,Real.log_pow]
  have hroot : 8*s ≤ t := by
    have hm := mul_le_mul_of_nonneg_right hj ht
    change 64*(J : ℝ)*t ≤ t*t at hm
    have sqr : s^2 = (J : ℝ)*t := Real.sq_sqrt (mul_nonneg hJ ht)
    by_contra! hbad
    have hsq := mul_self_lt_mul_self ht hbad
    nlinarith only [hsq, sqr, hm]
  have hlarge : (q : ℝ) ≤ (rothNumberNat q : ℝ) * exp (4*s) := by
    apply (div_le_iff₀ (exp_pos _)).mp
    rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul, hs]
    exact Behrend.roth_lower_bound
  have hbound : (q : ℝ)^2 ≤ (rothNumberNat q : ℝ)^2*b := by
    calc
      _ ≤ ((rothNumberNat q : ℝ)*exp (4*s))^2 := by gcongr
      _ = (rothNumberNat q : ℝ)^2*exp (8*s) := by rw [mul_pow, sq (exp _), ← Real.exp_add]; ring_nf
      _ ≤ (rothNumberNat q : ℝ)^2*exp t := by gcongr
      _ = _ := by simp [t, Real.exp_log hb0]
  exact_mod_cast hbound

/-- Absolute-constant version with the exponent increasing as the density falls. -/
theorem quasipolynomial_counts (htemplate : H1) {N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (ha : A.Nonempty) :
    let b := N/A.card+1
    let J := ⌊log (b : ℝ)/64⌋₊
    (∑ d ∈ Icc 1 N, ((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card)) ≤ A.card*b^J →
      ∃ D ⊆ Icc 1 N, D.Nonempty ∧
        A.card^3*(A.card*D.card + (∑ d ∈ Icc 1 N, ((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card) * ((D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card))) ≤ 16385*N*(∑ t ∈ Icc 2 (2*N), ((A.filter fun a => ∃ y ∈ D, a+y=t).card)^3) := by
  intro b J hP
  have hb : 0 < b := Nat.succ_pos _
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hJ : 64*(J : ℝ) ≤ log (b : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ log (b : ℝ)/64 by positivity [Real.log_nonneg hb1])
    change (J : ℝ) ≤ log (b : ℝ)/64 at hf
    linarith
  have hq := pow_pos hb J
  obtain ⟨B,hBin,hsize,hfree⟩ := rothNumberNat_spec (b^J)
  have hB : B ⊆ Icc 0 (b^J) := fun x hx => mem_Icc.mpr ⟨by omega,(mem_range.mp (hBin hx)).le⟩
  have hx := roth_at_moving_scale b J hb hJ
  rw [← hsize] at hx
  have hBn : B.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hh := Nat.eq_zero_of_le_zero hz
    simp [hh] at hx
  apply htemplate hN ha hA hq hBn hB hfree hP
  have hab : A.card*b ≤ 2*N := by
    have han : A.card ≤ N := by simpa using card_le_card hA
    have hm := Nat.div_mul_le_self N A.card
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm A.card]
    omega
  calc
    _ ≤ 8192*A.card*(B.card^2*b) := Nat.mul_le_mul_left _ hx
    _ = 8192*(A.card*b)*B.card^2 := by ring
    _ ≤ 8192*(2*N)*B.card^2 := by gcongr
    _ = 16384*(N*B.card^2) := by ring
    _ < 16385*(N*B.card^2) := Nat.mul_lt_mul_of_pos_right (by decide) (by have := card_pos.mpr hBn; positivity)
    _ = _ := by ring


theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro htemplate hscales hhigh
  obtain ⟨K,hK⟩ := hhigh
  refine ⟨max 16385 K, ?_⟩
  intro N A hN hA hfour hloc hc hprogress hsum hcube hroth hbehrend
  change N*(∑ t ∈ Icc 2 (2*N), ((A.filter fun a => ∃ y ∈ A, a+y=t).card)^3) < A.card^5 → ∃ D ⊆ Icc 1 N, D.Nonempty ∧
    A.card^3*(A.card*D.card+(∑ d ∈ Icc 1 N, ((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card) * ((D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card))) ≤ max 16385 K*N*(∑ t ∈ Icc 2 (2*N), ((A.filter fun a => ∃ y ∈ D, a+y=t).card)^3)
  intro he
  have ha : A.Nonempty := by
    by_contra! h
    simp [h] at hc
  let b := N / A.card + 1
  let J := ⌊Real.log (b : ℝ) / 64⌋₊
  by_cases h : (∑ d ∈ Icc 1 N, ((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card)) ≤ A.card*b^J
  · obtain ⟨D,hD,hn,hD'⟩ := quasipolynomial_counts htemplate hN hA ha h
    refine ⟨D,hD,hn,hD'.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · by_cases hcover : ∃ (k : ℕ) (v : Fin k → ℕ), (∀ i, 0<v i) ∧
      (∀ d ∈ Icc 1 N, 0<((A.filter fun x => x+d ∈ A ∧ x+2*d ∈ A).card) → ∃ i, v i ≤ d ∧ d ≤ 2*v i) ∧
      A.card*(3^k)^2 ≤ 9*N
    · obtain ⟨k,v,hv,hcover,hbudget⟩ := hcover
      obtain ⟨D,hD,hn,he'⟩ := hscales hN hA v hv hcover hbudget
      refine ⟨D,hD,hn,he'.trans ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (le_trans (by decide : 36 ≤ 16385) (le_max_left _ _)))
    · obtain ⟨D,hD,hn,he'⟩ :=
        hK N A hN hA hfour hloc hc hprogress hsum hcube hroth hbehrend he (lt_of_not_ge h) hcover
      refine ⟨D,hD,hn,he'.trans ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1

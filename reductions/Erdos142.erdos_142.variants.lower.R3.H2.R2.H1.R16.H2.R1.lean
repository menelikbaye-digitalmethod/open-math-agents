import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Coarse-block compression, Gowers U^3 Parseval extraction, and BSG reduction for quasi-4-APs

We reduce `R16.H2` (super-polylogarithmic saving for subsets of `[1, N]` avoiding 4-term
quasi-progressions of diameter `⌊log N⌋`) to four hypotheses on `ZMod p`:

- `H1`: Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod p` (`5 ≤ p`).
- `H2`: Gowers Cauchy–Schwarz additive-quadruple energy of the derivative spectrum graph.
- `H3`: Balog–Szemerédi–Gowers (BSG) small-doubling subset extraction in `ZMod p × ZMod p`.
- `H4`: Super-polylogarithmic 4-AP existence from a large derivative-spectrum graph of small
  doubling.

In `main` we prove:
1. Coarse-block compression (`b = ⌊log N⌋ / 2 + 1`, `M = (N - 1) / b + 1`): every block fiber has
   at most 3 elements (`|S| ≤ 3 |T|`), and the block quotient `T ⊆ [1, M]` is 4-AP-free.
2. Bertrand prime-cyclic wraparound-free embedding (`2 M < p ≤ 4 M`): `E ⊆ ZMod p` has `|E| = |T|`
   and is 4-AP-free in `ZMod p`.
3. Gowers `U^3` Parseval derivative-spectrum extraction on `ZMod p` via discrete Fourier analysis.
4. Popular-set filtering and BSG graph projection wiring `H1`–`H4` into a prime-cyclic bound.
5. Asymptotic assembly lifting the prime-cyclic bound back to `[1, N]`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16_H2_R1

open Erdos142 Filter Real Finset
open scoped BigOperators

/-- Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod p` (`5 ≤ p`). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    5 ≤ p →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Gowers Cauchy–Schwarz additive-quadruple energy of the derivative-spectrum graph on `S`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p)
    (S : Finset (ZMod p)) (θ : ℝ),
    (∀ x, |f x| ≤ 1) → 0 < θ →
    θ * (p : ℝ) ^ 3 ≤
      ∑ h ∈ S,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
    let G := S.image (fun h => (h, ξ h))
    θ ^ 4 * (p : ℝ) ^ 3 ≤
      ((((G ×ˢ (G ×ˢ (G ×ˢ G))).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card : ℕ) : ℝ)

/-- Balog–Szemerédi–Gowers theorem in `ZMod p × ZMod p`: high additive energy yields a large
subset of small doubling. -/
def H3 : Prop :=
  ∃ (c C : ℝ) (K : ℕ), 0 < c ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p × ZMod p)) (η : ℝ),
      0 < η →
      η * (A.card : ℝ) ^ 3 ≤
        ((((A ×ˢ (A ×ˢ (A ×ˢ A))).filter
          (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card : ℕ) : ℝ) →
      ∃ A' : Finset (ZMod p × ZMod p), A' ⊆ A ∧
        c * η ^ K * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
        (((A' ×ˢ A').image (fun q => q.1 + q.2)).card : ℝ) ≤
          C * (η⁻¹) ^ K * (A'.card : ℝ)

/-- Super-polylogarithmic 4-AP existence from a large derivative-spectrum graph of small doubling. -/
def H4 : Prop :=
  ∀ (c₁ C₁ : ℝ) (K₁ : ℕ), 0 < c₁ → 0 < C₁ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∀ E : Finset (ZMod p),
        let α : ℝ := (E.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ (ξ : ZMod p → ZMod p) (H : Finset (ZMod p)),
          let G := H.image (fun h => (h, ξ h))
          c₁ * α ^ K₁ * (p : ℝ) ≤ (H.card : ℝ) ∧
          (((G ×ˢ G).image (fun q => q.1 + q.2)).card : ℝ) ≤
            C₁ * (α⁻¹) ^ K₁ * (H.card : ℝ) ∧
          ∀ h ∈ H,
            (1 / 2 : ℝ) * (α ^ 4 / 8) ^ 8 * (p : ℝ) ^ 2 ≤
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

/- ### Block 1: Coarse-block compression -/

lemma fiber_card_le_three {S : Finset ℕ} {L b q : ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ x)
    (hb1 : 1 ≤ b) (hbL : b ≤ L + 1)
    (hfree : ¬ ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < 4, x i ∈ S) ∧
      ∀ i, i + 1 < 4 → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + L) :
    (S.filter (fun x => (x - 1) / b = q)).card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  set F := S.filter (fun x => (x - 1) / b = q) with hFdef
  have h4 : 4 ≤ F.card := hgt
  let e : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  let x : ℕ → ℕ := fun i => if h : i < 4 then e ⟨i, by omega⟩ else 0
  have hxF : ∀ i < 4, x i ∈ F := by
    intro i hi
    simp only [x, hi, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem F rfl ⟨i, by omega⟩
  have hxS : ∀ i < 4, x i ∈ S := fun i hi => (Finset.mem_filter.mp (hxF i hi)).1
  have hxq : ∀ i < 4, (x i - 1) / b = q := fun i hi => (Finset.mem_filter.mp (hxF i hi)).2
  have hxbounds : ∀ i < 4, q * b + 1 ≤ x i ∧ x i ≤ q * b + b := by
    intro i hi
    have h1 : 1 ≤ x i := hpos (x i) (hxS i hi)
    have hdiv : (x i - 1) / b = q := hxq i hi
    have hmod : (x i - 1) % b < b := Nat.mod_lt _ (by omega)
    have hdm : b * ((x i - 1) / b) + (x i - 1) % b = x i - 1 := Nat.div_add_mod (x i - 1) b
    rw [hdiv, mul_comm] at hdm
    omega
  apply hfree
  refine ⟨x, 1, by omega, hxS, ?_⟩
  intro i hi
  have hlt : x i < x (i + 1) := by
    simp only [x, show i < 4 by omega, show i + 1 < 4 by omega, ↓reduceDIte]
    exact e.strictMono (by simp [Fin.lt_def])
  have hbi := hxbounds i (by omega)
  have hbi1 := hxbounds (i + 1) (by omega)
  omega

lemma card_le_three_mul_block_image {S : Finset ℕ} {L b : ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ x)
    (hb1 : 1 ≤ b) (hbL : b ≤ L + 1)
    (hfree : ¬ ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < 4, x i ∈ S) ∧
      ∀ i, i + 1 < 4 → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + L) :
    S.card ≤ 3 * (S.image (fun x => (x - 1) / b + 1)).card := by
  have hfib : ∀ y ∈ S.image (fun x => (x - 1) / b + 1),
      (S.filter (fun x => (x - 1) / b + 1 = y)).card ≤ 3 := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    have hfilt : S.filter (fun x => (x - 1) / b + 1 = (x₀ - 1) / b + 1) =
        S.filter (fun x => (x - 1) / b = (x₀ - 1) / b) := by
      ext x; simp
    rw [hfilt]
    exact fiber_card_le_three hpos hb1 hbL hfree
  calc S.card
      = ∑ y ∈ S.image (fun x => (x - 1) / b + 1),
          (S.filter (fun x => (x - 1) / b + 1 = y)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x - 1) / b + 1)
          (fun x hx => Finset.mem_image_of_mem (fun x => (x - 1) / b + 1) hx)]
    _ ≤ ∑ _y ∈ S.image (fun x => (x - 1) / b + 1), 3 := Finset.sum_le_sum hfib
    _ = 3 * (S.image (fun x => (x - 1) / b + 1)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma block_image_apFree4 {S : Finset ℕ} {L b : ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ x)
    (hb1 : 1 ≤ b) (h2bL : 2 * b ≤ L + 2)
    (hfree : ¬ ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < 4, x i ∈ S) ∧
      ∀ i, i + 1 < 4 → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + L) :
    ¬ ∃ a k : ℕ, 0 < k ∧ ∀ i < 4, a + i * k ∈ S.image (fun x => (x - 1) / b + 1) := by
  rintro ⟨a, k, hk, hap⟩
  have hmem : ∀ i < 4, ∃ x ∈ S, (x - 1) / b + 1 = a + i * k := by
    intro i hi
    exact Finset.mem_image.mp (hap i hi)
  choose x hx using fun i : Fin 4 => hmem i.1 i.2
  let y : ℕ → ℕ := fun i => if h : i < 4 then x ⟨i, h⟩ else 0
  have hyS : ∀ i < 4, y i ∈ S := fun i hi => by
    simp only [y, hi, ↓reduceDIte]
    exact (hx ⟨i, hi⟩).1
  have hyq : ∀ i < 4, (y i - 1) / b + 1 = a + i * k := fun i hi => by
    simp only [y, hi, ↓reduceDIte]
    exact (hx ⟨i, hi⟩).2
  have ha1 : 1 ≤ a := by
    have h0 := hyq 0 (by omega)
    simp only [zero_mul, add_zero] at h0
    rw [← h0]
    exact Nat.le_add_left 1 _
  have hybounds : ∀ i < 4, (a - 1 + i * k) * b + 1 ≤ y i ∧ y i ≤ (a - 1 + i * k) * b + b := by
    intro i hi
    have h1 : 1 ≤ y i := hpos (y i) (hyS i hi)
    have hdiv : (y i - 1) / b = a - 1 + i * k := by
      have := hyq i hi
      omega
    have hmod : (y i - 1) % b < b := Nat.mod_lt _ (by omega)
    have hdm : b * ((y i - 1) / b) + (y i - 1) % b = y i - 1 := Nat.div_add_mod (y i - 1) b
    rw [hdiv, mul_comm] at hdm
    omega
  apply hfree
  refine ⟨y, (k - 1) * b + 1, by omega, hyS, ?_⟩
  intro i hi
  have hbi := hybounds i (by omega)
  have hbi1 := hybounds (i + 1) (by omega)
  have hstep : (a - 1 + (i + 1) * k) * b = (a - 1 + i * k) * b + k * b := by ring
  have hkstep : k * b = (k - 1) * b + b := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.add_mul]
  rw [hstep, hkstep] at hbi1
  constructor <;> omega

/- ### Block 2: Bertrand prime-cyclic wraparound-free embedding -/

lemma cyclic_embed_card {T : Finset ℕ} {M p : ℕ} [Fact p.Prime]
    (hTsub : T ⊆ Finset.Icc 1 M) (hMp : M < p) :
    (T.image (fun x : ℕ => (x : ZMod p))).card = T.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxM : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hTsub hx)).2 hMp
  have hyM : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hTsub hy)).2 hMp
  have hmod : x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
  rwa [Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hyM] at hmod

lemma cyclic_embed_4ap_free {T : Finset ℕ} {M p : ℕ} [Fact p.Prime]
    (hTsub : T ⊆ Finset.Icc 1 M) (h2Mp : 2 * M < p)
    (hTfree : ¬ ∃ a k : ℕ, 0 < k ∧ ∀ i < 4, a + i * k ∈ T) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
      a + (i : ZMod p) * d ∈ T.image (fun x : ℕ => (x : ZMod p)) := by
  rintro ⟨a, d, hd, hap⟩
  have hmem : ∀ i : ℕ, i < 4 → ∃ x ∈ T, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    exact Finset.mem_image.mp (hap i hi)
  obtain ⟨x₀, hx₀T, hx₀⟩ := hmem 0 (by omega)
  obtain ⟨x₁, hx₁T, hx₁⟩ := hmem 1 (by omega)
  obtain ⟨x₂, hx₂T, hx₂⟩ := hmem 2 (by omega)
  obtain ⟨x₃, hx₃T, hx₃⟩ := hmem 3 (by omega)
  have hx₀M : x₀ ≤ M := (Finset.mem_Icc.mp (hTsub hx₀T)).2
  have hx₁M : x₁ ≤ M := (Finset.mem_Icc.mp (hTsub hx₁T)).2
  have hx₂M : x₂ ≤ M := (Finset.mem_Icc.mp (hTsub hx₂T)).2
  have hx₃M : x₃ ≤ M := (Finset.mem_Icc.mp (hTsub hx₃T)).2
  have hne : x₀ ≠ x₁ := by
    intro heq
    apply hd
    have h01 : (x₀ : ZMod p) = (x₁ : ZMod p) := congrArg (fun n : ℕ => (n : ZMod p)) heq
    rw [hx₀, hx₁] at h01
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h01
    linear_combination -h01
  have h02 : x₀ + x₂ = 2 * x₁ := by
    have hcast : ((x₀ + x₂ : ℕ) : ZMod p) = ((2 * x₁ : ℕ) : ZMod p) := by
      push_cast
      rw [hx₀, hx₁, hx₂]
      ring
    have hmod := (ZMod.natCast_eq_natCast_iff' (x₀ + x₂) (2 * x₁) p).mp hcast
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  have h13 : x₁ + x₃ = 2 * x₂ := by
    have hcast : ((x₁ + x₃ : ℕ) : ZMod p) = ((2 * x₂ : ℕ) : ZMod p) := by
      push_cast
      rw [hx₁, hx₂, hx₃]
      ring
    have hmod := (ZMod.natCast_eq_natCast_iff' (x₁ + x₃) (2 * x₂) p).mp hcast
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply hTfree
    refine ⟨x₀, x₁ - x₀, by omega, ?_⟩
    intro i hi
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · simpa using hx₀T
    · have : x₀ + 1 * (x₁ - x₀) = x₁ := by omega
      rwa [this]
    · have : x₀ + 2 * (x₁ - x₀) = x₂ := by omega
      rwa [this]
    · have : x₀ + 3 * (x₁ - x₀) = x₃ := by omega
      rwa [this]
  · apply hTfree
    refine ⟨x₃, x₀ - x₁, by omega, ?_⟩
    intro i hi
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · simpa using hx₃T
    · have : x₃ + 1 * (x₀ - x₁) = x₂ := by omega
      rwa [this]
    · have : x₃ + 2 * (x₀ - x₁) = x₁ := by omega
      rwa [this]
    · have : x₃ + 3 * (x₀ - x₁) = x₀ := by omega
      rwa [this]

/- ### Block 3: Gowers `U^3` Parseval derivative-spectrum extraction on `ZMod p` -/

lemma exp_char_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
  have hdm : p * ((a.val + b.val) / p) + (a + b).val = a.val + b.val := by
    rw [hval]; exact Nat.div_add_mod (a.val + b.val) p
  have hdmC : (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) + (((a + b).val : ℕ) : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by exact_mod_cast hdm
  have hexp_eq :
      2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
      (((a.val + b.val) / p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ)) / (p : ℂ) := by
            ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            ((p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) + (((a + b).val : ℕ) : ℂ)) / (p : ℂ) := by
            rw [← hdmC]
      _ = 2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
          (((a.val + b.val) / p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            field_simp [hp_ne]
            ring
  rw [← Complex.exp_add, hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma exp_char_conj {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) := by
  rw [← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) := by
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, Complex.exp_neg]
  have hmul : Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
    rw [← exp_char_add (-a) a, neg_add_cancel, ZMod.val_zero]
    simp
  exact (eq_inv_of_mul_eq_one_left hmul).symm

lemma exp_char_norm {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))‖ = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma exp_char_orth {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((a * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
      if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    set S : ℂ := ∑ ξ : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * (((a * ξ).val : ℕ) : ℂ) / (p : ℂ))
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))
    have hωS : ω * S = S := by
      dsimp only [S, ω]
      rw [Finset.mul_sum]
      have hterm : ∀ ξ : ZMod p,
          Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((a * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((a * (1 + ξ)).val : ℕ) : ℂ) / (p : ℂ)) := by
        intro ξ
        rw [← exp_char_add a (a * ξ)]
        congr 5
        ring
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun ξ =>
        Complex.exp (2 * Real.pi * Complex.I * (((a * ξ).val : ℕ) : ℂ) / (p : ℂ)))
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hdiv : ((a.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * (Real.pi : ℂ) * Complex.I) * (((a.val : ℕ) : ℂ) / (p : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) := by ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
      have hmul : ((a.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulZ : (a.val : ℤ) = n * (p : ℤ) := by exact_mod_cast hmul
      have hlt : a.val < p := ZMod.val_lt a
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
      have hn_pos : 0 < n := by nlinarith
      have hn1 : 1 ≤ n := by omega
      nlinarith
    have hzero : (ω - 1) * S = 0 := by linear_combination hωS
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω_ne)

lemma parseval_zmod {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p,
        ‖∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ ξ : ZMod p,
      ((‖∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2) =
        (∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))) *
        starRingEnd ℂ (∑ y : ZMod p, (g y : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ))) := by
    intro ξ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hnorm_sq, map_sum, map_mul, Complex.conj_ofReal, exp_char_conj]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hinner : ∀ ξ x y : ZMod p,
      (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) *
        ((g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ))) =
      ((g x : ℂ) * (g y : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
    intro ξ x y
    calc (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) *
          ((g y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ)))
        = ((g x : ℂ) * (g y : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) *
           Complex.exp (2 * Real.pi * Complex.I * (((-(y * ξ)).val : ℕ) : ℂ) / (p : ℂ))) := by ring
      _ = ((g x : ℂ) * (g y : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ + -(y * ξ)).val : ℕ) : ℂ) / (p : ℂ)) := by
            rw [← exp_char_add]
      _ = ((g x : ℂ) * (g y : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((x - y) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
            congr 6; ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, exp_char_orth]
  have hsub : ∀ y : ZMod p, (x - y = 0) ↔ (y = x) := fun y => by
    constructor <;> intro h <;> [exact (sub_eq_zero.mp h).symm; exact sub_eq_zero.mpr h.symm]
  simp_rw [hsub]
  simp [sq, mul_comm]

lemma u2_eq_fourier_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) =
      ∑ ξ : ZMod p,
        ‖∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 := by
  apply Complex.ofReal_injective
  push_cast
  symm
  have hnorm4 : ∀ ξ : ZMod p,
      ((‖∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 4) =
        ((∑ x₁ : ZMod p, (g x₁ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x₁ * ξ).val : ℕ) : ℂ) / (p : ℂ))) *
         starRingEnd ℂ (∑ x₂ : ZMod p, (g x₂ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x₂ * ξ).val : ℕ) : ℂ) / (p : ℂ)))) *
        ((∑ x₃ : ZMod p, (g x₃ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x₃ * ξ).val : ℕ) : ℂ) / (p : ℂ))) *
         starRingEnd ℂ (∑ x₄ : ZMod p, (g x₄ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x₄ * ξ).val : ℕ) : ℂ) / (p : ℂ)))) := by
    intro ξ
    have h2 :
        ((‖∑ x : ZMod p, (g x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2) =
          (∑ x : ZMod p, (g x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))) *
          starRingEnd ℂ (∑ y : ZMod p, (g y : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ))) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc ((‖∑ x : ZMod p, (g x : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 4)
        = ((‖∑ x : ZMod p, (g x : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 2) := by
            ring
      _ = _ := by rw [h2]
  have hexpand : ∀ ξ : ZMod p,
      ((‖∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ : ℂ) ^ 4) =
      ∑ x₁ : ZMod p, ∑ x₂ : ZMod p, ∑ x₃ : ZMod p, ∑ x₄ : ZMod p,
        ((g x₁ : ℂ) * (g x₂ : ℂ) * (g x₃ : ℂ) * (g x₄ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((x₁ - x₂ + x₃ - x₄) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
    intro ξ
    rw [hnorm4 ξ]
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, exp_char_conj]
    let A : ZMod p → ℂ := fun x =>
      (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))
    let B : ZMod p → ℂ := fun x =>
      (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-(x * ξ)).val : ℕ) : ℂ) / (p : ℂ))
    have h4sum : ((∑ x₁, A x₁) * (∑ x₂, B x₂)) * ((∑ x₃, A x₃) * (∑ x₄, B x₄)) =
        ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, (A x₁ * B x₂) * (A x₃ * B x₄) := by
      calc ((∑ x₁, A x₁) * (∑ x₂, B x₂)) * ((∑ x₃, A x₃) * (∑ x₄, B x₄))
          = (∑ x₁, ∑ x₂, A x₁ * B x₂) * (∑ x₃, ∑ x₄, A x₃ * B x₄) := by
              congr 1 <;> [simp_rw [Finset.sum_mul, Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]]
        _ = ∑ x₁, (∑ x₂, A x₁ * B x₂) * (∑ x₃, ∑ x₄, A x₃ * B x₄) := Finset.sum_mul ..
        _ = ∑ x₁, ∑ x₂, (A x₁ * B x₂) * (∑ x₃, ∑ x₄, A x₃ * B x₄) := by
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_mul ..
        _ = ∑ x₁, ∑ x₂, ∑ x₃, (A x₁ * B x₂) * (∑ x₄, A x₃ * B x₄) := by
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => Finset.mul_sum ..
        _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, (A x₁ * B x₂) * (A x₃ * B x₄) := by
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
                Finset.sum_congr rfl fun x₃ _ => Finset.mul_sum ..
    change ((∑ x₁, A x₁) * (∑ x₂, B x₂)) * ((∑ x₃, A x₃) * (∑ x₄, B x₄)) = _
    rw [h4sum]
    refine Finset.sum_congr rfl fun x₁ _ =>
      Finset.sum_congr rfl fun x₂ _ =>
        Finset.sum_congr rfl fun x₃ _ =>
          Finset.sum_congr rfl fun x₄ _ => ?_
    dsimp only [A, B]
    have hprod :
        Complex.exp (2 * Real.pi * Complex.I * (((x₁ * ξ).val : ℕ) : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((-(x₂ * ξ)).val : ℕ) : ℂ) / (p : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (((x₃ * ξ).val : ℕ) : ℂ) / (p : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * (((-(x₄ * ξ)).val : ℕ) : ℂ) / (p : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((((x₁ - x₂ + x₃ - x₄) * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
      rw [← exp_char_add, ← exp_char_add, ← exp_char_add]
      congr 5
      ring
    rw [← hprod]
    ring
  simp_rw [hexpand]
  have haddL : ∀ a b : ZMod p, Equiv.addLeft a b = a + b := fun _ _ => rfl
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft (x + h₁))]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, exp_char_orth, haddL]
  have hcond : ∀ x₄ : ZMod p,
      (x - (x + h₁) + (x + h₁ + h₂) - x₄ = 0) ↔ (x₄ = x + h₂) := fun x₄ => by
    have hx4 : x - (x + h₁) + (x + h₁ + h₂) = x + h₂ := by ring
    rw [hx4]
    constructor <;> intro h <;> [exact (sub_eq_zero.mp h).symm; exact sub_eq_zero.mpr h.symm]
  simp only [hcond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma u3_parseval_extract {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hex : ∀ h : ZMod p, ∃ ξh : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) ≤
      (p : ℝ) *
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξh).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h
    let g : ZMod p → ℝ := fun x => f x * f (x + h)
    let F : ZMod p → ℝ := fun ξ =>
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
    obtain ⟨ξh, _, hmax⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    refine ⟨ξh, ?_⟩
    have hparseval : ∑ ξ : ZMod p, F ξ = (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := parseval_zmod g
    have hgsq : ∀ x : ZMod p, g x ^ 2 ≤ 1 := by
      intro x
      have h1 : |g x| ≤ 1 := by
        dsimp only [g]
        rw [abs_mul]
        calc |f x| * |f (x + h)| ≤ 1 * 1 :=
              mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc g x ^ 2 = |g x| ^ 2 := (sq_abs (g x)).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 1 := one_pow 2
    have hsum_g : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
      calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => hgsq x)
        _ = (p : ℝ) := by simp [ZMod.card]
    have hsum_F : ∑ ξ : ZMod p, F ξ ≤ (p : ℝ) ^ 2 := by
      rw [hparseval, sq]
      exact mul_le_mul_of_nonneg_left hsum_g hp_pos.le
    have hfourth : ∑ ξ : ZMod p,
        ‖∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 ≤
        (p : ℝ) ^ 2 * F ξh := by
      calc ∑ ξ : ZMod p,
            ‖∑ x : ZMod p, (g x : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4
          = ∑ ξ : ZMod p, F ξ * F ξ := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              dsimp only [F]; ring
        _ ≤ ∑ ξ : ZMod p, F ξh * F ξ := by
              refine Finset.sum_le_sum fun ξ _ =>
                mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
        _ = F ξh * ∑ ξ : ZMod p, F ξ := by rw [← Finset.mul_sum]
        _ ≤ F ξh * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum_F (sq_nonneg _)
        _ = (p : ℝ) ^ 2 * F ξh := mul_comm _ _
    have hu2 := u2_eq_fourier_fourth g
    have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤ (p : ℝ) * ((p : ℝ) * F ξh) := by
      calc (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p,
              ‖∑ x : ZMod p, (g x : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 :=
            hu2
        _ ≤ (p : ℝ) ^ 2 * F ξh := hfourth
        _ = (p : ℝ) * ((p : ℝ) * F ξh) := by ring
    have hle' := le_of_mul_le_mul_left hle hp_pos
    simpa only [g, F, add_assoc] using hle'
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (fun h _ => hξ h)
  rw [← Finset.mul_sum] at hsum
  have hswap' :
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := by
    calc ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
        = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₂ _ => by ring
      _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ h : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
          (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := by
            exact Finset.sum_comm
  rw [hswap']
  exact hsum

/- ### Block 4: Popular-set filtering and BSG wiring -/

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (E.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (E.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]; exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with p ht hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogp_eq : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * t ^ A + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

lemma popular_set_of_sum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p)
    (θ : ℝ) (hf1 : ∀ x, |f x| ≤ 1) (hθ : 0 ≤ θ)
    (hsum_all : 2 * θ * (p : ℝ) ^ 3 ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) :
    let S : Finset (ZMod p) := Finset.univ.filter (fun h : ZMod p =>
      θ * (p : ℝ) ^ 2 ≤
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
    θ * (p : ℝ) ^ 3 ≤
      ∑ h ∈ S,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
    θ * (p : ℝ) ≤ (S.card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let F : ZMod p → ℝ := fun h =>
    ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
  set S : Finset (ZMod p) := Finset.univ.filter (fun h : ZMod p => θ * (p : ℝ) ^ 2 ≤ F h)
  have hsum_S : θ * (p : ℝ) ^ 3 ≤ ∑ h ∈ S, F h := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p))
      (fun h : ZMod p => θ * (p : ℝ) ^ 2 ≤ F h) F
    have hsmall :
        ∑ h ∈ Finset.univ.filter (fun h : ZMod p => ¬ θ * (p : ℝ) ^ 2 ≤ F h), F h ≤
        θ * (p : ℝ) ^ 3 := by
      calc _ ≤ ∑ _h ∈ Finset.univ.filter (fun h : ZMod p => ¬ θ * (p : ℝ) ^ 2 ≤ F h),
              (θ * (p : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hnot := (Finset.mem_filter.mp hh).2
            linarith
        _ = ((Finset.univ.filter (fun h : ZMod p => ¬ θ * (p : ℝ) ^ 2 ≤ F h)).card : ℝ) *
              (θ * (p : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p : ℝ) * (θ * (p : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (sq_nonneg _))
            exact_mod_cast (Finset.card_le_univ _).trans_eq (ZMod.card p)
        _ = θ * (p : ℝ) ^ 3 := by ring
    linarith
  have hterm_le : ∀ h : ZMod p, F h ≤ (p : ℝ) ^ 2 := by
    intro h
    have hnorm :
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ≤ (p : ℝ) := by
      calc ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖
          ≤ ∑ x : ZMod p, ‖((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, exp_char_norm, mul_one, abs_mul]
            calc |f x| * |f (x + h)| ≤ 1 * 1 :=
                  mul_le_mul (hf1 x) (hf1 (x + h)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (p : ℝ) := by simp [ZMod.card]
    dsimp only [F]
    nlinarith [norm_nonneg (∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ)))]
  have hS_card_ge : θ * (p : ℝ) ≤ (S.card : ℝ) := by
    have h1 : θ * (p : ℝ) ^ 3 ≤ (S.card : ℝ) * (p : ℝ) ^ 2 := by
      calc θ * (p : ℝ) ^ 3 ≤ ∑ h ∈ S, F h := hsum_S
        _ ≤ ∑ _h ∈ S, (p : ℝ) ^ 2 := Finset.sum_le_sum (fun h _ => hterm_le h)
        _ = (S.card : ℝ) * (p : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (θ * (p : ℝ)) * (p : ℝ) ^ 2 ≤ (S.card : ℝ) * (p : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (sq_pos_of_pos hp_pos)
  exact ⟨hsum_S, hS_card_ge⟩

lemma graph_proj_of_subset {p : ℕ} (ξ : ZMod p → ZMod p) (S : Finset (ZMod p))
    (A' : Finset (ZMod p × ZMod p)) (hA'sub : A' ⊆ S.image (fun h => (h, ξ h))) :
    A'.image Prod.fst ⊆ S ∧
      (A'.image Prod.fst).image (fun h => (h, ξ h)) = A' ∧
      (A'.image Prod.fst).card = A'.card := by
  have hsub : A'.image Prod.fst ⊆ S := by
    intro h hh
    obtain ⟨q, hqA', rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨h', hh'S, hqeq⟩ := Finset.mem_image.mp (hA'sub hqA')
    simpa [← hqeq] using hh'S
  have himg : (A'.image Prod.fst).image (fun h => (h, ξ h)) = A' := by
    ext q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨h, ⟨q', hq'A', rfl⟩, rfl⟩
      obtain ⟨h', _, hq'eq⟩ := Finset.mem_image.mp (hA'sub hq'A')
      have h1 := congrArg Prod.fst hq'eq
      have h2 := congrArg Prod.snd hq'eq
      dsimp only at h1 h2
      have : (q'.1, ξ q'.1) = q' := Prod.ext rfl (by rw [← h2, h1])
      rwa [this]
    · intro hqA'
      obtain ⟨h', _, hqeq⟩ := Finset.mem_image.mp (hA'sub hqA')
      refine ⟨q.1, ⟨q, hqA', rfl⟩, ?_⟩
      have h1 := congrArg Prod.fst hqeq
      have h2 := congrArg Prod.snd hqeq
      dsimp only at h1 h2
      exact Prod.ext rfl (by rw [← h2, h1])
  have hcard : (A'.image Prod.fst).card = A'.card := by
    have := Finset.card_image_of_injective (A'.image Prod.fst) (f := fun h => (h, ξ h))
      (fun a b hab => (Prod.mk.inj hab).1)
    rw [himg] at this
    exact this.symm
  exact ⟨hsub, himg, hcard⟩

lemma prime_4ap_bound_of_hyps (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := by
  obtain ⟨c₂, C₂, K₂, hc₂, hC₂, hBSG⟩ := h3
  set c₁ : ℝ := c₂ / (2 : ℝ) ^ (100 * K₂ + 25) with hc₁def
  set C₁ : ℝ := C₂ * (2 : ℝ) ^ (100 * K₂) with hC₁def
  set K₁ : ℕ := 128 * K₂ + 32 with hK₁def
  have hc₁ : 0 < c₁ := div_pos hc₂ (pow_pos (by norm_num) _)
  have hC₁ : 0 < C₁ := mul_pos hC₂ (pow_pos (by norm_num) _)
  obtain ⟨A, c, hA, hc, hP⟩ := h4 c₁ C₁ K₁ hc₁ hC₁
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hP, exp_superpolylog_dense hA hc 3, eventually_ge_atTop 5] with
    p hp_inv ⟨hp2, hdens⟩ hp5 hp_prime E hfree
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hgt
  push Not at hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set α : ℝ := (E.card : ℝ) / (p : ℝ) with hαdef
  have hα_gt : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < α := by
    rw [hαdef, lt_div_iff₀ hp_pos, mul_comm]; exact hgt
  have hα_pos : 0 < α := lt_trans (Real.exp_pos _) hα_gt
  have hα_le1 : α ≤ 1 := by
    rw [hαdef, div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card p)
  have hα3 : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ^ 3 ≤ α ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 3
  have hdense : 2 ≤ α ^ 3 * (p : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα3 hp_pos.le)
  have hu3 := h1 p E hp5 hfree hdense
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hf1 : ∀ x, |f x| ≤ 1 := balanced_abs_le_one E
  obtain ⟨ξ, hξ⟩ := u3_parseval_extract f hf1
  set δ₀ : ℝ := (α ^ 4 / 8) ^ 8 with hδ₀def
  set θ : ℝ := (1 / 2 : ℝ) * δ₀ with hθdef
  have hθ_pos : 0 < θ := mul_pos (by norm_num) (pow_pos (div_pos (pow_pos hα_pos 4) (by norm_num)) 8)
  have hsum_all : 2 * θ * (p : ℝ) ^ 3 ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hmul : (p : ℝ) * (2 * θ * (p : ℝ) ^ 3) ≤
        (p : ℝ) * ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      have hpow : (p : ℝ) * (2 * θ * (p : ℝ) ^ 3) = (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by
        rw [hθdef, hδ₀def]; ring
      rw [hpow]
      exact hu3.trans hξ
    exact le_of_mul_le_mul_left hmul hp_pos
  obtain ⟨hsum_S, hS_card_ge⟩ := popular_set_of_sum f ξ θ hf1 hθ_pos.le hsum_all
  set S : Finset (ZMod p) := Finset.univ.filter (fun h : ZMod p =>
    θ * (p : ℝ) ^ 2 ≤
      ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
  set G : Finset (ZMod p × ZMod p) := S.image (fun h => (h, ξ h))
  have hG_card_eq : G.card = S.card :=
    Finset.card_image_of_injective S (fun a b hab => (Prod.mk.inj hab).1)
  have hG_card_le_p : (G.card : ℝ) ≤ (p : ℝ) := by
    rw [hG_card_eq]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  have henergy := h2 p f ξ S θ hf1 hθ_pos hsum_S
  set η : ℝ := θ ^ 4 with hηdef
  have hη_pos : 0 < η := pow_pos hθ_pos 4
  have henergy_G : η * (G.card : ℝ) ^ 3 ≤
      ((((G ×ˢ (G ×ˢ (G ×ˢ G))).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hG_card_le_p 3) hη_pos.le).trans henergy
  obtain ⟨A', hA'sub, hA'card, hA'doub⟩ := hBSG p G η hη_pos henergy_G
  obtain ⟨hH_sub_S, hH_image_eq, hH_card_eq⟩ := graph_proj_of_subset ξ S A' hA'sub
  set H : Finset (ZMod p) := A'.image Prod.fst
  have hθ_eq : θ = α ^ 32 / (2 : ℝ) ^ 25 := by rw [hθdef, hδ₀def]; ring
  have hη_eq : η = α ^ 128 / (2 : ℝ) ^ 100 := by rw [hηdef, hθ_eq]; ring
  have hH_card_lb : c₁ * α ^ K₁ * (p : ℝ) ≤ (H.card : ℝ) := by
    have halg : c₁ * α ^ K₁ * (p : ℝ) = c₂ * η ^ K₂ * (θ * (p : ℝ)) := by
      have h1 : η ^ K₂ = α ^ (128 * K₂) / (2 : ℝ) ^ (100 * K₂) := by
        rw [hη_eq, div_pow, ← pow_mul, ← pow_mul]
      rw [hc₁def, hK₁def, h1, hθ_eq, pow_add (2 : ℝ), pow_add α]
      ring
    rw [halg, hH_card_eq]
    exact (mul_le_mul_of_nonneg_left (hG_card_eq ▸ hS_card_ge)
      (mul_nonneg hc₂.le (pow_nonneg hη_pos.le _))).trans hA'card
  have hH_doub :
      ((((H.image (fun h => (h, ξ h))) ×ˢ (H.image (fun h => (h, ξ h)))).image
        (fun q => q.1 + q.2)).card : ℝ) ≤ C₁ * (α⁻¹) ^ K₁ * (H.card : ℝ) := by
    rw [hH_image_eq, hH_card_eq]
    have hη_inv : η⁻¹ = (2 : ℝ) ^ 100 * (α⁻¹) ^ 128 := by
      rw [hη_eq, inv_div, div_eq_mul_inv, inv_pow]
    have hC_le : C₂ * (η⁻¹) ^ K₂ ≤ C₁ * (α⁻¹) ^ K₁ := by
      rw [hη_inv, mul_pow, ← pow_mul, ← pow_mul, hC₁def, hK₁def, pow_add]
      have h1_le_inv : (1 : ℝ) ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le1
      have hpow1 : (1 : ℝ) ≤ (α⁻¹) ^ 32 := one_le_pow₀ h1_le_inv
      have hC1_nn : 0 ≤ C₂ * (2 : ℝ) ^ (100 * K₂) * (α⁻¹) ^ (128 * K₂) :=
        mul_nonneg (mul_nonneg hC₂.le (pow_nonneg (by norm_num) _))
          (pow_nonneg (inv_nonneg.mpr hα_pos.le) _)
      calc C₂ * ((2 : ℝ) ^ (100 * K₂) * (α⁻¹) ^ (128 * K₂))
          = (C₂ * (2 : ℝ) ^ (100 * K₂) * (α⁻¹) ^ (128 * K₂)) * 1 := by ring
        _ ≤ (C₂ * (2 : ℝ) ^ (100 * K₂) * (α⁻¹) ^ (128 * K₂)) * (α⁻¹) ^ 32 :=
            mul_le_mul_of_nonneg_left hpow1 hC1_nn
        _ = C₂ * (2 : ℝ) ^ (100 * K₂) * ((α⁻¹) ^ (128 * K₂) * (α⁻¹) ^ 32) := by ring
    exact hA'doub.trans (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _))
  have hH_corr : ∀ h ∈ H,
      (1 / 2 : ℝ) * (α ^ 4 / 8) ^ 8 * (p : ℝ) ^ 2 ≤
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 :=
    fun h hh => (Finset.mem_filter.mp (hH_sub_S hh)).2
  exact hfree (hp_inv E hgt ⟨ξ, H, hH_card_lb, hH_doub, hH_corr⟩)

/- ### Block 5: Asymptotic assembly -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A, c, hA, hc, hP⟩ := prime_4ap_bound_of_hyps h1 h2 h3 h4
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  refine ⟨A, c / (2 : ℝ) ^ A, hA, by positivity, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog_sqrt : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) + 1 ≤ Real.sqrt (N : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
        (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [eventually_ge_atTop 4, h] with N hN hbound
    have hNpos : (0 : ℝ) < N := by positivity
    have hlogpos : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    rw [Real.norm_of_nonneg hlogpos,
        Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _),
        ← Real.sqrt_eq_rpow] at hbound
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ N))
    linarith
  filter_upwards [eventually_ge_atTop (max 49 ((max P₀ 5) ^ 2)),
      hlog.eventually_ge_atTop 30,
      hll.eventually_ge_atTop (2 * Real.log 2 + 1),
      hlog_sqrt] with N hN_large hlog30 hll2 hsqrt S hSsub hSfree
  have hN49 : 49 ≤ N := le_trans (le_max_left _ _) hN_large
  have hNP : (max P₀ 5) ^ 2 ≤ N := le_trans (le_max_right _ _) hN_large
  set L : ℕ := ⌊Real.log (N : ℝ)⌋₊ with hLdef
  set b : ℕ := L / 2 + 1 with hbdef
  set M : ℕ := (N - 1) / b + 1 with hMdef
  have hL30 : 30 ≤ L := Nat.le_floor hlog30
  have hb16 : 16 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have hbL : b ≤ L + 1 := by omega
  have h2bL : 2 * b ≤ L + 2 := by omega
  have hpos : ∀ x ∈ S, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hSsub hx)).1
  set T : Finset ℕ := S.image (fun x => (x - 1) / b + 1) with hTdef
  have hTsub : T ⊆ Finset.Icc 1 M := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hSsub hxS)).2
    have hdiv : (x - 1) / b ≤ (N - 1) / b := Nat.div_le_div_right (by omega)
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, Nat.add_le_add_right hdiv 1⟩
  have hScard : S.card ≤ 3 * T.card := card_le_three_mul_block_image hpos hb1 hbL hSfree
  have hTfree : ¬ ∃ a k : ℕ, 0 < k ∧ ∀ i < 4, a + i * k ∈ T :=
    block_image_apFree4 hpos hb1 h2bL hSfree
  have h2M_ne : 2 * M ≠ 0 := by
    rw [hMdef]
    exact Nat.mul_ne_zero (by norm_num) (Nat.succ_ne_zero _)
  obtain ⟨p, hp_prime, h2Mp, hp4M⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) h2M_ne
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_le_4M : p ≤ 4 * M := by omega
  have h3p_le_N_nat : 3 * p ≤ N := by
    have hdiv : (N - 1) / b ≤ (N - 1) / 16 := Nat.div_le_div_left hb16 (by omega)
    omega
  have h3p_le_N : (3 : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3p_le_N_nat
  have hN_le_bp_nat : N ≤ b * p := by
    have hdm : b * ((N - 1) / b) + (N - 1) % b = N - 1 := Nat.div_add_mod (N - 1) b
    have hmod : (N - 1) % b < b := Nat.mod_lt _ (by omega)
    have hN_le_bM : N ≤ b * M := by
      have : b * M = b * ((N - 1) / b) + b := by rw [hMdef, Nat.mul_add, Nat.mul_one]
      omega
    exact hN_le_bM.trans (Nat.mul_le_mul_left b (by omega))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hb_le_sqrt : (b : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hb_le_L1 : (b : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (show b ≤ L + 1 by omega)
    have hL_le : (L : ℝ) ≤ Real.log (N : ℝ) := Nat.floor_le (by linarith)
    linarith
  have hb2_le_N : (b : ℝ) ^ 2 ≤ (N : ℝ) := by
    calc (b : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le_sqrt 2
      _ = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hN_le_p2 : (N : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hN_le_bp : (N : ℝ) ≤ (b : ℝ) * (p : ℝ) := by exact_mod_cast hN_le_bp_nat
    have h1 : (N : ℝ) * (N : ℝ) ≤ (N : ℝ) * (p : ℝ) ^ 2 := by
      calc (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := by ring
        _ ≤ ((b : ℝ) * (p : ℝ)) ^ 2 := pow_le_pow_left₀ hNpos.le hN_le_bp 2
        _ = (b : ℝ) ^ 2 * (p : ℝ) ^ 2 := by ring
        _ ≤ (N : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hb2_le_N (sq_nonneg _)
    exact le_of_mul_le_mul_left h1 hNpos
  have hp_ge_P0 : P₀ ≤ p := by
    have hsq : ((max P₀ 5 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
      le_trans (by exact_mod_cast hNP) hN_le_p2
    have hle : ((max P₀ 5 : ℕ) : ℝ) ≤ (p : ℝ) := by nlinarith
    have hle_nat : max P₀ 5 ≤ p := by exact_mod_cast hle
    exact le_trans (le_max_left _ _) hle_nat
  set E : Finset (ZMod p) := T.image (fun x : ℕ => (x : ZMod p)) with hEdef
  have hEcard : E.card = T.card := cyclic_embed_card hTsub (by omega)
  have hEfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E :=
    cyclic_embed_4ap_free hTsub h2Mp hTfree
  have hEbound : (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) :=
    hP₀ p hp_ge_P0 hp_prime E hEfree
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hlogN_le_2logp : Real.log (N : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have h := Real.log_le_log hNpos hN_le_p2
    rw [Real.log_pow] at h
    simpa using h
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hllp_ge : Real.log (Real.log (N : ℝ)) / 2 ≤ Real.log (Real.log (p : ℝ)) := by
    have hhalf : Real.log (N : ℝ) / 2 ≤ Real.log (p : ℝ) := by linarith
    have h := Real.log_le_log (by positivity) hhalf
    rw [Real.log_div hlogN_pos.ne' (by norm_num)] at h
    linarith
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hrpow : Real.log (Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ A ≤
      Real.log (Real.log (p : ℝ)) ^ A := by
    have h1 : (Real.log (Real.log (N : ℝ)) / 2) ^ A ≤ Real.log (Real.log (p : ℝ)) ^ A :=
      Real.rpow_le_rpow (by positivity) hllp_ge (by linarith)
    rwa [Real.div_rpow hllN_pos.le (by norm_num)] at h1
  have hexp_le : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤
      Real.exp (-(c / (2 : ℝ) ^ A) * Real.log (Real.log (N : ℝ)) ^ A) := by
    apply Real.exp_le_exp.mpr
    have hmul : c * (Real.log (Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ A) ≤
        c * Real.log (Real.log (p : ℝ)) ^ A :=
      mul_le_mul_of_nonneg_left hrpow hc.le
    linarith [show (c / (2 : ℝ) ^ A) * Real.log (Real.log (N : ℝ)) ^ A =
      c * (Real.log (Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ A) by ring]
  calc (S.card : ℝ) ≤ (3 : ℝ) * (T.card : ℝ) := by exact_mod_cast hScard
    _ = (3 : ℝ) * (E.card : ℝ) := by rw [hEcard]
    _ ≤ (3 : ℝ) * ((p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) :=
        mul_le_mul_of_nonneg_left hEbound (by norm_num)
    _ = ((3 : ℝ) * (p : ℝ)) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := by ring
    _ ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_right h3p_le_N (Real.exp_pos _).le
    _ ≤ (N : ℝ) * Real.exp (-(c / (2 : ℝ) ^ A) * Real.log (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left hexp_le hNpos.le

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16_H2_R1

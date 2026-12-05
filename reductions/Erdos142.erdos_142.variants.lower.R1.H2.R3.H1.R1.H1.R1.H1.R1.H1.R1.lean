import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Gowers U^3 + Additive Energy + Balog-Szemeredi-Gowers reduction for k=4 in ZMod p

Reduces the prime-cyclic stretched-exponential 4-AP-free bound in `ZMod p` to:
- `H1`: 4-AP existence from a popular derivative-spectrum graph with bounded difference set;
- `H2`: Gowers `U^3` cube sum implies popular derivative-spectrum additive energy on `ZMod p`;
- `H3`: Balog-Szemeredi-Gowers theorem in any finite additive abelian group.

The Gowers `U^3` generalized von Neumann inequality and 4-AP telescoping are proved internally.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

/-- 4-AP existence from a popular derivative-spectrum graph with bounded difference set. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 4 / 8) ^ 8
      C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
        (∀ h ∈ H, (η / 2) * (p : ℝ) ^ 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (η ^ 9 / 4096) * (p : ℝ) ≤ (H.card : ℝ) ∧
        let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
        (((A ×ˢ A).image (fun q => q.1 - q.2)).card : ℝ) ≤
          ((2 : ℝ) ^ 95 / η ^ 71) * (A.card : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

/-- Gowers U^3 cube sum implies popular derivative-spectrum additive energy on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 < η →
    η * (p : ℝ) ^ 4 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
    ∃ Γ : Finset (ZMod p × ZMod p),
      (∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤
        ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
      (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η) ∧
      (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
      (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)

/-- Balog-Szemeredi-Gowers theorem in any finite additive abelian group. -/
def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (c : ℝ),
    A.Nonempty → 0 < c → c ≤ 1 →
    c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) →
    ∃ A' : Finset G, A' ⊆ A ∧
      (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ)

lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y]

lemma sq_sum_mul_le_card_mul_sum_sq {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (b i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have ha2 : ∑ i : ι, (a i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, (a i) ^ 2
        ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          nlinarith [ha i, abs_nonneg (a i)]
      _ = (Fintype.card ι : ℝ) := by simp
  have hb2 : 0 ≤ ∑ i : ι, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right ha2 hb2)

lemma sq_sum₂_mul_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a b : ι₁ → ι₂ → ℝ) (ha : ∀ i j, |a i j| ≤ 1) :
    (∑ i : ι₁, ∑ j : ι₂, a i j * b i j) ^ 2 ≤
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * ∑ i : ι₁, ∑ j : ι₂, (b i j) ^ 2 := by
  have h := sq_sum_mul_le_card_mul_sum_sq (ι := ι₁ × ι₂)
    (fun p => a p.1 p.2) (fun p => b p.1 p.2) (fun p => ha p.1 p.2)
  simpa [Fintype.sum_prod_type, Fintype.card_prod] using h

lemma sq_sum₃_mul_le {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (a b : ι₁ → ι₂ → ι₃ → ℝ) (ha : ∀ i j k, |a i j k| ≤ 1) :
    (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, a i j k * b i j k) ^ 2 ≤
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * (Fintype.card ι₃ : ℝ) *
        ∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, (b i j k) ^ 2 := by
  have h := sq_sum_mul_le_card_mul_sum_sq (ι := (ι₁ × ι₂) × ι₃)
    (fun p => a p.1.1 p.1.2 p.2) (fun p => b p.1.1 p.1.2 p.2) (fun p => ha p.1.1 p.1.2 p.2)
  simpa [Fintype.sum_prod_type, Fintype.card_prod] using h

lemma sq_sum_reindex_add {G : Type*} [AddCommGroup G] [Fintype G] (g : G → ℝ) :
    (∑ d : G, g d) ^ 2 = ∑ h : G, ∑ d : G, g d * g (d + h) := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 : ∀ d : G, ∑ d' : G, g d * g d' = ∑ h : G, g d * g (d + h) := fun d =>
    (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun _ => rfl).symm
  simp_rw [h1]
  exact Finset.sum_comm

lemma sum_reindex_sub {G : Type*} [AddCommGroup G] [Fintype G]
    (a : G) (f : G → ℝ) :
    ∑ x : G, f x = ∑ u : G, f (u - a) :=
  (Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl).symm

lemma sum_reindex_mul {K : Type*} [Field K] [Fintype K]
    {a : K} (ha : a ≠ 0) (f : K → ℝ) :
    ∑ h : K, f (a * h) = ∑ h : K, f h :=
  Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun _ => rfl

lemma gowers_u3_gvn
    (p : ℕ) [Fact p.Prime]
    (c₀ c₁ c₂ c₃ : ZMod p)
    (hc03 : c₀ ≠ c₃) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ)
    (hf₀ : ∀ x, |f₀ x| ≤ 1) (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
    (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
      f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let a₁ : ZMod p := c₁ - c₀
  let a₂ : ZMod p := c₂ - c₀
  let a₃ : ZMod p := c₃ - c₀
  let b₂ : ZMod p := c₂ - c₁
  let b₃ : ZMod p := c₃ - c₁
  let e₃ : ZMod p := c₃ - c₂
  set S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)
  let G₁ : ZMod p → ZMod p → ℝ := fun u d =>
    f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)
  have hS_eq : S = ∑ u : ZMod p, f₀ u * ∑ d : ZMod p, G₁ u d := by
    calc S
        = ∑ d : ZMod p, ∑ x : ZMod p,
            f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d) :=
          Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ u : ZMod p, f₀ u * G₁ u d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [sum_reindex_sub (c₀ * d)]
          refine Finset.sum_congr rfl fun u _ => ?_
          have h0 : u - c₀ * d + c₀ * d = u := by ring
          have h1 : u - c₀ * d + c₁ * d = u + a₁ * d := by dsimp only [a₁]; ring
          have h2 : u - c₀ * d + c₂ * d = u + a₂ * d := by dsimp only [a₂]; ring
          have h3 : u - c₀ * d + c₃ * d = u + a₃ * d := by dsimp only [a₃]; ring
          simp only [G₁, h0, h1, h2, h3]
          ring
      _ = ∑ u : ZMod p, ∑ d : ZMod p, f₀ u * G₁ u d := Finset.sum_comm
      _ = ∑ u : ZMod p, f₀ u * ∑ d : ZMod p, G₁ u d := by
          simp_rw [← Finset.mul_sum]
  have hstep1 : S ^ 2 ≤ (p : ℝ) * ∑ u : ZMod p, (∑ d : ZMod p, G₁ u d) ^ 2 := by
    rw [hS_eq]
    simpa [ZMod.card] using sq_sum_mul_le_card_mul_sum_sq f₀ (fun u => ∑ d : ZMod p, G₁ u d) hf₀
  let F₁ : ZMod p → ZMod p → ℝ := fun h₁ v =>
    f₁ v * f₁ (v + a₁ * h₁)
  let G₂ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ v d =>
    f₂ (v + b₂ * d) * f₂ (v + b₂ * d + a₂ * h₁) *
    f₃ (v + b₃ * d) * f₃ (v + b₃ * d + a₃ * h₁)
  have hT1_eq : ∑ u : ZMod p, (∑ d : ZMod p, G₁ u d) ^ 2 =
      ∑ h₁ : ZMod p, ∑ v : ZMod p, F₁ h₁ v * ∑ d : ZMod p, G₂ h₁ v d := by
    calc ∑ u : ZMod p, (∑ d : ZMod p, G₁ u d) ^ 2
        = ∑ u : ZMod p, ∑ h₁ : ZMod p, ∑ d : ZMod p, G₁ u d * G₁ u (d + h₁) := by
          simp_rw [sq_sum_reindex_add]
      _ = ∑ h₁ : ZMod p, ∑ u : ZMod p, ∑ d : ZMod p, G₁ u d * G₁ u (d + h₁) :=
          Finset.sum_comm
      _ = ∑ h₁ : ZMod p, ∑ d : ZMod p, ∑ u : ZMod p, G₁ u d * G₁ u (d + h₁) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₁ : ZMod p, ∑ d : ZMod p, ∑ v : ZMod p, F₁ h₁ v * G₂ h₁ v d := by
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun d _ => ?_
          rw [sum_reindex_sub (a₁ * d)]
          refine Finset.sum_congr rfl fun v _ => ?_
          have k1 : v - a₁ * d + a₁ * d = v := by ring
          have k2 : v - a₁ * d + a₁ * (d + h₁) = v + a₁ * h₁ := by ring
          have k3 : v - a₁ * d + a₂ * d = v + b₂ * d := by dsimp only [a₁, a₂, b₂]; ring
          have k4 : v - a₁ * d + a₂ * (d + h₁) = v + b₂ * d + a₂ * h₁ := by
            dsimp only [a₁, a₂, b₂]; ring
          have k5 : v - a₁ * d + a₃ * d = v + b₃ * d := by dsimp only [a₁, a₃, b₃]; ring
          have k6 : v - a₁ * d + a₃ * (d + h₁) = v + b₃ * d + a₃ * h₁ := by
            dsimp only [a₁, a₃, b₃]; ring
          simp only [G₁, F₁, G₂, k1, k2, k3, k4, k5, k6]
          ring
      _ = ∑ h₁ : ZMod p, ∑ v : ZMod p, ∑ d : ZMod p, F₁ h₁ v * G₂ h₁ v d := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₁ : ZMod p, ∑ v : ZMod p, F₁ h₁ v * ∑ d : ZMod p, G₂ h₁ v d := by
          simp_rw [← Finset.mul_sum]
  have hstep2 : S ^ 4 ≤
      (p : ℝ) ^ 4 * ∑ h₁ : ZMod p, ∑ v : ZMod p, (∑ d : ZMod p, G₂ h₁ v d) ^ 2 := by
    rw [hT1_eq] at hstep1
    have hsq := pow_le_pow_left₀ (sq_nonneg S) hstep1 2
    have hcs : (∑ h₁ : ZMod p, ∑ v : ZMod p, F₁ h₁ v * ∑ d : ZMod p, G₂ h₁ v d) ^ 2 ≤
        (p : ℝ) * (p : ℝ) * ∑ h₁ : ZMod p, ∑ v : ZMod p, (∑ d : ZMod p, G₂ h₁ v d) ^ 2 := by
      simpa [ZMod.card] using sq_sum₂_mul_le F₁ (fun h₁ v => ∑ d : ZMod p, G₂ h₁ v d)
        fun h₁ v => abs_mul_le_one (hf₁ _) (hf₁ _)
    have hp2 : (0 : ℝ) ≤ (p : ℝ) ^ 2 := sq_nonneg _
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * ∑ h₁ : ZMod p, ∑ v : ZMod p, F₁ h₁ v * ∑ d : ZMod p, G₂ h₁ v d) ^ 2 := hsq
      _ = (p : ℝ) ^ 2 * (∑ h₁ : ZMod p, ∑ v : ZMod p, F₁ h₁ v * ∑ d : ZMod p, G₂ h₁ v d) ^ 2 := by
          ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * (p : ℝ) *
            ∑ h₁ : ZMod p, ∑ v : ZMod p, (∑ d : ZMod p, G₂ h₁ v d) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hp2
      _ = (p : ℝ) ^ 4 * ∑ h₁ : ZMod p, ∑ v : ZMod p, (∑ d : ZMod p, G₂ h₁ v d) ^ 2 := by ring
  let F₂ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ w =>
    f₂ w * f₂ (w + a₂ * h₁) * f₂ (w + b₂ * h₂) * f₂ (w + a₂ * h₁ + b₂ * h₂)
  let G₃ : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ w d =>
    f₃ (w + e₃ * d) * f₃ (w + e₃ * d + a₃ * h₁) *
    f₃ (w + e₃ * d + b₃ * h₂) * f₃ (w + e₃ * d + a₃ * h₁ + b₃ * h₂)
  have hT2_eq : ∑ h₁ : ZMod p, ∑ v : ZMod p, (∑ d : ZMod p, G₂ h₁ v d) ^ 2 =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p, F₂ h₁ h₂ w * ∑ d : ZMod p, G₃ h₁ h₂ w d := by
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    calc ∑ v : ZMod p, (∑ d : ZMod p, G₂ h₁ v d) ^ 2
        = ∑ v : ZMod p, ∑ h₂ : ZMod p, ∑ d : ZMod p, G₂ h₁ v d * G₂ h₁ v (d + h₂) := by
          simp_rw [sq_sum_reindex_add]
      _ = ∑ h₂ : ZMod p, ∑ v : ZMod p, ∑ d : ZMod p, G₂ h₁ v d * G₂ h₁ v (d + h₂) :=
          Finset.sum_comm
      _ = ∑ h₂ : ZMod p, ∑ d : ZMod p, ∑ v : ZMod p, G₂ h₁ v d * G₂ h₁ v (d + h₂) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₂ : ZMod p, ∑ d : ZMod p, ∑ w : ZMod p, F₂ h₁ h₂ w * G₃ h₁ h₂ w d := by
          refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun d _ => ?_
          rw [sum_reindex_sub (b₂ * d)]
          refine Finset.sum_congr rfl fun w _ => ?_
          have m1 : w - b₂ * d + b₂ * d = w := by ring
          have m3 : w - b₂ * d + b₂ * (d + h₂) = w + b₂ * h₂ := by ring
          have m4 : w + b₂ * h₂ + a₂ * h₁ = w + a₂ * h₁ + b₂ * h₂ := by ring
          have m5 : w - b₂ * d + b₃ * d = w + e₃ * d := by dsimp only [b₂, b₃, e₃]; ring
          have m7 : w - b₂ * d + b₃ * (d + h₂) = w + e₃ * d + b₃ * h₂ := by
            dsimp only [b₂, b₃, e₃]; ring
          have m8 : w + e₃ * d + b₃ * h₂ + a₃ * h₁ = w + e₃ * d + a₃ * h₁ + b₃ * h₂ := by ring
          simp only [G₂, F₂, G₃, m1, m3, m4, m5, m7, m8]
          ring
      _ = ∑ h₂ : ZMod p, ∑ w : ZMod p, ∑ d : ZMod p, F₂ h₁ h₂ w * G₃ h₁ h₂ w d := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₂ : ZMod p, ∑ w : ZMod p, F₂ h₁ h₂ w * ∑ d : ZMod p, G₃ h₁ h₂ w d := by
          simp_rw [← Finset.mul_sum]
  have hstep3 : S ^ 8 ≤
      (p : ℝ) ^ 11 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p,
        (∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 := by
    rw [hT2_eq] at hstep2
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ S ^ 4) hstep2 2
    have hF2 : ∀ h₁ h₂ w, |F₂ h₁ h₂ w| ≤ 1 := fun h₁ h₂ w =>
      abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (hf₂ _) (hf₂ _)) (hf₂ _)) (hf₂ _)
    have hcs : (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p,
          F₂ h₁ h₂ w * ∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 ≤
        (p : ℝ) * (p : ℝ) * (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p,
          (∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 := by
      simpa [ZMod.card] using sq_sum₃_mul_le F₂ (fun h₁ h₂ w => ∑ d : ZMod p, G₃ h₁ h₂ w d) hF2
    have hp8 : (0 : ℝ) ≤ (p : ℝ) ^ 8 := by positivity
    calc S ^ 8 = (S ^ 4) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 4 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p,
            F₂ h₁ h₂ w * ∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 := hsq
      _ = (p : ℝ) ^ 8 * (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p,
            F₂ h₁ h₂ w * ∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) * (p : ℝ) * (p : ℝ) *
            ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p, (∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hp8
      _ = (p : ℝ) ^ 11 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p,
            (∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 := by ring
  let K : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun x k₁ k₂ k₃ =>
    f₃ x * f₃ (x + k₁) * f₃ (x + k₂) * f₃ (x + k₁ + k₂) *
    f₃ (x + k₃) * f₃ (x + k₁ + k₃) * f₃ (x + k₂ + k₃) * f₃ (x + k₁ + k₂ + k₃)
  have hT3_inner : ∀ h₁ h₂ : ZMod p,
      ∑ w : ZMod p, (∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 =
      (p : ℝ) * ∑ h₃ : ZMod p, ∑ x : ZMod p, K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃) := by
    intro h₁ h₂
    calc ∑ w : ZMod p, (∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2
        = ∑ w : ZMod p, ∑ h₃ : ZMod p, ∑ d : ZMod p, G₃ h₁ h₂ w d * G₃ h₁ h₂ w (d + h₃) := by
          simp_rw [sq_sum_reindex_add]
      _ = ∑ h₃ : ZMod p, ∑ w : ZMod p, ∑ d : ZMod p, G₃ h₁ h₂ w d * G₃ h₁ h₂ w (d + h₃) :=
          Finset.sum_comm
      _ = ∑ h₃ : ZMod p, ∑ d : ZMod p, ∑ w : ZMod p, G₃ h₁ h₂ w d * G₃ h₁ h₂ w (d + h₃) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₃ : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p, K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃) := by
          refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun d _ => ?_
          rw [sum_reindex_sub (e₃ * d)]
          refine Finset.sum_congr rfl fun x _ => ?_
          have n1 : x - e₃ * d + e₃ * d = x := by ring
          have n5 : x - e₃ * d + e₃ * (d + h₃) = x + e₃ * h₃ := by ring
          have n6 : x + e₃ * h₃ + a₃ * h₁ = x + a₃ * h₁ + e₃ * h₃ := by ring
          have n7 : x + e₃ * h₃ + b₃ * h₂ = x + b₃ * h₂ + e₃ * h₃ := by ring
          have n8 : x + a₃ * h₁ + e₃ * h₃ + b₃ * h₂ = x + a₃ * h₁ + b₃ * h₂ + e₃ * h₃ := by ring
          simp only [G₃, K, n1, n5, n6, n7, n8]
          ring
      _ = ∑ h₃ : ZMod p, (p : ℝ) * ∑ x : ZMod p, K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃) := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          simp [ZMod.card]
      _ = (p : ℝ) * ∑ h₃ : ZMod p, ∑ x : ZMod p, K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃) := by
          rw [← Finset.mul_sum]
  have ha₃ : a₃ ≠ 0 := sub_ne_zero.mpr hc03.symm
  have hb₃ : b₃ ≠ 0 := sub_ne_zero.mpr hc13.symm
  have he₃ : e₃ ≠ 0 := sub_ne_zero.mpr hc23.symm
  have hT3_eq : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ w : ZMod p, (∑ d : ZMod p, G₃ h₁ h₂ w d) ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, K x h₁ h₂ h₃ := by
    simp_rw [hT3_inner, ← Finset.mul_sum]
    congr 1
    calc ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
            K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃)
        = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
            K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃) := Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, K x h₁ h₂ h₃ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, K x (a₃ * h₁) (b₃ * h₂) (e₃ * h₃)
              = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, K x (a₃ * h₁) (b₃ * h₂) h₃ := by
                refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
                exact sum_reindex_mul he₃ (fun k₃ => K x (a₃ * h₁) (b₃ * h₂) k₃)
            _ = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, K x (a₃ * h₁) h₂ h₃ := by
                refine Finset.sum_congr rfl fun h₁ _ => ?_
                exact sum_reindex_mul hb₃ (fun k₂ => ∑ h₃ : ZMod p, K x (a₃ * h₁) k₂ h₃)
            _ = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, K x h₁ h₂ h₃ :=
                sum_reindex_mul ha₃ (fun k₁ => ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, K x k₁ h₂ h₃)
  rw [hT3_eq] at hstep3
  calc S ^ 8
      ≤ (p : ℝ) ^ 11 * ((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          K x h₁ h₂ h₃) := hstep3
    _ = (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          K x h₁ h₂ h₃ := by ring

lemma natCast_eq_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

lemma zmod_natCast_ne (p a b : ℕ) (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) :=
  fun h => hne (natCast_eq_of_lt ha hb h)

lemma pow_eight_eq_abs_pow_eight (t : ℝ) : t ^ 8 = |t| ^ 8 := by
  calc t ^ 8 = (t ^ 2) ^ 4 := by ring
    _ = (|t| ^ 2) ^ 4 := by rw [sq_abs]
    _ = |t| ^ 8 := by ring

lemma pow_eight_add_four_le {a b c d M : ℝ}
    (ha : a ^ 8 ≤ M) (hb : b ^ 8 ≤ M) (hc : c ^ 8 ≤ M) (hd : d ^ 8 ≤ M) :
    (a + b + c + d) ^ 8 ≤ 4 ^ 8 * M := by
  set m : ℝ := max (max |a| |b|) (max |c| |d|) with hm_def
  have hma : |a| ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmb : |b| ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmc : |c| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmd : |d| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have habs : |a + b + c + d| ≤ 4 * m := by
    have h1 := abs_add_le (a + b + c) d
    have h2 := abs_add_le (a + b) c
    have h3 := abs_add_le a b
    linarith
  have hm8 : m ^ 8 ≤ M := by
    rcases max_choice (max |a| |b|) (max |c| |d|) with hL | hR
    · rcases max_choice |a| |b| with ha' | hb'
      · rw [hm_def, hL, ha', ← pow_eight_eq_abs_pow_eight]; exact ha
      · rw [hm_def, hL, hb', ← pow_eight_eq_abs_pow_eight]; exact hb
    · rcases max_choice |c| |d| with hc' | hd'
      · rw [hm_def, hR, hc', ← pow_eight_eq_abs_pow_eight]; exact hc
      · rw [hm_def, hR, hd', ← pow_eight_eq_abs_pow_eight]; exact hd
  calc (a + b + c + d) ^ 8
      = |a + b + c + d| ^ 8 := pow_eight_eq_abs_pow_eight _
    _ ≤ (4 * m) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) habs 8
    _ = 4 ^ 8 * m ^ 8 := by ring
    _ ≤ 4 ^ 8 * M := mul_le_mul_of_nonneg_left hm8 (by positivity)

lemma gowers_u3_lower_bound {p : ℕ} [Fact p.Prime] (hp4 : 4 < p)
    (E : Finset (ZMod p))
    (hno : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E)
    (hα2 : 2 ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ 3) :
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (α ^ 4 / 8) ^ 8 * (p : ℝ) ^ 4 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  intro α f
  have hno4 : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ E ∧ x + d ∈ E ∧ x + 2 * d ∈ E ∧ x + 3 * d ∈ E := by
    rintro ⟨x, d, hd, h0, h1, h2, h3⟩
    refine hno ⟨x, d, hd, fun i hi => ?_⟩
    interval_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hE_le_p : (E.card : ℝ) ≤ (p : ℝ) := by
    have hcard : E.card ≤ p := (Finset.card_le_univ E).trans_eq (ZMod.card p)
    exact_mod_cast hcard
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := (div_le_one hp_pos).mpr hE_le_p
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  have hg_bdd : ∀ x : ZMod p, |g x| ≤ 1 := by
    intro x; by_cases hx : x ∈ E <;> simp [g, hx]
  have hα_bdd : ∀ _ : ZMod p, |α| ≤ 1 := by
    intro _; rw [abs_of_nonneg hα_nonneg]; exact hα_le_one
  have hsum_g :
      ∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) =
        (p : ℝ) * α := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · by_cases hx : x ∈ E <;> simp [g, hx]
      · intro d _ hd
        by_cases h0 : x ∈ E
        · by_cases h1 : x + d ∈ E
          · by_cases h2' : x + 2 * d ∈ E
            · by_cases h3 : x + 3 * d ∈ E
              · exact (hno4 ⟨x, d, hd, h0, h1, h2', h3⟩).elim
              · simp [g, h3]
            · simp [g, h2']
          · simp [g, h1]
        · simp [g, h0]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    simp_rw [hinner]
    have hsg : ∑ x : ZMod p, g x = (E.card : ℝ) := by simp [g]
    rw [hsg]
    dsimp only [α]
    field_simp
  have hsum_α : ∑ _x : ZMod p, ∑ _d : ZMod p, (α * α * α * α) = (p : ℝ) ^ 2 * α ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  let T₀ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * f (x + 0 * d)
  let T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * g (x + 2 * d) * g (x + 3 * d) * f (x + 1 * d)
  let T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * g (x + 3 * d) * f (x + 2 * d)
  let T₃ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * α * f (x + 3 * d)
  have htele : (p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4 = T₀ + T₁ + T₂ + T₃ := by
    rw [← hsum_g, ← hsum_α]
    simp only [T₀, T₁, T₂, T₃, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [f, g, zero_mul, add_zero, one_mul]
    ring
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h02 : (0 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 0 2 (by omega) (by omega) (by decide)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 0 3 (by omega) (by omega) (by decide)
  have h12 : (1 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 1 2 (by omega) (by omega) (by decide)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 1 3 (by omega) (by omega) (by decide)
  have h23 : (2 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 2 3 (by omega) (by omega) (by decide)
  set U : ℝ :=
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hT0 : T₀ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    gowers_u3_gvn p 1 2 3 0 h01.symm h02.symm h03.symm g g g f hg_bdd hg_bdd hg_bdd
  have hT1 : T₁ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    gowers_u3_gvn p 0 2 3 1 h01 h12.symm h13.symm (fun _ => α) g g f hα_bdd hg_bdd hg_bdd
  have hT2 : T₂ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    gowers_u3_gvn p 0 1 3 2 h02 h12 h23.symm (fun _ => α) (fun _ => α) g f hα_bdd hα_bdd hg_bdd
  have hT3 : T₃ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    gowers_u3_gvn p 0 1 2 3 h03 h13 h23 (fun _ => α) (fun _ => α) (fun _ => α) f
      hα_bdd hα_bdd hα_bdd
  have hsum8 : ((p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) := by
    have hneg : ((p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α) ^ 8 = (T₀ + T₁ + T₂ + T₃) ^ 8 := by
      rw [← htele]; ring
    rw [hneg]
    exact pow_eight_add_four_le hT0 hT1 hT2 hT3
  have hhalf : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ (p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α := by
    have hpa : 0 ≤ (p : ℝ) * α / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hα2 hpa
    have hlhs : 2 * ((p : ℝ) * α / 2) = (p : ℝ) * α := by ring
    have hrhs : (p : ℝ) * α ^ 3 * ((p : ℝ) * α / 2) = (p : ℝ) ^ 2 * α ^ 4 / 2 := by ring
    linarith
  have hlow : ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) :=
    (pow_le_pow_left₀ (by positivity) hhalf 8).trans hsum8
  have hfac :
      ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 =
        (4 ^ 8 * (p : ℝ) ^ 12) * ((α ^ 4 / 8) ^ 8 * (p : ℝ) ^ 4) := by ring
  have hfacR : 4 ^ 8 * ((p : ℝ) ^ 12 * U) = (4 ^ 8 * (p : ℝ) ^ 12) * U := by ring
  rw [hfac, hfacR] at hlow
  exact le_of_mul_le_mul_left hlow (by positivity)

lemma log_ge_one_of_ge_three {p : ℕ} (hp : 3 ≤ p) : 1 ≤ Real.log (p : ℝ) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith)

lemma exists_density_threshold (P1 : ℕ) {C c ε' : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hε'half : ε' ≤ 1 / 2) :
    ∃ P2 : ℕ, P1 ≤ P2 ∧ 5 ≤ P2 ∧
      ∀ p : ℕ, P2 ≤ p → 2 ≤ (p : ℝ) * (C * Real.exp (-c * Real.log (p : ℝ) ^ ε')) ^ 3 := by
  set M : ℝ := max 0 (Real.log (2 / C ^ 3))
  set B : ℝ := 3 * c + M + 1
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMlog : Real.log (2 / C ^ 3) ≤ M := le_max_right _ _
  have hB1 : 1 ≤ B := by linarith
  refine ⟨max (max P1 5) (Nat.ceil (Real.exp (B ^ 2))),
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro p hp
  have hp5 : 5 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hceil_le : Nat.ceil (Real.exp (B ^ 2)) ≤ p := le_trans (le_max_right _ _) hp
  have hexp_le : Real.exp (B ^ 2) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  set u : ℝ := Real.log (p : ℝ)
  have hB2_le_u : B ^ 2 ≤ u := by
    calc B ^ 2 = Real.log (Real.exp (B ^ 2)) := (Real.log_exp _).symm
      _ ≤ u := Real.log_le_log (Real.exp_pos _) hexp_le
  have hu1 : 1 ≤ u := le_trans (by nlinarith) hB2_le_u
  have hu0 : 0 < u := by linarith
  set s : ℝ := u ^ (1 / 2 : ℝ) with hs_def
  have hs0 : 0 ≤ s := Real.rpow_nonneg hu0.le _
  have hss : s * s = u := by
    rw [hs_def, ← Real.rpow_add hu0]
    norm_num
  have hB_le_s : B ≤ s := by nlinarith
  have hs1 : 1 ≤ s := le_trans hB1 hB_le_s
  have hu_pow : u ^ ε' ≤ s := Real.rpow_le_rpow_of_exponent_le hu1 hε'half
  have hlog_ineq : Real.log (2 / C ^ 3) + 3 * c * u ^ ε' ≤ u := by
    have hMs : M ≤ M * s := by nlinarith
    have hcs : 3 * c * u ^ ε' ≤ 3 * c * s := by nlinarith
    have hBs : B * s ≤ s * s := by nlinarith
    linarith
  have hexp : (2 / C ^ 3) * Real.exp (3 * c * u ^ ε') ≤ (p : ℝ) := by
    have h := Real.exp_le_exp.mpr hlog_ineq
    rwa [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 2 / C ^ 3),
      Real.exp_log hp_pos] at h
  have hpow3 : (C * Real.exp (-c * u ^ ε')) ^ 3 = C ^ 3 * Real.exp (-3 * c * u ^ ε') := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hmul := mul_le_mul_of_nonneg_right hexp
    (show (0 : ℝ) ≤ C ^ 3 * Real.exp (-3 * c * u ^ ε') by positivity)
  have hlhs :
      (2 / C ^ 3) * Real.exp (3 * c * u ^ ε') * (C ^ 3 * Real.exp (-3 * c * u ^ ε')) = 2 := by
    have hC3 : C ^ 3 ≠ 0 := by positivity
    have hexp_cancel : Real.exp (3 * c * u ^ ε') * Real.exp (-3 * c * u ^ ε') = 1 := by
      rw [← Real.exp_add]; simp
    calc (2 / C ^ 3) * Real.exp (3 * c * u ^ ε') * (C ^ 3 * Real.exp (-3 * c * u ^ ε'))
        = ((2 / C ^ 3) * C ^ 3) * (Real.exp (3 * c * u ^ ε') * Real.exp (-3 * c * u ^ ε')) := by
          ring
      _ = 2 * 1 := by rw [div_mul_cancel₀ _ hC3, hexp_cancel]
      _ = 2 := by ring
  rw [hlhs, ← hpow3] at hmul
  exact hmul

lemma bsg_graph_extraction {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ} {η : ℝ}
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (h3 : H3)
    (Γ : Finset (ZMod p × ZMod p))
    (hΓ_spec : ∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤
      ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
    (hΓ_fib : ∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η)
    (hΓ_card_lo : (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ))
    (hΓ_en : (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    ∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      (∀ h ∈ H, (η / 2) * (p : ℝ) ^ 2 ≤
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
      (η ^ 9 / 4096) * (p : ℝ) ≤ (H.card : ℝ) ∧
      let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
      (((A ×ˢ A).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 95 / η ^ 71) * (A.card : ℝ) := by
  have hp_fact : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp_fact.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_fact.out.pos
  have hΓ_ne : Γ.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (Γ.card : ℝ) := lt_of_lt_of_le (by positivity) hΓ_card_lo
    exact_mod_cast hpos
  have hΓ_card_hi : (Γ.card : ℝ) ≤ (2 / η) * (p : ℝ) := by
    have hfib_sum : Γ.card = ∑ h : ZMod p, (Γ.filter (fun u => u.1 = h)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Γ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    calc (Γ.card : ℝ)
        = ∑ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) := by
          exact_mod_cast hfib_sum
      _ ≤ ∑ _h : ZMod p, (2 / η) := Finset.sum_le_sum fun h _ => hΓ_fib h
      _ = (p : ℝ) * (2 / η) := by simp [ZMod.card]
      _ = (2 / η) * (p : ℝ) := by ring
  set c₀ : ℝ := η ^ 7 / 128
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    have hη7 : η ^ 7 ≤ 1 := pow_le_one₀ hη_pos.le hη_le1
    dsimp only [c₀]
    linarith
  have hE_c0 : c₀ * (Γ.card : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    have hΓ3 : (Γ.card : ℝ) ^ 3 ≤ ((2 / η) * (p : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hΓ_card_hi 3
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hcalc : c₀ * ((2 / η) * (p : ℝ)) ^ 3 = (η ^ 4 / 16) * (p : ℝ) ^ 3 := by
      dsimp only [c₀]
      field_simp
      ring
    calc c₀ * (Γ.card : ℝ) ^ 3
        ≤ c₀ * ((2 / η) * (p : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left hΓ3 hc₀_pos.le
      _ = (η ^ 4 / 16) * (p : ℝ) ^ 3 := hcalc
      _ ≤ _ := hΓ_en
  obtain ⟨A', hA'_sub, hA'_card, hA'_diff⟩ := h3 (ZMod p × ZMod p) Γ c₀ hΓ_ne hc₀_pos hc₀_le1 hE_c0
  let H : Finset (ZMod p) := A'.image Prod.fst
  have hex_y : ∀ h : ZMod p, h ∈ H → ∃ y : ZMod p, (h, y) ∈ A' := by
    intro h hh
    obtain ⟨⟨h', y⟩, huA', hu1⟩ := Finset.mem_image.mp hh
    dsimp only at hu1
    subst hu1
    exact ⟨y, huA'⟩
  let ξ : ZMod p → ZMod p := fun h =>
    if hh : h ∈ H then Classical.choose (hex_y h hh) else 0
  have hξ_mem : ∀ h ∈ H, (h, ξ h) ∈ A' := by
    intro h hh
    simp only [ξ, dif_pos hh]
    exact Classical.choose_spec (hex_y h hh)
  have hA'_le_H : (A'.card : ℝ) ≤ (2 / η) * (H.card : ℝ) := by
    have hfib_sum : A'.card = ∑ h ∈ H, (A'.filter (fun u => u.1 = h)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A') (t := H)
        (fun u hu => Finset.mem_image_of_mem Prod.fst hu)
    calc (A'.card : ℝ)
        = ∑ h ∈ H, ((A'.filter (fun u => u.1 = h)).card : ℝ) := by exact_mod_cast hfib_sum
      _ ≤ ∑ h ∈ H, ((Γ.filter (fun u => u.1 = h)).card : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)
      _ ≤ ∑ _h ∈ H, (2 / η) := Finset.sum_le_sum fun h _ => hΓ_fib h
      _ = (H.card : ℝ) * (2 / η) := by simp
      _ = (2 / η) * (H.card : ℝ) := by ring
  refine ⟨H, ξ, ?_, ?_, ?_⟩
  · intro h hh
    exact hΓ_spec (h, ξ h) (hA'_sub (hξ_mem h hh))
  · have hA'_lo : (η ^ 8 / 2048) * (p : ℝ) ≤ (A'.card : ℝ) := by
      calc (η ^ 8 / 2048) * (p : ℝ)
          = (c₀ / 8) * ((η / 2) * (p : ℝ)) := by dsimp only [c₀]; ring
        _ ≤ (c₀ / 8) * (Γ.card : ℝ) :=
            mul_le_mul_of_nonneg_left hΓ_card_lo (by positivity)
        _ ≤ (A'.card : ℝ) := hA'_card
    have hmul := mul_le_mul_of_nonneg_left (hA'_lo.trans hA'_le_H)
      (show (0 : ℝ) ≤ η / 2 by positivity)
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hlhs : (η / 2) * ((η ^ 8 / 2048) * (p : ℝ)) = (η ^ 9 / 4096) * (p : ℝ) := by ring
    have hrhs : (η / 2) * ((2 / η) * (H.card : ℝ)) = (H.card : ℝ) := by
      field_simp
    rwa [hlhs, hrhs] at hmul
  · dsimp only
    let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
    have hA_sub : A ⊆ A' := by
      intro u hu
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hu
      exact hξ_mem h hh
    have hA_card : A.card = H.card := by
      apply Finset.card_image_of_injective
      intro h₁ h₂ heq
      exact (Prod.mk.inj heq).1
    have hdiff_le :
        (((A ×ˢ A).image (fun q => q.1 - q.2)).card : ℝ) ≤
          (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.image_subset_image (Finset.product_subset_product hA_sub hA_sub))
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hconst : ((2 : ℝ) ^ 24 / c₀ ^ 10) * (2 / η) = (2 : ℝ) ^ 95 / η ^ 71 := by
      dsimp only [c₀]
      field_simp
      ring
    calc (((A ×ˢ A).image (fun q => q.1 - q.2)).card : ℝ)
        ≤ (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) := hdiff_le
      _ ≤ ((2 : ℝ) ^ 24 / c₀ ^ 10) * (A'.card : ℝ) := hA'_diff
      _ ≤ ((2 : ℝ) ^ 24 / c₀ ^ 10) * ((2 / η) * (H.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hA'_le_H (by positivity)
      _ = (((2 : ℝ) ^ 24 / c₀ ^ 10) * (2 / η)) * (H.card : ℝ) := by ring
      _ = ((2 : ℝ) ^ 95 / η ^ 71) * (A.card : ℝ) := by rw [hconst, hA_card]

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨C, c, ε, hC, hc, hε, hP⟩ := h1
  obtain ⟨P1, hP1⟩ := Filter.eventually_atTop.mp hP
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨P2, hP1_le_P2, h5_le_P2, hthresh⟩ := exists_density_threshold P1 hC hc hε'_half
  set C' : ℝ := max C (Real.exp (c * Real.log (P2 : ℝ) ^ ε'))
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  have hC_le_C' : C ≤ C' := le_max_left _ _
  have hexpP2_le_C' : Real.exp (c * Real.log (P2 : ℝ) ^ ε') ≤ C' := le_max_right _ _
  refine ⟨C', c, ε', hC'_pos, hc, hε'_pos, fun p hp_prime hp3 E hfree => ?_⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hE_le_p : (E.card : ℝ) ≤ (p : ℝ) := by
    have hcard : E.card ≤ p := (Finset.card_le_univ E).trans_eq (ZMod.card p)
    exact_mod_cast hcard
  by_cases hp_lt : p < P2
  · have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := log_ge_one_of_ge_three hp3
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (P2 : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_lt.le)
    have hpow_le : Real.log (p : ℝ) ^ ε' ≤ Real.log (P2 : ℝ) ^ ε' :=
      Real.rpow_le_rpow (by linarith) hlogp_le hε'_pos.le
    have hexp_ge : Real.exp (c * Real.log (p : ℝ) ^ ε') ≤ C' :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans hexpP2_le_C'
    have h1_le : (1 : ℝ) ≤ C' * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
      have hmul := mul_le_mul_of_nonneg_right hexp_ge
        (Real.exp_pos (-c * Real.log (p : ℝ) ^ ε')).le
      rw [← Real.exp_add] at hmul
      simpa using hmul
    calc (E.card : ℝ) ≤ (p : ℝ) := hE_le_p
      _ = (p : ℝ) * 1 := by ring
      _ ≤ (p : ℝ) * (C' * Real.exp (-c * Real.log (p : ℝ) ^ ε')) :=
          mul_le_mul_of_nonneg_left h1_le hp_pos.le
      _ = C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by ring
  · push Not at hp_lt
    by_contra hgt
    push Not at hgt
    have hpP1 : P1 ≤ p := le_trans hP1_le_P2 hp_lt
    have hp4 : 4 < p := by omega
    have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := log_ge_one_of_ge_three hp3
    have hpow_le_ε : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hlogp_ge1 hε'_le_ε
    have hexp_le :
        Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (p : ℝ) ^ ε') :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hdens_H1 : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) := by
      calc C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)
          ≤ C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC_le_C' hp_pos.le) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ < (E.card : ℝ) := hgt
    set α : ℝ := (E.card : ℝ) / (p : ℝ)
    have hα_gt : C * Real.exp (-c * Real.log (p : ℝ) ^ ε') < α := by
      dsimp only [α]
      rw [lt_div_iff₀ hp_pos]
      calc C * Real.exp (-c * Real.log (p : ℝ) ^ ε') * (p : ℝ)
          = C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by ring
        _ ≤ C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le_C' hp_pos.le)
              (Real.exp_pos _).le
        _ < (E.card : ℝ) := hgt
    have hα_pos : 0 < α := lt_trans (by positivity) hα_gt
    have hα_le1 : α ≤ 1 := (div_le_one hp_pos).mpr hE_le_p
    have hα2 : 2 ≤ (p : ℝ) * α ^ 3 := by
      have hpow : (C * Real.exp (-c * Real.log (p : ℝ) ^ ε')) ^ 3 ≤ α ^ 3 :=
        pow_le_pow_left₀ (by positivity) hα_gt.le 3
      exact (hthresh p hp_lt).trans (mul_le_mul_of_nonneg_left hpow hp_pos.le)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    have hf_bdd : ∀ x : ZMod p, |f x| ≤ 1 := by
      intro x
      by_cases hx : x ∈ E
      · simp only [f, if_pos hx, abs_le]
        constructor <;> linarith
      · simp only [f, if_neg hx, abs_le]
        constructor <;> linarith
    set η : ℝ := (α ^ 4 / 8) ^ 8
    have hη_pos : 0 < η := by positivity
    have hη_le1 : η ≤ 1 := by
      have hα4 : α ^ 4 ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
      have hbase : α ^ 4 / 8 ≤ 1 := by linarith
      exact pow_le_one₀ (by positivity) hbase
    have hU3 := gowers_u3_lower_bound hp4 E hfree hα2
    obtain ⟨Γ, hΓ_spec, hΓ_fib, hΓ_card_lo, hΓ_en⟩ := h2 p f η hf_bdd hη_pos hU3
    have hgraph := bsg_graph_extraction hη_pos hη_le1 h3 Γ hΓ_spec hΓ_fib hΓ_card_lo hΓ_en
    exact hfree (hP1 p hpP1 E hdens_H1 hgraph)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# General Gowers U^{k-1} + Popular Iterated-Derivative Additive Energy + BSG/Plunnecke-Ruzsa reduction for k >= 5

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1.H2`
(stretched-exponential prime-cyclic `k`-AP-free density bound for all `k >= 5`)
using our internal general Gowers `U^s` generalized von Neumann theorem and `k`-AP telescoping to:
- `H1`: deriving a nontrivial `k`-AP from a large family of iterated derivatives whose phase
  correlations admit a dense graph `A` with small `|(A + A) - (A + A)|`;
- `H2`: general Gowers `U^s` cube-sum lower bound to popular `(s - 3)`-fold iterated-derivative
  additive energy (`s >= 3`);
- `H3`: Balog-Szemeredi-Gowers + Plunnecke-Ruzsa `|(A' + A') - (A' + A')|` bound in any
  `AddCommGroup`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η₀ : ℝ := (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) / 2
      C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ H_out : Finset (Fin (k - 4) → ZMod p),
        η₀ * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
        ∀ h' ∈ H_out,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
          ∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
            (∀ h ∈ H, (η₀ / 2) * (p : ℝ) ^ 2 ≤
              ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
            (η₀ ^ 9 / 4096) * (p : ℝ) ≤ (H.card : ℝ) ∧
            let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
            ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
              (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
              ((2 : ℝ) ^ 377 / η₀ ^ 281) * (A.card : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

def H2 : Prop :=
  ∀ (s : ℕ), 3 ≤ s → ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 < η →
    η * (p : ℝ) ^ (s + 1) ≤
      ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
        ∏ ω : Fin s → Bool, f (x + ∑ r : Fin s, if ω r then h r else 0) →
    ∃ H_out : Finset (Fin (s - 3) → ZMod p),
      (η / 2) * (p : ℝ) ^ (s - 3) ≤ (H_out.card : ℝ) ∧
      ∀ h' ∈ H_out,
        let F : ZMod p → ℝ := fun x =>
          ∏ ω : Fin (s - 3) → Bool, f (x + ∑ r : Fin (s - 3), if ω r then h' r else 0)
        ∃ Γ : Finset (ZMod p × ZMod p),
          (∀ u ∈ Γ, (η / 4) * (p : ℝ) ^ 2 ≤
            ‖∑ x : ZMod p, ((F x * F (x + u.1) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
          (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 4 / η) ∧
          (η / 4) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
          ((η / 2) ^ 4 / 16) * (p : ℝ) ^ 3 ≤
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
              (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)

def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (c : ℝ),
    A.Nonempty → 0 < c → c ≤ 1 →
    c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) →
    ∃ A' : Finset G, A' ⊆ A ∧
      (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
        (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 96 / c ^ 40) * (A'.card : ℝ)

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

lemma cube_sum_one {G : Type*} [AddCommGroup G] [Fintype G] (F : G → ℝ) (x : G) :
    ∑ h₀ : G, F x * F (x + h₀) =
      ∑ h : Fin 1 → G, ∏ ω : Fin 1 → Bool, F (x + ∑ j : Fin 1, if ω j then h j else 0) := by
  let eG : G ≃ (Fin 1 → G) := (Equiv.funUnique (Fin 1) G).symm
  let eB : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  refine Fintype.sum_equiv eG _ _ fun h₀ => ?_
  have hprod : (∏ ω : Fin 1 → Bool, F (x + ∑ j : Fin 1, if ω j then eG h₀ j else 0)) =
      ∏ b : Bool, F (x + ∑ j : Fin 1, if eB b j then eG h₀ j else 0) :=
    (Fintype.prod_equiv eB _ _ fun _ => rfl).symm
  rw [hprod, Fintype.prod_bool]
  simp [eG, eB, mul_comm]

lemma cube_sum_succ {G : Type*} [AddCommGroup G] [Fintype G]
    (m : ℕ) (F : G → ℝ) (x : G) :
    ∑ h₀ : G, ∑ h : Fin m → G,
      ∏ ω : Fin m → Bool,
        (F (x + ∑ j : Fin m, if ω j then h j else 0) *
          F ((x + ∑ j : Fin m, if ω j then h j else 0) + h₀)) =
    ∑ h : Fin (m + 1) → G,
      ∏ ω : Fin (m + 1) → Bool,
        F (x + ∑ j : Fin (m + 1), if ω j then h j else 0) := by
  let eG : (G × (Fin m → G)) ≃ (Fin (m + 1) → G) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, fun j => g j.succ)
      left_inv := fun p => by
        ext
        · rfl
        · rfl
      right_inv := fun g => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp }
  let eB : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, fun j => g j.succ)
      left_inv := fun p => by
        ext
        · rfl
        · rfl
      right_inv := fun g => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eG _ _ fun ⟨h₀, h⟩ => ?_
  have hprod :
      (∏ ω : Fin (m + 1) → Bool,
        F (x + ∑ j : Fin (m + 1), if ω j then eG (h₀, h) j else 0)) =
      ∏ q : Bool × (Fin m → Bool),
        F (x + ∑ j : Fin (m + 1), if eB q j then eG (h₀, h) j else 0) :=
    (Fintype.prod_equiv eB _ _ fun _ => rfl).symm
  rw [hprod, Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib]
  rw [mul_comm (∏ ω : Fin m → Bool, F (x + ∑ j : Fin m, if ω j then h j else 0))]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ j : Fin (m + 1), if eB (true, ω) j then eG (h₀, h) j else 0) =
        h₀ + ∑ j : Fin m, if ω j then h j else 0 := by
      rw [Fin.sum_univ_succ]
      simp [eB, eG]
    rw [hsum]
    congr 1
    abel
  · refine Finset.prod_congr rfl fun ω _ => ?_
    have hsum : (∑ j : Fin (m + 1), if eB (false, ω) j then eG (h₀, h) j else 0) =
        ∑ j : Fin m, if ω j then h j else 0 := by
      rw [Fin.sum_univ_succ]
      simp [eB, eG]
    rw [hsum]

lemma gowers_gvn_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
      (c : Fin (n + 2) → ZMod p), Function.Injective c →
      ∀ (f : Fin (n + 2) → ι → ZMod p → ℝ),
        (∀ (i : Fin (n + 2)), i.1 < n + 1 → ∀ γ x, |f i γ x| ≤ 1) →
        (∑ γ : ι, ∑ x : ZMod p, ∑ d : ZMod p,
          ∏ i : Fin (n + 2), f i γ (x + c i * d)) ^ (2 ^ (n + 1)) ≤
        (Fintype.card ι : ℝ) ^ (2 ^ (n + 1) - 1) * (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
          ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
            ∏ ω : Fin (n + 1) → Bool,
              f (Fin.last (n + 1)) γ (x + ∑ j : Fin (n + 1), if ω j then h j else 0) := by
  intro n
  induction n with
  | zero =>
    intro ι _ p hp c hc f hf
    have : NeZero p := ⟨hp.out.ne_zero⟩
    let a : ZMod p := c 1 - c 0
    have ha : a ≠ 0 := by
      intro h0
      have hce : c 1 = c 0 := sub_eq_zero.mp h0
      exact Fin.succ_ne_zero 0 (hc hce)
    have hS : (∑ γ : ι, ∑ x : ZMod p, ∑ d : ZMod p,
          ∏ i : Fin 2, f i γ (x + c i * d)) =
        ∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin 2, f i γ (x + c i * d)
          = ∑ d : ZMod p, ∑ x : ZMod p, f 0 γ (x + c 0 * d) * f 1 γ (x + c 1 * d) := by
            rw [Finset.sum_comm]
            simp [Fin.prod_univ_two]
        _ = ∑ d : ZMod p, ∑ u : ZMod p, f 0 γ u * f 1 γ (u + a * d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [sum_reindex_sub (c 0 * d)]
            refine Finset.sum_congr rfl fun u _ => ?_
            have h0 : u - c 0 * d + c 0 * d = u := by ring
            have h1 : u - c 0 * d + c 1 * d = u + a * d := by dsimp only [a]; ring
            rw [h0, h1]
        _ = ∑ u : ZMod p, ∑ d : ZMod p, f 0 γ u * f 1 γ (u + a * d) := Finset.sum_comm
        _ = ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d) := by
            simp_rw [← Finset.mul_sum]
    have hcs : (∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 ≤
        (Fintype.card ι : ℝ) * (p : ℝ) *
          ∑ γ : ι, ∑ u : ZMod p, (∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 := by
      simpa [ZMod.card] using sq_sum₂_mul_le (f 0)
        (fun γ u => ∑ d : ZMod p, f 1 γ (u + a * d))
        (fun γ u => hf 0 (by simp) γ u)
    have hrhs : ∀ γ : ι,
        ∑ u : ZMod p, (∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 =
        (p : ℝ) * ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
          ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0) := by
      intro γ
      calc ∑ u : ZMod p, (∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2
          = ∑ u : ZMod p, ∑ h₀ : ZMod p, ∑ d : ZMod p,
              f 1 γ (u + a * d) * f 1 γ (u + a * (d + h₀)) := by
            simp_rw [sq_sum_reindex_add]
        _ = ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
              f 1 γ (u + a * d) * f 1 γ (u + a * (d + h₀)) := Finset.sum_comm
        _ = ∑ h₀ : ZMod p, ∑ d : ZMod p, ∑ u : ZMod p,
              f 1 γ (u + a * d) * f 1 γ (u + a * (d + h₀)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₀ : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p,
              f 1 γ x * f 1 γ (x + a * h₀) := by
            refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun d _ => ?_
            rw [sum_reindex_sub (a * d)]
            refine Finset.sum_congr rfl fun x _ => ?_
            have k1 : x - a * d + a * d = x := by ring
            have k2 : x - a * d + a * (d + h₀) = x + a * h₀ := by ring
            rw [k1, k2]
        _ = ∑ h₀ : ZMod p, (p : ℝ) * ∑ x : ZMod p, f 1 γ x * f 1 γ (x + a * h₀) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            simp [ZMod.card]
        _ = (p : ℝ) * ∑ h₀ : ZMod p, ∑ x : ZMod p, f 1 γ x * f 1 γ (x + a * h₀) := by
            rw [← Finset.mul_sum]
        _ = (p : ℝ) * ∑ x : ZMod p, ∑ h₀ : ZMod p, f 1 γ x * f 1 γ (x + a * h₀) := by
            rw [Finset.sum_comm]
        _ = (p : ℝ) * ∑ x : ZMod p, ∑ h₀ : ZMod p, f 1 γ x * f 1 γ (x + h₀) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            exact sum_reindex_mul ha (fun k => f 1 γ x * f 1 γ (x + k))
        _ = (p : ℝ) * ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
              ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => cube_sum_one (f 1 γ) x
    rw [hS]
    simp_rw [hrhs, ← Finset.mul_sum] at hcs
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast]
    calc (∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d)) ^ (2 ^ 1)
        = (∑ γ : ι, ∑ u : ZMod p, f 0 γ u * ∑ d : ZMod p, f 1 γ (u + a * d)) ^ 2 := by norm_num
      _ ≤ (Fintype.card ι : ℝ) * (p : ℝ) * ((p : ℝ) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
              ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0)) := hcs
      _ = (Fintype.card ι : ℝ) ^ (2 ^ 1 - 1) * (p : ℝ) ^ (2 ^ 2 - 2) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
              ∏ ω : Fin 1 → Bool, f 1 γ (x + ∑ j : Fin 1, if ω j then h j else 0) := by ring
  | succ n ih =>
    intro ι _ p hp c hc f hf
    have : NeZero p := ⟨hp.out.ne_zero⟩
    let c' : Fin (n + 2) → ZMod p := fun i => c i.succ - c 0
    have hc' : Function.Injective c' := by
      intro i j hij
      have hce : c i.succ = c j.succ := sub_left_inj.mp hij
      exact Fin.succ_injective _ (hc hce)
    let f' : Fin (n + 2) → (ι × ZMod p) → ZMod p → ℝ := fun i q y =>
      f i.succ q.1 y * f i.succ q.1 (y + c' i * q.2)
    have hf' : ∀ (i : Fin (n + 2)), i.1 < n + 1 → ∀ q y, |f' i q y| ≤ 1 := by
      intro i hi q y
      exact abs_mul_le_one
        (hf i.succ (by simp; omega) q.1 y)
        (hf i.succ (by simp; omega) q.1 (y + c' i * q.2))
    let S : ℝ := ∑ γ : ι, ∑ x : ZMod p, ∑ d : ZMod p,
      ∏ i : Fin (n + 3), f i γ (x + c i * d)
    let T : ℝ := ∑ q : ι × ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
      ∏ i : Fin (n + 2), f' i q (u + c' i * d)
    have hS : S = ∑ γ : ι, ∑ u : ZMod p, f 0 γ u *
        ∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 3), f i γ (x + c i * d)
          = ∑ d : ZMod p, ∑ x : ZMod p,
              f 0 γ (x + c 0 * d) * ∏ i : Fin (n + 2), f i.succ γ (x + c i.succ * d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Fin.prod_univ_succ _
        _ = ∑ d : ZMod p, ∑ u : ZMod p,
              f 0 γ u * ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [sum_reindex_sub (c 0 * d)]
            refine Finset.sum_congr rfl fun u _ => ?_
            have h0 : u - c 0 * d + c 0 * d = u := by ring
            rw [h0]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi : u - c 0 * d + c i.succ * d = u + c' i * d := by dsimp only [c']; ring
            rw [hi]
        _ = ∑ u : ZMod p, ∑ d : ZMod p,
              f 0 γ u * ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := Finset.sum_comm
        _ = ∑ u : ZMod p, f 0 γ u *
              ∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d) := by
            simp_rw [← Finset.mul_sum]
    have hT : (∑ γ : ι, ∑ u : ZMod p,
          (∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) ^ 2) = T := by
      dsimp only [T]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ => ?_
      calc ∑ u : ZMod p, (∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) ^ 2
          = ∑ u : ZMod p, ∑ h₀ : ZMod p, ∑ d : ZMod p,
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) *
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * (d + h₀))) := by
            simp_rw [sq_sum_reindex_add]
        _ = ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * d)) *
              (∏ i : Fin (n + 2), f i.succ γ (u + c' i * (d + h₀))) := Finset.sum_comm
        _ = ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
              ∏ i : Fin (n + 2), f' i (γ, h₀) (u + c' i * d) := by
            refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [f']
            have hadd : u + c' i * (d + h₀) = u + c' i * d + c' i * h₀ := by ring
            rw [hadd]
    have hcs1 : S ^ 2 ≤ (Fintype.card ι : ℝ) * (p : ℝ) * T := by
      rw [hS, ← hT]
      simpa [ZMod.card] using sq_sum₂_mul_le (f 0)
        (fun γ u => ∑ d : ZMod p, ∏ i : Fin (n + 2), f i.succ γ (u + c' i * d))
        (fun γ u => hf 0 (by simp) γ u)
    have hih := ih c' hc' f' hf'
    have hsq_pow : S ^ (2 ^ (n + 2)) ≤
        ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) * T ^ (2 ^ (n + 1)) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg S) hcs1 (2 ^ (n + 1))
      calc S ^ (2 ^ (n + 2))
          = (S ^ 2) ^ (2 ^ (n + 1)) := by
            rw [← pow_mul]
            congr 1
            rw [pow_succ']
        _ ≤ ((Fintype.card ι : ℝ) * (p : ℝ) * T) ^ (2 ^ (n + 1)) := h1
        _ = ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) * T ^ (2 ^ (n + 1)) :=
            mul_pow _ _ _
    have ha_last : c' (Fin.last (n + 1)) ≠ 0 := by
      intro h0
      have hce : c (Fin.last (n + 1)).succ = c 0 := sub_eq_zero.mp h0
      exact Fin.succ_ne_zero (Fin.last (n + 1)) (hc hce)
    have hU_eq :
        (∑ q : ι × ZMod p, ∑ x : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
          ∏ ω : Fin (n + 1) → Bool,
            f' (Fin.last (n + 1)) q (x + ∑ j : Fin (n + 1), if ω j then h j else 0)) =
        ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
          ∏ ω : Fin (n + 2) → Bool,
            f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hscale :
          (∑ h₀ : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
            ∏ ω : Fin (n + 1) → Bool,
              f' (Fin.last (n + 1)) (γ, h₀) (x + ∑ j : Fin (n + 1), if ω j then h j else 0)) =
          ∑ h₀ : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
            ∏ ω : Fin (n + 1) → Bool,
              (f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 1), if ω j then h j else 0) *
                f (Fin.last (n + 2)) γ ((x + ∑ j : Fin (n + 1), if ω j then h j else 0) + h₀)) := by
        simpa only [f', Fin.succ_last] using
          sum_reindex_mul ha_last (fun k =>
            ∑ h : Fin (n + 1) → ZMod p, ∏ ω : Fin (n + 1) → Bool,
              (f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 1), if ω j then h j else 0) *
                f (Fin.last (n + 2)) γ ((x + ∑ j : Fin (n + 1), if ω j then h j else 0) + k)))
      rw [hscale]
      exact cube_sum_succ (n + 1) (f (Fin.last (n + 2)) γ) x
    have hcomb : S ^ (2 ^ (n + 2)) ≤
        ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
        ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
          (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
          ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
            ∏ ω : Fin (n + 2) → Bool,
              f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0)) := by
      rw [hU_eq] at hih
      exact hsq_pow.trans (mul_le_mul_of_nonneg_left hih (by positivity))
    have hcoeff :
        ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
        ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
          (p : ℝ) ^ (2 ^ (n + 2) - (n + 2))) =
        (Fintype.card ι : ℝ) ^ (2 ^ (n + 2) - 1) * (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, mul_pow, mul_pow]
      have hcard_exp : 2 ^ (n + 1) + (2 ^ (n + 1) - 1) = 2 ^ (n + 2) - 1 := by
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
        omega
      have hp_exp : 2 ^ (n + 1) + (2 ^ (n + 1) - 1) + (2 ^ (n + 2) - (n + 2)) =
          2 ^ (n + 3) - (n + 3) := by
        have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
        have h3 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
        have h4 : 2 ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 2) := by rw [pow_succ]; ring
        omega
      calc (Fintype.card ι : ℝ) ^ (2 ^ (n + 1)) * (p : ℝ) ^ (2 ^ (n + 1)) *
              ((Fintype.card ι : ℝ) ^ (2 ^ (n + 1) - 1) * (p : ℝ) ^ (2 ^ (n + 1) - 1) *
                (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)))
          = ((Fintype.card ι : ℝ) ^ (2 ^ (n + 1)) * (Fintype.card ι : ℝ) ^ (2 ^ (n + 1) - 1)) *
              ((p : ℝ) ^ (2 ^ (n + 1)) * (p : ℝ) ^ (2 ^ (n + 1) - 1) *
                (p : ℝ) ^ (2 ^ (n + 2) - (n + 2))) := by ring
        _ = (Fintype.card ι : ℝ) ^ (2 ^ (n + 1) + (2 ^ (n + 1) - 1)) *
              (p : ℝ) ^ (2 ^ (n + 1) + (2 ^ (n + 1) - 1) + (2 ^ (n + 2) - (n + 2))) := by
            rw [← pow_add, ← pow_add, ← pow_add]
        _ = (Fintype.card ι : ℝ) ^ (2 ^ (n + 2) - 1) *
              (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) := by rw [hp_exp, hcard_exp]
    calc S ^ (2 ^ (n + 2))
        ≤ ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
            ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
              (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
              ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
                ∏ ω : Fin (n + 2) → Bool,
                  f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0)) := hcomb
      _ = (((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ (n + 1)) *
            ((Fintype.card (ι × ZMod p) : ℝ) ^ (2 ^ (n + 1) - 1) *
              (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)))) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
              ∏ ω : Fin (n + 2) → Bool,
                f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by ring
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (n + 2) - 1) * (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) *
            ∑ γ : ι, ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
              ∏ ω : Fin (n + 2) → Bool,
                f (Fin.last (n + 2)) γ (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by
          rw [hcoeff]

lemma gowers_us_gvn :
    ∀ (s : ℕ), 1 ≤ s → ∀ (p : ℕ) [Fact p.Prime],
      ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
      ∀ (f : Fin (s + 1) → ZMod p → ℝ),
        (∀ (i : Fin (s + 1)), i.1 < s → ∀ x, |f i x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p,
          ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
        (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0) := by
  intro s hs p hp c hc f hf
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h := gowers_gvn_aux n (ι := Unit) c hc (fun i _ x => f i x) (fun i hi _ x => hf i hi x)
  simpa using h

lemma prod_sub_prod_fin {k : ℕ} (u v : Fin k → ℝ) :
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
      ∑ r : Fin k, ∏ i : Fin k,
        if i.1 < r.1 then u i else if i = r then u i - v i else v i := by
  let P : ℕ → ℝ := fun m => ∏ i : Fin k, if i.1 < m then u i else v i
  have hP0 : P 0 = ∏ i : Fin k, v i := by simp [P]
  have hPk : P k = ∏ i : Fin k, u i := Finset.prod_congr rfl fun i _ => if_pos i.2
  have hdiff : ∀ r : Fin k, P (r.1 + 1) - P r.1 =
      ∏ i : Fin k, if i.1 < r.1 then u i else if i = r then u i - v i else v i := by
    intro r
    have h1 : P (r.1 + 1) = u r * ∏ i ∈ Finset.univ.erase r,
        (if i.1 < r.1 then u i else v i) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_pos (Nat.lt_succ_self r.1)]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : i.1 < r.1 + 1 ↔ i.1 < r.1 := by omega
      simp only [hiff]
    have h2 : P r.1 = v r * ∏ i ∈ Finset.univ.erase r,
        (if i.1 < r.1 then u i else v i) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_neg (lt_irrefl r.1)]
    have h3 : (∏ i : Fin k, if i.1 < r.1 then u i else if i = r then u i - v i else v i) =
        (u r - v r) * ∏ i ∈ Finset.univ.erase r, (if i.1 < r.1 then u i else v i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_neg (lt_irrefl r.1), if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ r := (Finset.mem_erase.mp hi).1
      simp only [if_neg hne]
    rw [h1, h2, h3]
    ring
  calc (∏ i : Fin k, u i) - (∏ i : Fin k, v i)
      = P k - P 0 := by rw [hPk, hP0]
    _ = ∑ m ∈ Finset.range k, (P (m + 1) - P m) := (Finset.sum_range_sub P k).symm
    _ = ∑ r : Fin k, (P (r.1 + 1) - P r.1) := (Fin.sum_univ_eq_sum_range _ k).symm
    _ = ∑ r : Fin k, ∏ i : Fin k,
          if i.1 < r.1 then u i else if i = r then u i - v i else v i :=
        Finset.sum_congr rfl fun r _ => hdiff r

lemma gvn_cube_lower_bound {k p : ℕ} [hp : Fact p.Prime]
    (hk : 5 ≤ k) (hkp : k < p) (E : Finset (ZMod p))
    (hnoAP : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E)
    (hbig : 2 ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ (k - 1)) :
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ r : Fin (k - 1), if ω r then h r else 0) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod p → ℝ := fun x => g x - α
  let U : ℝ := ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
    ∏ ω : Fin (k - 1) → Bool, f (x + ∑ r : Fin (k - 1), if ω r then h r else 0)
  change (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤ U
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := by
    rw [div_le_one hp_pos]
    have hcard : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at hcard
    exact_mod_cast hcard
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp only [g]
    split_ifs <;> norm_num
  have hα_bdd : |α| ≤ 1 := abs_le.mpr ⟨by linarith, hα_le_one⟩
  have hcount : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g (x + (i.1 : ZMod p) * d) =
      (p : ℝ) * α := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, ∏ i : Fin k, g (x + (i.1 : ZMod p) * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [g]
        split_ifs
        · simp
        · exact zero_pow (by omega)
      · intro d _ hd0
        have hnot : ¬ ∀ i : ℕ, i < k → x + (i : ZMod p) * d ∈ E :=
          fun hall => hnoAP ⟨x, d, hd0, hall⟩
        push Not at hnot
        rcases hnot with ⟨i₀, hi₀k, hi₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀k⟩ : Fin k)) ?_
        simp [g, hi₀]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    simp_rw [hinner]
    have hsumg : ∑ x : ZMod p, g x = (E.card : ℝ) := by
      simp [g]
    rw [hsumg]
    dsimp only [α]
    field_simp
  have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin k, α = (p : ℝ) ^ 2 * α ^ k := by
    simp [ZMod.card]
    ring
  let Fslot : Fin k → Fin k → ZMod p → ℝ := fun r i =>
    if i.1 < r.1 then g else if i = r then f else fun _ => α
  let T : Fin k → ℝ := fun r =>
    ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d)
  have htelescope : (p : ℝ) * α - (p : ℝ) ^ 2 * α ^ k = ∑ r : Fin k, T r := by
    rw [← hcount, ← hconst, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x d : ZMod p,
        (∏ i : Fin k, g (x + (i.1 : ZMod p) * d)) - (∏ _i : Fin k, α) =
        ∑ r : Fin k, ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d) := by
      intro x d
      have h := prod_sub_prod_fin (fun i : Fin k => g (x + (i.1 : ZMod p) * d)) (fun _ => α)
      refine h.trans (Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_)
      dsimp only [Fslot, f]
      split_ifs <;> rfl
    simp_rw [hpt]
    calc ∑ x : ZMod p, ∑ d : ZMod p, ∑ r : Fin k, ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d)
        = ∑ x : ZMod p, ∑ r : Fin k, ∑ d : ZMod p,
            ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ x : ZMod p, ∑ d : ZMod p,
            ∏ i : Fin k, Fslot r i (x + (i.1 : ZMod p) * d) := Finset.sum_comm
  have hT_bound : ∀ r : Fin k, (T r) ^ (2 ^ (k - 1)) ≤ (p : ℝ) ^ (2 ^ k - k) * U := by
    intro r
    let s : ℕ := k - 1
    have hs1 : 1 ≤ s := by omega
    have hsk : s + 1 = k := by omega
    let eCast : Fin (s + 1) ≃ Fin k := finCongr hsk
    let r' : Fin (s + 1) := eCast.symm r
    let σ : Fin (s + 1) ≃ Fin (s + 1) := Equiv.swap r' (Fin.last s)
    let e : Fin (s + 1) ≃ Fin k := σ.trans eCast
    let c' : Fin (s + 1) → ZMod p := fun j => ((e j).1 : ZMod p)
    let f' : Fin (s + 1) → ZMod p → ℝ := fun j => Fslot r (e j)
    have hc'_inj : Function.Injective c' := by
      intro j₁ j₂ hj
      have hval := congrArg ZMod.val hj
      have hlt1 : (e j₁).1 < p := lt_trans (e j₁).2 hkp
      have hlt2 : (e j₂).1 < p := lt_trans (e j₂).2 hkp
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact e.injective (Fin.ext hval)
    have he_last : e (Fin.last s) = r := by
      change eCast (Equiv.swap r' (Fin.last s) (Fin.last s)) = r
      rw [Equiv.swap_apply_right]
      exact eCast.apply_symm_apply r
    have hf'_bdd : ∀ (j : Fin (s + 1)), j.1 < s → ∀ x, |f' j x| ≤ 1 := by
      intro j hj x
      have hjne : j ≠ Fin.last s := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      have hene : e j ≠ r := by
        rw [← he_last]
        exact fun h => hjne (e.injective h)
      simp only [f', Fslot, if_neg hene]
      split_ifs
      · exact hg_bdd x
      · exact hα_bdd
    have hf'_last : f' (Fin.last s) = f := by
      dsimp only [f']
      rw [he_last]
      dsimp only [Fslot]
      rw [if_neg (lt_irrefl r.1), if_pos rfl]
    have hsum_eq : ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (s + 1), f' j (x + c' j * d) = T r := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      exact Fintype.prod_equiv e _ _ fun _ => rfl
    have hgv := gowers_us_gvn s hs1 p c' hc'_inj f' hf'_bdd
    rw [hsum_eq, hf'_last] at hgv
    have hexp : 2 ^ (s + 1) - (s + 1) = 2 ^ k - k := by rw [hsk]
    simpa only [hexp] using hgv
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hr₀max⟩ := Finset.exists_max_image Finset.univ (fun r : Fin k => |T r|) hne
  have heven : Even (2 ^ (k - 1)) := by
    refine ⟨2 ^ (k - 2), ?_⟩
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, pow_succ]
    ring
  have habs_D : (p : ℝ) ^ 2 * α ^ k / 2 ≤ |∑ r : Fin k, T r| := by
    have hneg : -(∑ r : Fin k, T r) = (p : ℝ) ^ 2 * α ^ k - (p : ℝ) * α := by
      linarith [htelescope]
    have hle : (p : ℝ) ^ 2 * α ^ k / 2 ≤ (p : ℝ) ^ 2 * α ^ k - (p : ℝ) * α := by
      have hmul : 2 * ((p : ℝ) * α) ≤ (p : ℝ) * α ^ (k - 1) * ((p : ℝ) * α) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      have hpow : (p : ℝ) * α ^ (k - 1) * ((p : ℝ) * α) = (p : ℝ) ^ 2 * α ^ k := by
        have hk1 : k - 1 + 1 = k := by omega
        calc (p : ℝ) * α ^ (k - 1) * ((p : ℝ) * α)
            = (p : ℝ) ^ 2 * (α ^ (k - 1) * α) := by ring
          _ = (p : ℝ) ^ 2 * α ^ (k - 1 + 1) := by rw [← pow_succ α (k - 1)]
          _ = (p : ℝ) ^ 2 * α ^ k := by rw [hk1]
      linarith
    calc (p : ℝ) ^ 2 * α ^ k / 2
        ≤ -(∑ r : Fin k, T r) := by linarith
      _ ≤ |∑ r : Fin k, T r| := neg_le_abs _
  have hsum_le : |∑ r : Fin k, T r| ≤ (k : ℝ) * |T r₀| := by
    calc |∑ r : Fin k, T r|
        ≤ ∑ r : Fin k, |T r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin k, |T r₀| := Finset.sum_le_sum fun r _ => hr₀max r (Finset.mem_univ r)
      _ = (k : ℝ) * |T r₀| := by simp
  have hpow_bound : ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1)) ≤
      (k : ℝ) ^ (2 ^ (k - 1)) * ((p : ℝ) ^ (2 ^ k - k) * U) := by
    have hstep := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2 * α ^ k / 2)
      (habs_D.trans hsum_le) (2 ^ (k - 1))
    calc ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1))
        ≤ ((k : ℝ) * |T r₀|) ^ (2 ^ (k - 1)) := hstep
      _ = (k : ℝ) ^ (2 ^ (k - 1)) * |T r₀| ^ (2 ^ (k - 1)) := mul_pow _ _ _
      _ = (k : ℝ) ^ (2 ^ (k - 1)) * (T r₀) ^ (2 ^ (k - 1)) := by rw [heven.pow_abs]
      _ ≤ (k : ℝ) ^ (2 ^ (k - 1)) * ((p : ℝ) ^ (2 ^ k - k) * U) :=
          mul_le_mul_of_nonneg_left (hT_bound r₀) (by positivity)
  have hfac_pos : (0 : ℝ) < (k : ℝ) ^ (2 ^ (k - 1)) * (p : ℝ) ^ (2 ^ k - k) := by positivity
  have hp_pow : (p : ℝ) ^ (2 ^ k - k) * (p : ℝ) ^ k = ((p : ℝ) ^ 2) ^ (2 ^ (k - 1)) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    have hle : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ']
    omega
  have hlhs_eq : (k : ℝ) ^ (2 ^ (k - 1)) * (p : ℝ) ^ (2 ^ k - k) *
      ((α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k) =
      ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1)) := by
    calc (k : ℝ) ^ (2 ^ (k - 1)) * (p : ℝ) ^ (2 ^ k - k) *
            ((α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k)
        = ((p : ℝ) ^ (2 ^ k - k) * (p : ℝ) ^ k) *
            ((k : ℝ) ^ (2 ^ (k - 1)) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1))) := by ring
      _ = ((p : ℝ) ^ 2) ^ (2 ^ (k - 1)) *
            ((k : ℝ) * (α ^ k / (2 * (k : ℝ)))) ^ (2 ^ (k - 1)) := by
          rw [hp_pow, ← mul_pow]
      _ = ((p : ℝ) ^ 2 * ((k : ℝ) * (α ^ k / (2 * (k : ℝ))))) ^ (2 ^ (k - 1)) := by
          rw [← mul_pow]
      _ = ((p : ℝ) ^ 2 * α ^ k / 2) ^ (2 ^ (k - 1)) := by
          congr 1
          field_simp
  refine le_of_mul_le_mul_left ?_ hfac_pos
  rw [hlhs_eq]
  linarith [hpow_bound]

lemma exists_threshold_p (k P1 : ℕ) {C c ε' : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hε'_half : ε' ≤ 1 / 2) :
    ∃ P2 : ℕ, P1 ≤ P2 ∧ k + 1 ≤ P2 ∧ 3 ≤ P2 ∧
      ∀ p : ℕ, P2 ≤ p →
        2 ≤ (p : ℝ) * (C * Real.exp (-c * Real.log (p : ℝ) ^ ε')) ^ (k - 1) := by
  let A : ℝ := ((k - 1 : ℕ) : ℝ) * c
  let B : ℝ := max 0 (Real.log (2 / C ^ (k - 1)))
  let L : ℝ := max 1 (max (4 * A ^ 2) (2 * B))
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp L)
  let P2 : ℕ := max (max P1 (k + 1)) (max 3 N)
  refine ⟨P2, ?_, ?_, ?_, fun p hp => ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hNp : N ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 3 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
    exact_mod_cast (by omega : 0 < p)
  have hexp_le : Real.exp L ≤ (p : ℝ) :=
    le_trans hN.le (by exact_mod_cast hNp)
  set t : ℝ := Real.log (p : ℝ)
  have htL : L ≤ t := by
    have := Real.log_le_log (Real.exp_pos L) hexp_le
    rwa [Real.log_exp] at this
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) htL
  have htA : 4 * A ^ 2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htL
  have htB : 2 * B ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htL
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
  have hrpow_le : t ^ ε' ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hε'_half
  have hsqrt_nonneg : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsq_sqrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
  have h2A_le_sqrt : 2 * A ≤ Real.sqrt t := by
    nlinarith [sq_nonneg (Real.sqrt t - 2 * A)]
  have hA_sqrt : A * Real.sqrt t ≤ t / 2 := by nlinarith
  have hA_rpow : A * t ^ ε' ≤ t / 2 :=
    (mul_le_mul_of_nonneg_left hrpow_le hA_nonneg).trans hA_sqrt
  have hlog_le : Real.log (2 / C ^ (k - 1)) ≤ t / 2 := by
    have hB_le : Real.log (2 / C ^ (k - 1)) ≤ B := le_max_right _ _
    linarith
  have hdiff : Real.log (2 / C ^ (k - 1)) ≤ t - A * t ^ ε' := by linarith
  have hexp_bound : 2 / C ^ (k - 1) ≤ Real.exp (t - A * t ^ ε') := by
    have h1 := Real.exp_le_exp.mpr hdiff
    rwa [Real.exp_log (by positivity)] at h1
  have hmul : 2 ≤ C ^ (k - 1) * Real.exp (t - A * t ^ ε') := by
    have hpos : (0 : ℝ) < C ^ (k - 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hexp_bound hpos.le
    have h2 : C ^ (k - 1) * (2 / C ^ (k - 1)) = 2 := by field_simp
    rwa [h2] at h1
  have hrhs_eq : C ^ (k - 1) * Real.exp (t - A * t ^ ε') =
      (p : ℝ) * (C * Real.exp (-c * t ^ ε')) ^ (k - 1) := by
    have hexp_split : Real.exp (t - A * t ^ ε') =
        Real.exp t * Real.exp (((k - 1 : ℕ) : ℝ) * (-c * t ^ ε')) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [A]
      ring
    rw [hexp_split, Real.exp_log hp_pos, Real.exp_nat_mul, mul_pow]
    ring
  rwa [hrhs_eq] at hmul

lemma extract_graph_from_bsg {p : ℕ} [hp : Fact p.Prime]
    {F : ZMod p → ℝ} {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    {Γ : Finset (ZMod p × ZMod p)}
    (hΓ_corr : ∀ u ∈ Γ, (η₀ / 2) * (p : ℝ) ^ 2 ≤
      ‖∑ x : ZMod p, ((F x * F (x + u.1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
    (hΓ_fiber : ∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η₀)
    (hΓ_card : (η₀ / 2) * (p : ℝ) ≤ (Γ.card : ℝ))
    (hΓ_energy : (η₀ ^ 4 / 16) * (p : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ))
    (h3 : H3) :
    ∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      (∀ h ∈ H, (η₀ / 2) * (p : ℝ) ^ 2 ≤
        ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
      (η₀ ^ 9 / 4096) * (p : ℝ) ≤ (H.card : ℝ) ∧
      let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
      ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
        (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 377 / η₀ ^ 281) * (A.card : ℝ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hΓ_ne : Γ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    rw [hEmpty, Finset.card_empty, Nat.cast_zero] at hΓ_card
    have : (0 : ℝ) < (η₀ / 2) * (p : ℝ) := by positivity
    linarith
  have hΓ_upper : (Γ.card : ℝ) ≤ (2 / η₀) * (p : ℝ) := by
    have hfib : Γ.card = ∑ h : ZMod p, (Γ.filter (fun u => u.1 = h)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Γ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    calc (Γ.card : ℝ)
        = ∑ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) := by
          rw [hfib, Nat.cast_sum]
      _ ≤ ∑ _h : ZMod p, (2 / η₀) := Finset.sum_le_sum fun h _ => hΓ_fiber h
      _ = (2 / η₀) * (p : ℝ) := by
          simp [ZMod.card]
          ring
  have hp_ge_Γ : (η₀ / 2) * (Γ.card : ℝ) ≤ (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hΓ_upper (by positivity : (0 : ℝ) ≤ η₀ / 2)
    have h2 : (η₀ / 2) * ((2 / η₀) * (p : ℝ)) = (p : ℝ) := by field_simp
    rwa [h2] at h1
  let c₀ : ℝ := η₀ ^ 7 / 128
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀_le : c₀ ≤ 1 := by
    have hpow : η₀ ^ 7 ≤ 1 := pow_le_one₀ hη₀.le hη₀_le
    dsimp only [c₀]
    linarith
  have hE_c₀ : c₀ * (Γ.card : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    have hcube : ((η₀ / 2) * (Γ.card : ℝ)) ^ 3 ≤ (p : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hp_ge_Γ 3
    have hmul : (η₀ ^ 4 / 16) * ((η₀ / 2) * (Γ.card : ℝ)) ^ 3 ≤ (η₀ ^ 4 / 16) * (p : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    have hEq : (η₀ ^ 4 / 16) * ((η₀ / 2) * (Γ.card : ℝ)) ^ 3 = c₀ * (Γ.card : ℝ) ^ 3 := by
      dsimp only [c₀]
      ring
    linarith
  obtain ⟨A', hA'_sub, hA'_card, hA'_4⟩ := h3 (ZMod p × ZMod p) Γ c₀ hΓ_ne hc₀_pos hc₀_le hE_c₀
  let H : Finset (ZMod p) := A'.image Prod.fst
  let ξ : ZMod p → ZMod p := fun h =>
    if hh : h ∈ H then (Classical.choose (Finset.mem_image.mp hh)).2 else 0
  have hξ_mem : ∀ h ∈ H, (h, ξ h) ∈ A' := by
    intro h hh
    dsimp only [ξ]
    rw [dif_pos hh]
    have hspec := Classical.choose_spec (Finset.mem_image.mp hh)
    have heq : (h, (Classical.choose (Finset.mem_image.mp hh)).2) =
        Classical.choose (Finset.mem_image.mp hh) :=
      Prod.ext hspec.2.symm rfl
    rw [heq]
    exact hspec.1
  let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
  have hA_sub_A' : A ⊆ A' := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨h, hh, rfl⟩
    exact hξ_mem h hh
  have hA_card : A.card = H.card :=
    Finset.card_image_of_injective H (fun h₁ h₂ heq => congrArg Prod.fst heq)
  have hA'_le_H : (A'.card : ℝ) ≤ (2 / η₀) * (H.card : ℝ) := by
    have hfib : A'.card = ∑ h ∈ H, (A'.filter (fun u => u.1 = h)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A') (t := H)
        (fun u hu => Finset.mem_image_of_mem Prod.fst hu)
    calc (A'.card : ℝ)
        = ∑ h ∈ H, ((A'.filter (fun u => u.1 = h)).card : ℝ) := by
          rw [hfib, Nat.cast_sum]
      _ ≤ ∑ _h ∈ H, (2 / η₀) := Finset.sum_le_sum fun h _ => by
          have hsub : A'.filter (fun u => u.1 = h) ⊆ Γ.filter (fun u => u.1 = h) :=
            Finset.filter_subset_filter _ hA'_sub
          exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hΓ_fiber h)
      _ = (2 / η₀) * (H.card : ℝ) := by
          simp
          ring
  refine ⟨H, ξ, ?_, ?_, ?_⟩
  · intro h hh
    exact hΓ_corr (h, ξ h) (hA'_sub (hξ_mem h hh))
  · have h1 : (η₀ / 2) * (A'.card : ℝ) ≤ (H.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hA'_le_H (by positivity : (0 : ℝ) ≤ η₀ / 2)
      have heq : (η₀ / 2) * ((2 / η₀) * (H.card : ℝ)) = (H.card : ℝ) := by field_simp
      rwa [heq] at hmul
    have h2 : (c₀ / 8) * ((η₀ / 2) * (p : ℝ)) ≤ (A'.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hΓ_card (by positivity)) hA'_card
    have h3' : (η₀ / 2) * ((c₀ / 8) * ((η₀ / 2) * (p : ℝ))) ≤ (H.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
    have hconst_eq : (η₀ / 2) * ((c₀ / 8) * ((η₀ / 2) * (p : ℝ))) = (η₀ ^ 9 / 4096) * (p : ℝ) := by
      dsimp only [c₀]
      ring
    linarith
  · change ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
        (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 377 / η₀ ^ 281) * (A.card : ℝ)
    have h2A_sub : (A ×ˢ A).image (fun q => q.1 + q.2) ⊆ (A' ×ˢ A').image (fun q => q.1 + q.2) :=
      Finset.image_subset_image (Finset.product_subset_product hA_sub_A' hA_sub_A')
    have h4A_sub :
        (((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ (A ×ˢ A).image (fun q => q.1 + q.2)).image
          (fun q => q.1 - q.2)) ⊆
        (((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ (A' ×ˢ A').image (fun q => q.1 + q.2)).image
          (fun q => q.1 - q.2)) :=
      Finset.image_subset_image (Finset.product_subset_product h2A_sub h2A_sub)
    have hcard_le : ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
        (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
          (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card h4A_sub
    have hconst_eq : ((2 : ℝ) ^ 96 / c₀ ^ 40) * (2 / η₀) = (2 : ℝ) ^ 377 / η₀ ^ 281 := by
      have hc₀_eq : c₀ ^ 40 = η₀ ^ 280 / (2 : ℝ) ^ 280 := by
        dsimp only [c₀]
        have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
        rw [h128, div_pow, ← pow_mul, ← pow_mul]
      rw [hc₀_eq]
      have h2pow : (2 : ℝ) ^ 96 * (2 : ℝ) ^ 280 * 2 = (2 : ℝ) ^ 377 := by
        rw [← pow_add, ← pow_succ]
      have hηpow : η₀ ^ 280 * η₀ = η₀ ^ 281 := by
        rw [← pow_succ]
      rw [div_div_eq_mul_div, div_mul_div_comm, hηpow, h2pow]
    calc ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
            (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ)
        ≤ ((((A' ×ˢ A').image (fun q => q.1 + q.2) ×ˢ
              (A' ×ˢ A').image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) :=
            hcard_le
      _ ≤ ((2 : ℝ) ^ 96 / c₀ ^ 40) * (A'.card : ℝ) := hA'_4
      _ ≤ ((2 : ℝ) ^ 96 / c₀ ^ 40) * ((2 / η₀) * (H.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hA'_le_H (by positivity)
      _ = (((2 : ℝ) ^ 96 / c₀ ^ 40) * (2 / η₀)) * (A.card : ℝ) := by
            rw [hA_card]
            ring
      _ = ((2 : ℝ) ^ 377 / η₀ ^ 281) * (A.card : ℝ) := by rw [hconst_eq]

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 5 := ⟨k - 5, by omega⟩
  obtain ⟨C, c, ε, hC, hc, hε, hEv⟩ := h1 (m + 5) (by omega)
  obtain ⟨P1, hP1⟩ := Filter.eventually_atTop.mp hEv
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨P2, hP12, hkP2, h3P2, hP2_big⟩ := exists_threshold_p (m + 5) P1 hC hc hε'_half
  let C' : ℝ := max C (Real.exp (c * Real.log (P2 : ℝ) ^ ε'))
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  have hC_le_C' : C ≤ C' := le_max_left _ _
  refine ⟨C', c, ε', hC'_pos, hc, hε'_pos, fun p hpPrime hp3 E hnoAP => ?_⟩
  have : Fact p.Prime := ⟨hpPrime⟩
  have : NeZero p := ⟨hpPrime.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
  have hE_le_p : (E.card : ℝ) ≤ (p : ℝ) := by
    have hcard : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at hcard
    exact_mod_cast hcard
  have hlogp_ge_one : 1 ≤ Real.log (p : ℝ) := by
    have hexp1 : Real.exp 1 < (p : ℝ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hlog := Real.log_le_log (Real.exp_pos 1) hexp1.le
    rwa [Real.log_exp] at hlog
  by_cases hpP2 : p < P2
  · have hp_le_P2 : (p : ℝ) ≤ (P2 : ℝ) := by exact_mod_cast hpP2.le
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (P2 : ℝ) := Real.log_le_log hp_pos hp_le_P2
    have hrpow_le : Real.log (p : ℝ) ^ ε' ≤ Real.log (P2 : ℝ) ^ ε' :=
      Real.rpow_le_rpow (by linarith) hlog_le hε'_pos.le
    have hexp_le : Real.exp (c * Real.log (p : ℝ) ^ ε') ≤ C' :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_le hc.le)).trans (le_max_right _ _)
    have h1_le : 1 ≤ C' * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le
        (Real.exp_pos (-c * Real.log (p : ℝ) ^ ε')).le
      have hcancel : Real.exp (c * Real.log (p : ℝ) ^ ε') *
          Real.exp (-c * Real.log (p : ℝ) ^ ε') = 1 := by
        rw [← Real.exp_add]
        simp
      rwa [hcancel] at hmul
    calc (E.card : ℝ)
        ≤ (p : ℝ) := hE_le_p
      _ = (p : ℝ) * 1 := by ring
      _ ≤ (p : ℝ) * (C' * Real.exp (-c * Real.log (p : ℝ) ^ ε')) :=
          mul_le_mul_of_nonneg_left h1_le hp_pos.le
      _ = C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by ring
  · push Not at hpP2
    by_contra hlt
    push Not at hlt
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let η : ℝ := (α ^ (m + 5) / (2 * ((m + 5 : ℕ) : ℝ))) ^ (2 ^ (m + 4))
    let η₀ : ℝ := η / 2
    have hα_gt : C * Real.exp (-c * Real.log (p : ℝ) ^ ε') < α := by
      rw [lt_div_iff₀ hp_pos]
      have h1 : C * Real.exp (-c * Real.log (p : ℝ) ^ ε') * (p : ℝ) ≤
          C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
        have hpos : 0 ≤ (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hC_le_C' hpos]
      linarith
    have hα_pos : 0 < α := lt_trans (by positivity) hα_gt
    have hα_le_one : α ≤ 1 := (div_le_one hp_pos).mpr hE_le_p
    have hbig : 2 ≤ (p : ℝ) * α ^ ((m + 5) - 1) := by
      have hbase : C * Real.exp (-c * Real.log (p : ℝ) ^ ε') ≤ α := hα_gt.le
      have hpow := pow_le_pow_left₀ (by positivity) hbase ((m + 5) - 1)
      exact (hP2_big p hpP2).trans (mul_le_mul_of_nonneg_left hpow hp_pos.le)
    have hcube := gvn_cube_lower_bound (k := m + 5) (p := p) (by omega) (by omega) E hnoAP hbig
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_le_one : η ≤ 1 := by
      dsimp only [η]
      refine pow_le_one₀ (by positivity) ?_
      have hαpow : α ^ (m + 5) ≤ 1 := pow_le_one₀ hα_pos.le hα_le_one
      have hden : (1 : ℝ) ≤ 2 * ((m + 5 : ℕ) : ℝ) := by
        have : (5 : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m + 5)
        linarith
      exact (div_le_one (by positivity)).mpr (hαpow.trans hden)
    have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; positivity
    have hη₀_le_one : η₀ ≤ 1 := by dsimp only [η₀]; linarith
    have hf_bdd : ∀ x : ZMod p, |f x| ≤ 1 := fun x => by
      dsimp only [f]
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
    obtain ⟨H_out, hH_out_card, hH_out_prop⟩ :=
      h2 (m + 4) (by omega) p f η hf_bdd hη_pos hcube
    have hC_lt_E : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) := by
      have hrpow_le : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hlogp_ge_one hε'_le
      have hexp_le : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤
          Real.exp (-c * Real.log (p : ℝ) ^ ε') :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hle1 : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤
          C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hle2 : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') ≤
          C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
        have hpos : 0 ≤ (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hC_le_C' hpos]
      linarith
    have hstruct :
        ∃ H_out : Finset (Fin ((m + 5) - 4) → ZMod p),
          η₀ * (p : ℝ) ^ ((m + 5) - 4) ≤ (H_out.card : ℝ) ∧
          ∀ h' ∈ H_out,
            let F : ZMod p → ℝ := fun x =>
              ∏ ω : Fin ((m + 5) - 4) → Bool, f (x + ∑ r : Fin ((m + 5) - 4), if ω r then h' r else 0)
            ∃ (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
              (∀ h ∈ H, (η₀ / 2) * (p : ℝ) ^ 2 ≤
                ‖∑ x : ZMod p, ((F x * F (x + h) : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
              (η₀ ^ 9 / 4096) * (p : ℝ) ≤ (H.card : ℝ) ∧
              let A : Finset (ZMod p × ZMod p) := H.image (fun h => (h, ξ h))
              ((((A ×ˢ A).image (fun q => q.1 + q.2) ×ˢ
                (A ×ˢ A).image (fun q => q.1 + q.2)).image (fun q => q.1 - q.2)).card : ℝ) ≤
                ((2 : ℝ) ^ 377 / η₀ ^ 281) * (A.card : ℝ) := by
      refine ⟨H_out, hH_out_card, fun h' hh' => ?_⟩
      obtain ⟨Γ, hΓ_corr, hΓ_fiber, hΓ_card, hΓ_energy⟩ := hH_out_prop h' hh'
      have hη4 : η / 4 = η₀ / 2 := by dsimp only [η₀]; ring
      have h4η : 4 / η = 2 / η₀ := by dsimp only [η₀]; field_simp; ring
      rw [hη4] at hΓ_corr hΓ_card
      rw [h4η] at hΓ_fiber
      exact extract_graph_from_bsg hη₀_pos hη₀_le_one hΓ_corr hΓ_fiber hΓ_card hΓ_energy h3
    exact hnoAP (hP1 p (le_trans hP12 hpP2) E hC_lt_E hstruct)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

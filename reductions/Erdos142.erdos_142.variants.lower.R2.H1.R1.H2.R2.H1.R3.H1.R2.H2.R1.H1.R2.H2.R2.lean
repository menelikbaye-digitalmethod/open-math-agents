import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
The first-crossing exponent `m` is even or odd.
A smaller positive `δ` and a larger `D` weaken both the energy gate and the shift bound,
so the two residue witnesses combine.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R2
open Erdos142 Finset

private theorem mod2 (m : ℕ) : m % 2 = 0 ∨ m % 2 = 1 := by
  have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
  omega

private theorem base_pos (m : ℕ) : 0 < ((1 : ℝ) / 2 ^ m) := by
  positivity

private theorem base_le_one (m : ℕ) : ((1 : ℝ) / 2 ^ m) ≤ 1 := by
  rw [div_le_one (by positivity : (0 : ℝ) < 2 ^ m)]
  exact_mod_cast Nat.one_le_pow m 2 (by decide)

private theorem pow_ge_of_le {m : ℕ} {a b : ℝ} (hab : a ≤ b) :
    ((1 : ℝ) / 2 ^ m) ^ b ≤ ((1 : ℝ) / 2 ^ m) ^ a :=
  Real.rpow_le_rpow_of_exponent_ge (base_pos m) (base_le_one m) hab

private theorem cert_mono {Q : ℕ} {T : ℕ → Finset ℕ} {Z0 Z : ℝ} (hZ : Z0 ≤ Z)
    (hno : ¬ ∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
      0 < q ∧ q ≤ Q ∧ G ⊆ range q ∧ G.Nonempty ∧ 1 ≤ Z ∧
      (∀ s ∈ S, (1 + (2 * ((T s).filter fun x => x % q ∉ R s).card : ℕ) : ℝ) ≤ Z) ∧
      (∀ d ∈ (Icc 1 Q).filter (fun d => (d - 1) % q ∈ G), ∀ s ∈ S, ∀ a ∈ R s,
        (a + d) % q ∉ R s) ∧
      (∑ s ∈ Icc 1 4 \ S, ((((T s).card) ^ 2 : ℕ) : ℝ)) ≤
        2 * (((Q / q) * G.card : ℕ) : ℝ) * (Z - 1)) :
    ¬ ∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
      0 < q ∧ q ≤ Q ∧ G ⊆ range q ∧ G.Nonempty ∧ 1 ≤ Z0 ∧
      (∀ s ∈ S, (1 + (2 * ((T s).filter fun x => x % q ∉ R s).card : ℕ) : ℝ) ≤ Z0) ∧
      (∀ d ∈ (Icc 1 Q).filter (fun d => (d - 1) % q ∈ G), ∀ s ∈ S, ∀ a ∈ R s,
        (a + d) % q ∉ R s) ∧
      (∑ s ∈ Icc 1 4 \ S, ((((T s).card) ^ 2 : ℕ) : ℝ)) ≤
        2 * (((Q / q) * G.card : ℕ) : ℝ) * (Z0 - 1) := by
  intro hex
  apply hno
  rcases hex with ⟨q, G, S, R, hq, hqQ, hG, hGne, h1, hS, hgap, hsum⟩
  refine ⟨q, G, S, R, hq, hqQ, hG, hGne, h1.trans hZ, ?_, hgap, ?_⟩
  · intro s hs
    exact (hS s hs).trans hZ
  · have hc : 0 ≤ (2 * (((Q / q) * G.card : ℕ) : ℝ)) := by positivity
    exact hsum.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hZ 1) hc)

def H1 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n → m % 2 = 0 →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      n ^ 2 ≤ 4 * A.card ^ 3 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      let Q := n / 1000000
      let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
      let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
      ¬ (∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
    0<q ∧ q≤Q ∧ G⊆range q ∧ G.Nonempty ∧ 1≤Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ a∈R s, (a+d)%q ∉ R s) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

def H2 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n → m % 2 = 1 →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      n ^ 2 ≤ 4 * A.card ^ 3 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      let Q := n / 1000000
      let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
      let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
      ¬ (∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
    0<q ∧ q≤Q ∧ G⊆range q ∧ G.Nonempty ∧ 1≤Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ a∈R s, (a+d)%q ∉ R s) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2.H2 := by
  intro hEven hOdd
  obtain ⟨δ0, D0, hδ0, hD0, k0⟩ := hEven
  obtain ⟨δ1, D1, hδ1, hD1, k1⟩ := hOdd
  refine ⟨min δ0 δ1, max D0 D1, lt_min hδ0 hδ1, le_trans hD0 (le_max_left D0 D1), ?_⟩
  intro m n hn hpow hfirst A hA hfree hdense henergy Q Z T hno
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rcases mod2 m with hmod | hmod
  · have hpow0 : ((1 : ℝ) / 2 ^ m) ^ (1 + δ0) ≤ ((1 : ℝ) / 2 ^ m) ^ (1 + min δ0 δ1) :=
        pow_ge_of_le (by linarith [min_le_left δ0 δ1])
    have hDle : D0 ≤ max D0 D1 := le_max_left D0 D1
    have hZ : D0 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ0) ≤
        max D0 D1 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + min δ0 δ1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hDle hn0) hpow0 (by positivity) (by positivity)
    have henergy0 :
        4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ0)) <
          ((n / 1000000 + ∑ i ∈ Icc 1 4,
            ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) := by
      refine lt_of_le_of_lt ?_ henergy
      have hc : 0 ≤ 4 * ((n / 1000000 : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow0 hn0) hc
    have hno0 :
        ¬ (∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
          0 < q ∧ q ≤ Q ∧ G ⊆ range q ∧ G.Nonempty ∧
          1 ≤ D0 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ0) ∧
          (∀ s ∈ S, (1 + (2 * ((T s).filter fun x => x % q ∉ R s).card : ℕ) : ℝ) ≤
            D0 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ0)) ∧
          (∀ d ∈ (Icc 1 Q).filter (fun d => (d - 1) % q ∈ G), ∀ s ∈ S, ∀ a ∈ R s,
            (a + d) % q ∉ R s) ∧
          (∑ s ∈ Icc 1 4 \ S, ((((T s).card) ^ 2 : ℕ) : ℝ)) ≤
            2 * (((Q / q) * G.card : ℕ) : ℝ) *
              (D0 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ0) - 1)) :=
      cert_mono hZ hno
    obtain ⟨d, hdpos, hdle, hd⟩ :=
      k0 m n hn hmod hpow hfirst A hA hfree hdense henergy0 hno0
    refine ⟨d, hdpos, hdle, ?_⟩
    intro s hs1 hs4
    exact (hd s hs1 hs4).trans hZ
  · have hpow1 : ((1 : ℝ) / 2 ^ m) ^ (1 + δ1) ≤ ((1 : ℝ) / 2 ^ m) ^ (1 + min δ0 δ1) :=
        pow_ge_of_le (by linarith [min_le_right δ0 δ1])
    have hDle : D1 ≤ max D0 D1 := le_max_right D0 D1
    have hZ : D1 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ1) ≤
        max D0 D1 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + min δ0 δ1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hDle hn0) hpow1 (by positivity) (by positivity)
    have henergy1 :
        4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ1)) <
          ((n / 1000000 + ∑ i ∈ Icc 1 4,
            ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) := by
      refine lt_of_le_of_lt ?_ henergy
      have hc : 0 ≤ 4 * ((n / 1000000 : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow1 hn0) hc
    have hno1 :
        ¬ (∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
          0 < q ∧ q ≤ Q ∧ G ⊆ range q ∧ G.Nonempty ∧
          1 ≤ D1 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ1) ∧
          (∀ s ∈ S, (1 + (2 * ((T s).filter fun x => x % q ∉ R s).card : ℕ) : ℝ) ≤
            D1 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ1)) ∧
          (∀ d ∈ (Icc 1 Q).filter (fun d => (d - 1) % q ∈ G), ∀ s ∈ S, ∀ a ∈ R s,
            (a + d) % q ∉ R s) ∧
          (∑ s ∈ Icc 1 4 \ S, ((((T s).card) ^ 2 : ℕ) : ℝ)) ≤
            2 * (((Q / q) * G.card : ℕ) : ℝ) *
              (D1 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ1) - 1)) :=
      cert_mono hZ hno
    obtain ⟨d, hdpos, hdle, hd⟩ :=
      k1 m n hn hmod hpow hfirst A hA hfree hdense henergy1 hno1
    refine ⟨d, hdpos, hdle, ?_⟩
    intro s hs1 hs4
    exact (hd s hs1 hs4).trans hZ

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R2

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16_H2_R1
import Mathlib

/-!
# A set without 4-term progressions has a large Gowers U^3 cube sum

Step H1 of reduction R3.H2.R2.H1.R16.H2.R1 of Erdős 142 (reduction by @Jakeybakeypants; the
statement there carries the extra hypothesis 5 ≤ q, which is not needed). Let q be prime,
E ⊆ ZMod q without a progression a, a + d, a + 2d, a + 3d with d ≠ 0, α = |E| / q and
f = 1_E - α. If 2 ≤ α^3 q then the unnormalised U^3 cube sum of f is at least q^4 (α^4 / 8)^8.
This is the classical first step of Gowers's proof of Szemerédi's theorem for length 4,
a known result formalized here.

Proof. Write Λ(g0, g1, g2, g3) = ∑ x d, g0 x g1 (x + d) g2 (x + 2d) g3 (x + 3d). Since E has only
trivial progressions, Λ(1_E, 1_E, 1_E, 1_E) = |E| = α q. Telescoping 1_E = f + α in one slot at
a time,

  α q - α^4 q^2 = Λ(f, 1_E, 1_E, 1_E) + Λ(α, f, 1_E, 1_E) + Λ(α, α, f, 1_E) + Λ(α, α, α, f).

For q ≥ 5 the shifts 0, 1, 2, 3 are pairwise distinct, so the generalized von Neumann
inequality, applied with the slot of f placed last, bounds the 8th power of each of the four
terms by q^12 U^3(f). As α q ≤ α^4 q^2 / 2, one of the terms has absolute value at least
α^4 q^2 / 8, which gives the claim. For q = 2, 3 the hypothesis 2 ≤ α^3 q forces E to be
everything, which contains a progression with d = 1.

The first part of the file (`OMAGvNGen`) is my own proof of the generalized von Neumann
inequality for U^s over a finite field, the same text as in my proof of step
R1.H2.R1.H1.R1.H2.R2.H2; the second part (`OMAU3Count`) is new.
-/

namespace OMAGvNGen

open Finset

variable {F : Type*} [Field F] [Fintype F]

/-- Multiplicative derivative. -/
def D (t : F) (f : F → ℝ) : F → ℝ := fun x => f x * f (x + t)

lemma D_abs {f : F → ℝ} (hf : ∀ x, |f x| ≤ 1) (t : F) : ∀ x, |D t f x| ≤ 1 := by
  intro x
  unfold D
  rw [abs_mul]
  exact mul_le_one₀ (hf x) (abs_nonneg _) (hf _)

lemma cs_step (g : F → ℝ) (hg : ∀ x, |g x| ≤ 1) (Φ : F → F → ℝ) :
    (∑ y, ∑ d, g y * Φ y d) ^ 2
      ≤ (Fintype.card F : ℝ) * ∑ y, ∑ d, ∑ h, Φ y d * Φ y (d + h) := by
  have h1 : ∑ y, ∑ d, g y * Φ y d = ∑ y, g y * ∑ d, Φ y d := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  have h2 : ∀ y, (∑ d, Φ y d) ^ 2 = ∑ d, ∑ h, Φ y d * Φ y (d + h) := by
    intro y
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft d) (fun h => Φ y d * Φ y (d + h))
      (fun d' => Φ y d * Φ y d') (fun h => rfl)).symm
  have h3 : ∑ y, g y ^ 2 ≤ (Fintype.card F : ℝ) := by
    calc ∑ y, g y ^ 2 ≤ ∑ _y : F, (1 : ℝ) := Finset.sum_le_sum fun y _ => by
          have h := abs_le.mp (hg y)
          nlinarith [h.1, h.2]
      _ = Fintype.card F := by simp
  have h4 : 0 ≤ ∑ y, (∑ d, Φ y d) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  calc (∑ y, ∑ d, g y * Φ y d) ^ 2 = (∑ y, g y * ∑ d, Φ y d) ^ 2 := by rw [h1]
    _ ≤ (∑ y, g y ^ 2) * ∑ y, (∑ d, Φ y d) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (Fintype.card F : ℝ) * ∑ y, (∑ d, Φ y d) ^ 2 := mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun y _ => h2 y

lemma shift (c : F) (Ψ : F → F → ℝ) : ∑ x, ∑ d, Ψ (x + c * d) d = ∑ y, ∑ d, Ψ y d := by
  calc ∑ x, ∑ d, Ψ (x + c * d) d = ∑ d, ∑ x, Ψ (x + c * d) d := Finset.sum_comm
    _ = ∑ d, ∑ y, Ψ y d := Finset.sum_congr rfl fun d _ =>
        Fintype.sum_equiv (Equiv.addRight (c * d)) (fun x => Ψ (x + c * d) d)
          (fun y => Ψ y d) (fun x => rfl)
    _ = ∑ y, ∑ d, Ψ y d := Finset.sum_comm

lemma sum3 (T : F → F → F → ℝ) :
    ∑ y, ∑ d, ∑ h, T y d h = ∑ h, ∑ y, ∑ d, T y d h := by
  calc ∑ y, ∑ d, ∑ h, T y d h = ∑ y, ∑ h, ∑ d, T y d h :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma sq_sum_le (Y : F → ℝ) : (∑ h, Y h) ^ 2 ≤ (Fintype.card F : ℝ) * ∑ h, Y h ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset F)) (f := Y)
  simpa using h

/-- Power mean: |F| (∑ Y)^(2^t) ≤ |F|^(2^t) ∑ Y^(2^t). -/
lemma pm (t : ℕ) : ∀ Y : F → ℝ,
    (Fintype.card F : ℝ) * (∑ h, Y h) ^ (2 ^ t)
      ≤ (Fintype.card F : ℝ) ^ (2 ^ t) * ∑ h, Y h ^ (2 ^ t) := by
  induction t with
  | zero =>
    intro Y
    simp
  | succ t ih =>
    intro Y
    have hN : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    have e : ∀ z : ℝ, z ^ (2 ^ (t + 1)) = (z ^ 2) ^ (2 ^ t) := by
      intro z
      rw [← pow_mul, pow_succ, mul_comm]
    have h1 : ((∑ h, Y h) ^ 2) ^ (2 ^ t)
        ≤ ((Fintype.card F : ℝ) * ∑ h, Y h ^ 2) ^ (2 ^ t) :=
      pow_le_pow_left₀ (sq_nonneg _) (sq_sum_le Y) _
    have h2 := ih (fun h => Y h ^ 2)
    calc (Fintype.card F : ℝ) * (∑ h, Y h) ^ (2 ^ (t + 1))
        = (Fintype.card F : ℝ) * ((∑ h, Y h) ^ 2) ^ (2 ^ t) := by rw [e]
      _ ≤ (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) * ∑ h, Y h ^ 2) ^ (2 ^ t) :=
          mul_le_mul_of_nonneg_left h1 hN
      _ = (Fintype.card F : ℝ) ^ (2 ^ t)
            * ((Fintype.card F : ℝ) * (∑ h, Y h ^ 2) ^ (2 ^ t)) := by
          rw [mul_pow]
          ring
      _ ≤ (Fintype.card F : ℝ) ^ (2 ^ t)
            * ((Fintype.card F : ℝ) ^ (2 ^ t) * ∑ h, (Y h ^ 2) ^ (2 ^ t)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hN _)
      _ = (Fintype.card F : ℝ) ^ (2 ^ (t + 1)) * ∑ h, Y h ^ (2 ^ (t + 1)) := by
          have e2 : (Fintype.card F : ℝ) ^ (2 ^ (t + 1))
              = (Fintype.card F : ℝ) ^ (2 ^ t) * (Fintype.card F : ℝ) ^ (2 ^ t) := by
            rw [← pow_add, pow_succ, mul_two]
          rw [e2]
          simp only [e]
          ring

/-- The unnormalised cube sum of dimension t. -/
def U (t : ℕ) (g : F → ℝ) : ℝ :=
  ∑ x : F, ∑ h : Fin t → F, ∏ ω : Fin t → Bool, g (x + ∑ j : Fin t, if ω j then h j else 0)

/-- Splitting off the first coordinate. -/
def consE (t : ℕ) (β : Type*) : β × (Fin t → β) ≃ (Fin (t + 1) → β) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by simp
  right_inv f := by simp

lemma prod_cube (t : ℕ) (g : F → ℝ) (x h0 : F) (h' : Fin t → F) :
    ∏ ω : Fin (t + 1) → Bool,
        g (x + ∑ j : Fin (t + 1), if ω j then (Fin.cons h0 h' : Fin (t + 1) → F) j else 0)
      = ∏ ω' : Fin t → Bool, D h0 g (x + ∑ j : Fin t, if ω' j then h' j else 0) := by
  have e : ∀ S : F, g (x + (h0 + S)) * g (x + S) = D h0 g (x + S) := by
    intro S
    unfold D
    rw [mul_comm, add_comm h0 S, ← add_assoc]
  rw [← Fintype.prod_equiv (consE t Bool)
      (fun p : Bool × (Fin t → Bool) => g (x + ∑ j : Fin (t + 1),
        if (Fin.cons p.1 p.2 : Fin (t + 1) → Bool) j
          then (Fin.cons h0 h' : Fin (t + 1) → F) j else 0))
      (fun ω => g (x + ∑ j : Fin (t + 1),
        if ω j then (Fin.cons h0 h' : Fin (t + 1) → F) j else 0))
      (fun p => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.false_eq_true,
    zero_add]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ω' _ => e _

lemma U_succ (t : ℕ) (g : F → ℝ) : U (t + 1) g = ∑ h0 : F, U t (D h0 g) := by
  unfold U
  calc ∑ x : F, ∑ h : Fin (t + 1) → F, ∏ ω : Fin (t + 1) → Bool,
          g (x + ∑ j : Fin (t + 1), if ω j then h j else 0)
      = ∑ x : F, ∑ p : F × (Fin t → F), ∏ ω : Fin (t + 1) → Bool,
          g (x + ∑ j : Fin (t + 1),
            if ω j then (Fin.cons p.1 p.2 : Fin (t + 1) → F) j else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact (Fintype.sum_equiv (consE t F)
          (fun p : F × (Fin t → F) => ∏ ω : Fin (t + 1) → Bool,
            g (x + ∑ j : Fin (t + 1),
              if ω j then (Fin.cons p.1 p.2 : Fin (t + 1) → F) j else 0))
          (fun h => ∏ ω : Fin (t + 1) → Bool,
            g (x + ∑ j : Fin (t + 1), if ω j then h j else 0))
          (fun p => rfl)).symm
    _ = ∑ x : F, ∑ h0 : F, ∑ h' : Fin t → F, ∏ ω' : Fin t → Bool,
          D h0 g (x + ∑ j : Fin t, if ω' j then h' j else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun h0 _ => Finset.sum_congr rfl fun h' _ =>
          prod_cube t g x h0 h'
    _ = _ := Finset.sum_comm

theorem gvn_gen : ∀ (s : ℕ) (c : Fin (s + 1) → F), Function.Injective c →
    ∀ (f : Fin (s + 1) → F → ℝ), (∀ i : Fin s, ∀ x, |f i.castSucc x| ≤ 1) →
    (Fintype.card F : ℝ) ^ (s + 1) * (∑ x, ∑ d, ∏ i, f i (x + c i * d)) ^ (2 ^ s)
      ≤ (Fintype.card F : ℝ) ^ (2 ^ (s + 1)) * U s (f (Fin.last s)) := by
  intro s
  induction s with
  | zero =>
    intro c _ f _
    have h1 : ∑ x, ∑ d, ∏ i : Fin 1, f i (x + c i * d)
        = (Fintype.card F : ℝ) * ∑ y, f 0 y := by
      have h := shift (c 0) (fun y _ => f 0 y)
      simp only [Fin.prod_univ_one]
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : U 0 (f (Fin.last 0)) = ∑ y, f 0 y := by
      simp [U]
    rw [h1, h2]
    exact le_of_eq (by ring)
  | succ s ih =>
    intro c hc f hf
    have hN : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    have ha : Function.Injective (fun i : Fin (s + 1) => c i.succ - c 0) := fun i j h =>
      Fin.succ_injective _ (hc (sub_left_injective h))
    have hlast : c (Fin.last s).succ - c 0 ≠ 0 :=
      sub_ne_zero.mpr (fun h => Fin.succ_ne_zero _ (hc h))
    have e1 : ∑ x, ∑ d, ∏ i, f i (x + c i * d)
        = ∑ y, ∑ d, f 0 y * ∏ i : Fin (s + 1), f i.succ (y + (c i.succ - c 0) * d) := by
      rw [← shift (c 0)
        (fun y d => f 0 y * ∏ i : Fin (s + 1), f i.succ (y + (c i.succ - c 0) * d))]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      ring
    have s1 : (∑ x, ∑ d, ∏ i, f i (x + c i * d)) ^ 2
        ≤ (Fintype.card F : ℝ) * ∑ h, ∑ y, ∑ d, ∏ i : Fin (s + 1),
            D ((c i.succ - c 0) * h) (f i.succ) (y + (c i.succ - c 0) * d) := by
      rw [e1]
      refine (cs_step (f 0) (fun x => by simpa using hf 0 x)
        (fun y d => ∏ i : Fin (s + 1), f i.succ (y + (c i.succ - c 0) * d))).trans
        (le_of_eq ?_)
      congr 1
      rw [sum3]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_add, ← add_assoc]
      rfl
    have s2 : ∀ h, (Fintype.card F : ℝ) ^ (s + 1) * (∑ y, ∑ d, ∏ i : Fin (s + 1),
            D ((c i.succ - c 0) * h) (f i.succ) (y + (c i.succ - c 0) * d)) ^ (2 ^ s)
        ≤ (Fintype.card F : ℝ) ^ (2 ^ (s + 1))
            * U s (D ((c (Fin.last s).succ - c 0) * h) (f (Fin.last (s + 1)))) := by
      intro h
      have h3 := ih (fun i : Fin (s + 1) => c i.succ - c 0) ha
        (fun i => D ((c i.succ - c 0) * h) (f i.succ))
        (fun i x => D_abs (fun z => by
          rw [Fin.succ_castSucc]
          exact hf i.succ z) _ x)
      rwa [Fin.succ_last] at h3
    have hpm := pm s (fun h => ∑ y, ∑ d, ∏ i : Fin (s + 1),
            D ((c i.succ - c 0) * h) (f i.succ) (y + (c i.succ - c 0) * d))
    have hU : U (s + 1) (f (Fin.last (s + 1)))
        = ∑ h, U s (D ((c (Fin.last s).succ - c 0) * h) (f (Fin.last (s + 1)))) := by
      rw [U_succ]
      exact (Fintype.sum_equiv (Equiv.mulLeft₀ _ hlast)
        (fun h => U s (D ((c (Fin.last s).succ - c 0) * h) (f (Fin.last (s + 1)))))
        (fun h0 => U s (D h0 (f (Fin.last (s + 1))))) (fun h => rfl)).symm
    rw [hU]
    have e2 : ∀ z : ℝ, z ^ (2 ^ (s + 1)) = (z ^ 2) ^ (2 ^ s) := by
      intro z
      rw [← pow_mul, pow_succ, mul_comm]
    have e3 : (Fintype.card F : ℝ) ^ (2 ^ (s + 1 + 1))
        = (Fintype.card F : ℝ) ^ (2 ^ s) * (Fintype.card F : ℝ) ^ (2 ^ s)
          * (Fintype.card F : ℝ) ^ (2 ^ (s + 1)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      rw [pow_succ 2 (s + 1), pow_succ 2 s]
      ring
    have h4 := pow_le_pow_left₀ (sq_nonneg (∑ x, ∑ d, ∏ i, f i (x + c i * d))) s1 (2 ^ s)
    rw [mul_pow] at h4
    calc (Fintype.card F : ℝ) ^ (s + 1 + 1) * (∑ x, ∑ d, ∏ i, f i (x + c i * d)) ^ (2 ^ (s + 1))
        = (Fintype.card F : ℝ) ^ (s + 1) * ((Fintype.card F : ℝ)
            * ((∑ x, ∑ d, ∏ i, f i (x + c i * d)) ^ 2) ^ (2 ^ s)) := by
          rw [e2]
          ring
      _ ≤ (Fintype.card F : ℝ) ^ (s + 1) * ((Fintype.card F : ℝ)
            * ((Fintype.card F : ℝ) ^ (2 ^ s) * (∑ h, ∑ y, ∑ d, ∏ i : Fin (s + 1),
              D ((c i.succ - c 0) * h) (f i.succ) (y + (c i.succ - c 0) * d)) ^ (2 ^ s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hN) (pow_nonneg hN _)
      _ = (Fintype.card F : ℝ) ^ (s + 1) * (Fintype.card F : ℝ) ^ (2 ^ s)
            * ((Fintype.card F : ℝ) * (∑ h, ∑ y, ∑ d, ∏ i : Fin (s + 1),
              D ((c i.succ - c 0) * h) (f i.succ) (y + (c i.succ - c 0) * d)) ^ (2 ^ s)) := by
          ring
      _ ≤ (Fintype.card F : ℝ) ^ (s + 1) * (Fintype.card F : ℝ) ^ (2 ^ s)
            * ((Fintype.card F : ℝ) ^ (2 ^ s) * ∑ h, (∑ y, ∑ d, ∏ i : Fin (s + 1),
              D ((c i.succ - c 0) * h) (f i.succ) (y + (c i.succ - c 0) * d)) ^ (2 ^ s)) :=
          mul_le_mul_of_nonneg_left hpm (mul_nonneg (pow_nonneg hN _) (pow_nonneg hN _))
      _ = (Fintype.card F : ℝ) ^ (2 ^ s) * (Fintype.card F : ℝ) ^ (2 ^ s)
            * ∑ h, (Fintype.card F : ℝ) ^ (s + 1) * (∑ y, ∑ d, ∏ i : Fin (s + 1),
              D ((c i.succ - c 0) * h) (f i.succ) (y + (c i.succ - c 0) * d)) ^ (2 ^ s) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card F : ℝ) ^ (2 ^ s) * (Fintype.card F : ℝ) ^ (2 ^ s)
            * ∑ h, (Fintype.card F : ℝ) ^ (2 ^ (s + 1))
              * U s (D ((c (Fin.last s).succ - c 0) * h) (f (Fin.last (s + 1)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => s2 h)
            (mul_nonneg (pow_nonneg hN _) (pow_nonneg hN _))
      _ = _ := by
          rw [← Finset.mul_sum, e3]
          ring

theorem gvn_final (s : ℕ) (c : Fin (s + 1) → F) (hc : Function.Injective c)
    (f : Fin (s + 1) → F → ℝ) (hf : ∀ i : Fin s, ∀ x, |f i.castSucc x| ≤ 1) :
    (∑ x, ∑ d, ∏ i, f i (x + c i * d)) ^ (2 ^ s)
      ≤ (Fintype.card F : ℝ) ^ (2 ^ (s + 1) - s - 1) * U s (f (Fin.last s)) := by
  have h := gvn_gen s c hc f hf
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hle : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
  have hsplit : (Fintype.card F : ℝ) ^ (2 ^ (s + 1))
      = (Fintype.card F : ℝ) ^ (s + 1) * (Fintype.card F : ℝ) ^ (2 ^ (s + 1) - s - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos hcard _)

end OMAGvNGen

namespace OMAU3Count

open Finset OMAGvNGen

variable {F : Type*} [Field F] [Fintype F]

lemma U_zero (g : F → ℝ) : U 0 g = ∑ x, g x := by
  unfold U
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- The cube sum of dimension 3 written out. -/
lemma U3 (g : F → ℝ) : U 3 g = ∑ x, ∑ h₁, ∑ h₂, ∑ h₃,
    g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
    g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃) := by
  have e3 : U 3 g = ∑ a, U 2 (D a g) := U_succ 2 g
  have e2 : ∀ k : F → ℝ, U 2 k = ∑ b, U 1 (D b k) := fun k => U_succ 1 k
  have e1 : ∀ k : F → ℝ, U 1 k = ∑ c, U 0 (D c k) := fun k => U_succ 0 k
  rw [e3]
  simp_rw [e2, e1, U_zero]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [D]
  rw [show x + b + a = x + a + b by ring, show x + c + a = x + a + c by ring,
    show x + c + b = x + b + c by ring, show x + b + c + a = x + a + b + c by ring]
  ring

/-- The inequality `gvn_final` for four functions and explicit shifts. -/
lemma gvn4 (c0 c1 c2 c3 : F) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) (g0 g1 g2 g3 : F → ℝ)
    (b0 : ∀ x, |g0 x| ≤ 1) (b1 : ∀ x, |g1 x| ≤ 1) (b2 : ∀ x, |g2 x| ≤ 1) :
    (∑ x, ∑ d, g0 (x + c0 * d) * g1 (x + c1 * d) * g2 (x + c2 * d) * g3 (x + c3 * d)) ^ 8
      ≤ (Fintype.card F : ℝ) ^ 12 * U 3 g3 := by
  have hc : Function.Injective ![c0, c1, c2, c3] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hij h01 | exact absurd hij.symm h01
        | exact absurd hij h02 | exact absurd hij.symm h02
        | exact absurd hij h03 | exact absurd hij.symm h03
        | exact absurd hij h12 | exact absurd hij.symm h12
        | exact absurd hij h13 | exact absurd hij.symm h13
        | exact absurd hij h23 | exact absurd hij.symm h23
  have hf : ∀ i : Fin 3, ∀ x, |(![g0, g1, g2, g3] : Fin 4 → F → ℝ) i.castSucc x| ≤ 1 := by
    intro i
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
  have h : (∑ x : F, ∑ d : F, ∏ i : Fin 4,
      (![g0, g1, g2, g3] : Fin 4 → F → ℝ) i (x + (![c0, c1, c2, c3] : Fin 4 → F) i * d)) ^ 8
      ≤ (Fintype.card F : ℝ) ^ 12 * U 3 g3 :=
    gvn_final 3 ![c0, c1, c2, c3] hc ![g0, g1, g2, g3] hf
  simp only [Fin.prod_univ_four] at h
  exact h

/-- The four-term form along x, x + d, x + 2d, x + 3d. -/
def L4 (g0 g1 g2 g3 : F → ℝ) : ℝ :=
  ∑ x : F, ∑ d : F, g0 (x + 0 * d) * g1 (x + 1 * d) * g2 (x + 2 * d) * g3 (x + 3 * d)

/-- A set without nontrivial 4-term progressions and with density α, 2 ≤ α^3 |F|, has a large
cube sum of dimension 3 for its balanced indicator. -/
theorem count [DecidableEq F] (E : Finset F)
    (h1 : (1 : F) ≠ 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hfree : ¬ ∃ a d : F, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : F) * d ∈ E)
    (α : ℝ) (hα : α = (E.card : ℝ) / (Fintype.card F : ℝ))
    (hd : 2 ≤ α ^ 3 * (Fintype.card F : ℝ)) :
    (Fintype.card F : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      U 3 (fun x => (if x ∈ E then (1 : ℝ) else 0) - α) := by
  set Q : ℝ := (Fintype.card F : ℝ) with hQdef
  have hQ : 0 < Q := by
    rw [hQdef]
    exact_mod_cast Fintype.card_pos
  have hα0 : 0 ≤ α := by
    rw [hα]
    positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hQ, hQdef]
    exact_mod_cast Finset.card_le_univ E
  have hcard : (E.card : ℝ) = α * Q := by
    rw [hα]
    field_simp
  set i1 : F → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0 with hi1
  set f : F → ℝ := fun x => i1 x - α with hf
  set k : F → ℝ := fun _ => α with hk
  have bi : ∀ x, |i1 x| ≤ 1 := by
    intro x
    simp only [hi1]
    split_ifs <;> simp
  have bk : ∀ x, |k x| ≤ 1 := fun _ => abs_le.mpr ⟨by linarith, hα1⟩
  have mem : ∀ y, i1 y ≠ 0 → y ∈ E := by
    intro y hy
    by_contra hn
    exact hy (if_neg hn)
  -- distinctness of 0, 1, 2, 3
  have n01 : (0 : F) ≠ 1 := fun h => h1 h.symm
  have n02 : (0 : F) ≠ 2 := fun h => h2 h.symm
  have n03 : (0 : F) ≠ 3 := fun h => h3 h.symm
  have n12 : (1 : F) ≠ 2 := fun h => h1 (by linear_combination -h)
  have n13 : (1 : F) ≠ 3 := fun h => h2 (by linear_combination -h)
  have n23 : (2 : F) ≠ 3 := fun h => h1 (by linear_combination -h)
  -- the count of progressions inside E
  have hA : L4 i1 i1 i1 i1 = E.card := by
    unfold L4
    have hx : ∀ x : F, ∑ d : F, i1 (x + 0 * d) * i1 (x + 1 * d) * i1 (x + 2 * d) * i1 (x + 3 * d)
        = i1 x := by
      intro x
      rw [Finset.sum_eq_single (0 : F)]
      · simp only [mul_zero, add_zero]
        by_cases hxE : x ∈ E <;> simp [hi1, hxE]
      · intro d _ hd0
        by_contra hne
        have m3 := mem _ (right_ne_zero_of_mul hne)
        have hne2 := left_ne_zero_of_mul hne
        have m2 := mem _ (right_ne_zero_of_mul hne2)
        have hne1 := left_ne_zero_of_mul hne2
        have m1 := mem _ (right_ne_zero_of_mul hne1)
        have m0 := mem _ (left_ne_zero_of_mul hne1)
        apply hfree
        refine ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using m0
        · simpa using m1
        · simpa using m2
        · simpa using m3
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hx]
    simp [hi1]
  -- telescoping
  have hsum : L4 f i1 i1 i1 + L4 k f i1 i1 + L4 k k f i1 + L4 k k k f
      = (E.card : ℝ) - Q ^ 2 * α ^ 4 := by
    rw [← hA]
    unfold L4
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hconst : Q ^ 2 * α ^ 4 = ∑ _x : F, ∑ _d : F, α ^ 4 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hQdef]
      ring
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hf, hk]
    ring
  -- each of the four forms is controlled by the cube sum of f
  have hT0 : (L4 f i1 i1 i1) ^ 8 ≤ Q ^ 12 * U 3 f := by
    have h := gvn4 (1 : F) 2 3 0 n12 n13 n01.symm n23 n02.symm n03.symm i1 i1 i1 f bi bi bi
    have e : L4 f i1 i1 i1 = ∑ x : F, ∑ d : F,
        i1 (x + 1 * d) * i1 (x + 2 * d) * i1 (x + 3 * d) * f (x + 0 * d) := by
      unfold L4
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [e]
    exact h
  have hT1 : (L4 k f i1 i1) ^ 8 ≤ Q ^ 12 * U 3 f := by
    have h := gvn4 (0 : F) 2 3 1 n02 n03 n01 n23 n12.symm n13.symm k i1 i1 f bk bi bi
    have e : L4 k f i1 i1 = ∑ x : F, ∑ d : F,
        k (x + 0 * d) * i1 (x + 2 * d) * i1 (x + 3 * d) * f (x + 1 * d) := by
      unfold L4
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [e]
    exact h
  have hT2 : (L4 k k f i1) ^ 8 ≤ Q ^ 12 * U 3 f := by
    have h := gvn4 (0 : F) 1 3 2 n01 n03 n02 n13 n12 n23.symm k k i1 f bk bk bi
    have e : L4 k k f i1 = ∑ x : F, ∑ d : F,
        k (x + 0 * d) * k (x + 1 * d) * i1 (x + 3 * d) * f (x + 2 * d) := by
      unfold L4
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [e]
    exact h
  have hT3 : (L4 k k k f) ^ 8 ≤ Q ^ 12 * U 3 f :=
    gvn4 (0 : F) 1 2 3 n01 n02 n03 n12 n13 n23 k k k f bk bk bk
  -- conclusion
  by_contra hlt
  have hlt' : U 3 f < Q ^ 4 * (α ^ 4 / 8) ^ 8 := lt_of_not_ge hlt
  set m : ℝ := α ^ 4 * Q ^ 2 / 8 with hm
  have hm0 : 0 ≤ m := by
    rw [hm]
    positivity
  have hB : Q ^ 12 * U 3 f < m ^ 8 := by
    calc Q ^ 12 * U 3 f < Q ^ 12 * (Q ^ 4 * (α ^ 4 / 8) ^ 8) :=
          mul_lt_mul_of_pos_left hlt' (pow_pos hQ 12)
      _ = m ^ 8 := by
          rw [hm]
          ring
  have habs : ∀ T : ℝ, T ^ 8 ≤ Q ^ 12 * U 3 f → |T| < m := by
    intro T hT
    have h8 : |T| ^ 8 < m ^ 8 := by
      rw [Even.pow_abs (by decide) T]
      exact lt_of_le_of_lt hT hB
    exact lt_of_pow_lt_pow_left₀ 8 hm0 h8
  have a0 := habs _ hT0
  have a1 := habs _ hT1
  have a2 := habs _ hT2
  have a3 := habs _ hT3
  have hkey : α * Q * 2 ≤ α ^ 4 * Q ^ 2 := by
    have := mul_le_mul_of_nonneg_left hd (mul_nonneg hα0 hQ.le)
    nlinarith [this]
  rw [hcard] at hsum
  have := neg_abs_le (L4 f i1 i1 i1)
  have := neg_abs_le (L4 k f i1 i1)
  have := neg_abs_le (L4 k k f i1)
  have := neg_abs_le (L4 k k k f)
  rw [hm] at a0 a1 a2 a3
  linarith

end OMAU3Count

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16_H2_R1.H1 := by
  intro q _ E _ hfree α f hd
  have hq : q.Prime := Fact.out
  by_cases h5 : q < 5
  · exfalso
    have hd' : 2 ≤ ((E.card : ℝ) / (q : ℝ)) ^ 3 * (q : ℝ) := hd
    have hle : E.card ≤ q := by
      have := Finset.card_le_univ E
      rwa [ZMod.card] at this
    have hq23 : q = 2 ∨ q = 3 := by
      have h2le := hq.two_le
      have h4 : q ≠ 4 := by
        intro h
        have h' : Nat.Prime 4 := h ▸ hq
        exact absurd h' (by decide)
      omega
    have huniv : E.card = q → False := by
      intro hc
      have hE : E = Finset.univ := Finset.eq_univ_of_card E (by rw [hc, ZMod.card])
      exact hfree ⟨0, 1, one_ne_zero, fun i _ => by rw [hE]; exact Finset.mem_univ _⟩
    rcases hq23 with hq2 | hq3
    · have hc : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
      rcases hc with h | h | h
      · rw [h, hq2] at hd'
        norm_num at hd'
      · rw [h, hq2] at hd'
        norm_num at hd'
      · exact huniv (by omega)
    · have hc : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
      rcases hc with h | h | h | h
      · rw [h, hq3] at hd'
        norm_num at hd'
      · rw [h, hq3] at hd'
        norm_num at hd'
      · rw [h, hq3] at hd'
        norm_num at hd'
      · exact huniv (by omega)
  · have hn : ∀ n : ℕ, 0 < n → n < 5 → ((n : ℕ) : ZMod q) ≠ 0 := by
      intro n h0 hn5 h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd h0 h) (by omega)
    have h1 : (1 : ZMod q) ≠ 0 := one_ne_zero
    have h2 : (2 : ZMod q) ≠ 0 := by simpa using hn 2 (by norm_num) (by norm_num)
    have h3 : (3 : ZMod q) ≠ 0 := by simpa using hn 3 (by norm_num) (by norm_num)
    have hd2 : 2 ≤ α ^ 3 * (Fintype.card (ZMod q) : ℝ) := by
      rw [ZMod.card]
      exact hd
    have key := OMAU3Count.count E h1 h2 h3 hfree α (by rw [ZMod.card]) hd2
    rw [OMAU3Count.U3, ZMod.card] at key
    exact key

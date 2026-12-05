import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# A mixed-radix colouring with no monochromatic three-term progression

Step H1 of reduction R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R1.H2.R1 of Erdős 142 (reduction by
@Satoshi-Kusumoto): for all a, b, c there is a colouring of ℕ with 2^a 3^b 4^c colours with no
monochromatic x, x + d, x + 2d (d > 0) inside [1, 2 · 4^a 12^b 37^c]. A product construction
from three cyclic colourings.

Proof. The residues mod 4, mod 12 and mod 37 have colourings with 2, 3 and 4 colours in which
no three-term progression with nonzero difference is monochromatic (checked by `decide`; the
last is the colouring of Z/37 by quartic residue classes). Such a colouring of period m gives a
colouring of ℕ in which every monochromatic progression has difference divisible by m (`base`).
If c₁ and c₂ have this property for M₁ and M₂, then a ↦ (c₁ a, c₂ (a / M₁)) has it for M₁ M₂
(`comp`), so there is a colouring with 2^a 3^b 4^c colours for M = 4^a 12^b 37^c (`mixed`).
A progression inside [1, 2M] has 0 < d < M, so M does not divide d.
-/

namespace OMAMixed

/-- Cyclic colourings of the residues mod 4, 12 and 37 with 2, 3 and 4 colours in which
a + c = 2 b forces b = a. The last one is the colouring by quartic residue classes. -/
def g4 (n : ℕ) : ℕ := [0, 0, 1, 1].getD n 0

def g12 (n : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD n 0

def g37 (n : ℕ) : ℕ := [0, 0, 1, 2, 2, 3, 3, 0, 3, 0, 0, 2, 0, 3, 1, 1, 0, 3, 1, 3, 1, 2, 3, 3,
  1, 2, 0, 2, 2, 1, 2, 1, 1, 0, 0, 3, 2].getD n 0

theorem g4_lt : ∀ r < 4, g4 r < 2 := by decide

theorem g4_spec : ∀ r < 4, ∀ s < 4, g4 r = g4 ((r + s) % 4) →
    g4 ((r + s) % 4) = g4 ((r + 2 * s) % 4) → s = 0 := by decide

theorem g12_lt : ∀ r < 12, g12 r < 3 := by decide

theorem g12_spec : ∀ r < 12, ∀ s < 12, g12 r = g12 ((r + s) % 12) →
    g12 ((r + s) % 12) = g12 ((r + 2 * s) % 12) → s = 0 := by decide

theorem g37_lt : ∀ r < 37, g37 r < 4 := by decide

theorem g37_spec : ∀ r < 37, ∀ s < 37, g37 r = g37 ((r + s) % 37) →
    g37 ((r + s) % 37) = g37 ((r + 2 * s) % 37) → s = 0 := by decide

/-- A periodic table colouring gives a colouring of ℕ in which every monochromatic three-term
progression has difference divisible by the period. -/
theorem base (m K : ℕ) (hm : 0 < m) (g : ℕ → ℕ) (hlt : ∀ r < m, g r < K)
    (hspec : ∀ r < m, ∀ s < m, g r = g ((r + s) % m) →
      g ((r + s) % m) = g ((r + 2 * s) % m) → s = 0) :
    ∃ c : ℕ → Fin K, ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → m ∣ t := by
  refine ⟨fun a => ⟨g (a % m), hlt _ (Nat.mod_lt _ hm)⟩, ?_⟩
  intro a t h1 h2
  have d1 : g (a % m) = g ((a + t) % m) := congrArg Fin.val h1
  have d2 : g ((a + t) % m) = g ((a + 2 * t) % m) := congrArg Fin.val h2
  have m1 : (a + t) % m = (a % m + t % m) % m := Nat.add_mod _ _ _
  have m2 : (a + 2 * t) % m = (a % m + 2 * (t % m)) % m := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (a % m) (2 * (t % m)), Nat.mod_mod,
      Nat.mul_mod 2 (t % m), Nat.mod_mod]
  rw [m1] at d1 d2
  rw [m2] at d2
  have hs := hspec (a % m) (Nat.mod_lt _ hm) (t % m) (Nat.mod_lt _ hm) d1 d2
  exact Nat.dvd_of_mod_eq_zero hs

/-- Product of two such colourings: colour a by the pair of colours of a and of a / M1. -/
theorem comp (K1 M1 K2 M2 : ℕ) (hM1 : 0 < M1)
    (h1 : ∃ c : ℕ → Fin K1, ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → M1 ∣ t)
    (h2 : ∃ c : ℕ → Fin K2, ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → M2 ∣ t) :
    ∃ c : ℕ → Fin (K1 * K2), ∀ a t : ℕ,
      c a = c (a + t) → c (a + t) = c (a + 2 * t) → M1 * M2 ∣ t := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨fun a => finProdFinEquiv (c1 a, c2 (a / M1)), ?_⟩
  intro a t e1 e2
  have f1 := finProdFinEquiv.injective e1
  have f2 := finProdFinEquiv.injective e2
  have a1 : c1 a = c1 (a + t) := congrArg Prod.fst f1
  have a2 : c1 (a + t) = c1 (a + 2 * t) := congrArg Prod.fst f2
  have b1 : c2 (a / M1) = c2 ((a + t) / M1) := congrArg Prod.snd f1
  have b2 : c2 ((a + t) / M1) = c2 ((a + 2 * t) / M1) := congrArg Prod.snd f2
  obtain ⟨t', rfl⟩ := hc1 a t a1 a2
  have q1 : (a + M1 * t') / M1 = a / M1 + t' := Nat.add_mul_div_left _ _ hM1
  have q2 : (a + 2 * (M1 * t')) / M1 = a / M1 + 2 * t' := by
    have e : a + 2 * (M1 * t') = a + M1 * (2 * t') := by ring
    rw [e]
    exact Nat.add_mul_div_left _ _ hM1
  rw [q1] at b1 b2
  rw [q2] at b2
  exact Nat.mul_dvd_mul_left M1 (hc2 (a / M1) t' b1 b2)

/-- Powers of such a colouring. -/
theorem pow (K M : ℕ) (hM : 0 < M)
    (h : ∃ c : ℕ → Fin K, ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → M ∣ t) :
    ∀ n : ℕ, ∃ c : ℕ → Fin (K ^ n), ∀ a t : ℕ,
      c a = c (a + t) → c (a + t) = c (a + 2 * t) → M ^ n ∣ t := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => ⟨0, by norm_num⟩, fun a t _ _ => by simp⟩
  | succ n ih =>
    have h3 := comp (K ^ n) (M ^ n) K M (pow_pos hM n) ih h
    rw [pow_succ, pow_succ]
    exact h3

/-- The mixed-radix colouring with 2^a 3^b 4^c colours. -/
theorem mixed (a b c : ℕ) : ∃ p : ℕ → Fin (2 ^ a * 3 ^ b * 4 ^ c), ∀ x t : ℕ,
    p x = p (x + t) → p (x + t) = p (x + 2 * t) → 4 ^ a * 12 ^ b * 37 ^ c ∣ t := by
  have b4 := pow 2 4 (by norm_num) (base 4 2 (by norm_num) g4 g4_lt g4_spec) a
  have b12 := pow 3 12 (by norm_num) (base 12 3 (by norm_num) g12 g12_lt g12_spec) b
  have b37 := pow 4 37 (by norm_num) (base 37 4 (by norm_num) g37 g37_lt g37_spec) c
  exact comp (2 ^ a * 3 ^ b) (4 ^ a * 12 ^ b) (4 ^ c) (37 ^ c) (by positivity)
    (comp (2 ^ a) (4 ^ a) (3 ^ b) (12 ^ b) (by positivity) b4 b12) b37

end OMAMixed

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b c
  obtain ⟨p, hp⟩ := OMAMixed.mixed a b c
  refine ⟨p, ?_⟩
  rintro x d hx hd hle ⟨e1, e2⟩
  have hdvd := hp x d e1 e2
  have hM := Nat.le_of_dvd hd hdvd
  omega

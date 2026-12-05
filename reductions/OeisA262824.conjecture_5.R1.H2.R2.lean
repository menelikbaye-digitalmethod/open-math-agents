import OMAReductions.R_OeisA262824_conjecture_5_R1
import Mathlib.Data.Nat.Bitwise

/-!
# A primitive-target reduction for Sun's mixed-power representation

A kernel-evaluated shifted bitset covers all targets through 2^20. The method
of recovering witnesses follows the sibling reduction OeisA262824.conjecture_1.R2.
Weighted homogeneity extends this certificate to every twelfth-power multiple.
Strong induction then removes all nonprimitive targets. The two remaining steps
are explicit half-size equations for odd and even twelfth-power-free targets.
The parity equivalences are proved in both directions below.
-/

namespace OMA.R_OeisA262824_conjecture_5_R1_H2_R2

theorem bit_witness (inputs : List ℕ) (f : ℕ → ℕ) (seed i : ℕ)
    (h : (inputs.foldr (fun u acc => (seed <<< f u) ||| acc) 0).testBit i = true) :
    ∃ u, f u ≤ i ∧ seed.testBit (i - f u) = true := by
  induction inputs with
  | nil => simp at h
  | cons u us ih =>
    simp only [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim (fun hu => ⟨u, hu⟩) ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Every integer through 2^20, inclusive, is a mixed-power sum. -/
theorem through_two_pow_twenty (n : ℕ) (hn : n ≤ 1048576) :
    ∃ w x y z : ℕ, n = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4 := by
  let layer (count : ℕ) (f : ℕ → ℕ) (seed : ℕ) :=
    (List.range count).foldr (fun u acc => (seed <<< f u) ||| acc) 0
  let squares := layer 128 (fun w => 2 * w ^ 2) 1
  let cubes := layer 102 (fun x => x ^ 3) squares
  let weighted := layer 65 (fun y => 4 * y ^ 3) cubes
  let sums := layer 33 (fun z => z ^ 4) weighted
  have complete : sums % 2 ^ 1048577 = 2 ^ 1048577 - 1 := by decide +kernel
  have bit := congrArg (fun a : ℕ => a.testBit n) complete
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    show decide (n < 1048577) = true by simp [show n < 1048577 by omega],
    Bool.true_and] at bit
  obtain ⟨z, hz, bz⟩ := bit_witness _ _ _ _ bit
  obtain ⟨y, hy, by'⟩ := bit_witness _ _ _ _ bz
  obtain ⟨x, hx, bx⟩ := bit_witness _ _ _ _ by'
  obtain ⟨w, hw, bw⟩ := bit_witness _ _ _ _ bx
  change (1 : ℕ).testBit (n - z ^ 4 - 4 * y ^ 3 - x ^ 3 - 2 * w ^ 2) = true at bw
  have last := Nat.testBit_two_pow_sub_one 1 (n - z ^ 4 - 4 * y ^ 3 - x ^ 3 - 2 * w ^ 2)
  change (1 : ℕ).testBit _ = _ at last
  rw [last, decide_eq_true_eq] at bw
  exact ⟨w, x, y, z, by omega⟩

/-- An odd target has exactly one odd coordinate among the unweighted cube and the quartic. -/
theorem odd_forms (k : ℕ) :
    (∃ w x y z : ℕ, 2*k+1 = 2*w^2+x^3+4*y^3+z^4) ↔
    ∃ w a y b : ℕ,
      let base := w^2 + 4*a^3 + 2*y^3 + 8*b^4
      k = base + (6*a^2+3*a) ∨ k = base + (16*b^3+12*b^2+4*b) := by
  constructor
  · rintro ⟨w,x,y,z,h⟩
    obtain ⟨a,ha⟩ : ∃ a, x = 2*a ∨ x = 2*a+1 := ⟨x/2, by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, z = 2*b ∨ z = 2*b+1 := ⟨z/2, by omega⟩
    refine ⟨w,a,y,b,?_⟩
    dsimp only
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | left; nlinarith only [h] | right; nlinarith only [h] | ring_nf at h; omega
  · rintro ⟨w,a,y,b,h⟩
    dsimp only at h
    rcases h with h | h
    · exact ⟨w,2*a+1,y,2*b,by nlinarith only [h]⟩
    · exact ⟨w,2*a,y,2*b+1,by nlinarith only [h]⟩

/-- For an even target the cube and quartic coordinates have the same parity. -/
theorem even_forms (k : ℕ) :
    (∃ w x y z : ℕ, 2*k = 2*w^2+x^3+4*y^3+z^4) ↔
    ∃ w a y b : ℕ,
      let base := w^2 + 4*a^3 + 2*y^3 + 8*b^4
      k = base ∨ k = base + (6*a^2+3*a) + (16*b^3+12*b^2+4*b) + 1 := by
  constructor
  · rintro ⟨w,x,y,z,h⟩
    obtain ⟨a,ha⟩ : ∃ a, x = 2*a ∨ x = 2*a+1 := ⟨x/2, by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, z = 2*b ∨ z = 2*b+1 := ⟨z/2, by omega⟩
    refine ⟨w,a,y,b,?_⟩
    dsimp only
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | left; nlinarith only [h] | right; nlinarith only [h] | ring_nf at h; omega
  · rintro ⟨w,a,y,b,h⟩
    dsimp only at h
    rcases h with h | h
    · exact ⟨w,2*a,y,2*b,by nlinarith only [h]⟩
    · exact ⟨w,2*a+1,y,2*b+1,by nlinarith only [h]⟩

/-- The variable weights are 6, 4, 4 and 3, respectively. -/
theorem scale (t n : ℕ) (h : ∃ w x y z : ℕ, n = 2*w^2+x^3+4*y^3+z^4) :
    ∃ w x y z : ℕ, t^12*n = 2*w^2+x^3+4*y^3+z^4 := by
  obtain ⟨w,x,y,z,rfl⟩ := h
  exact ⟨t^6*w,t^4*x,t^4*y,t^3*z,by ring⟩

/-- Every twelfth-power multiple of the certified interval is covered unconditionally. -/
theorem finite_power_family (t n : ℕ) (hn : n ≤ 1048576) :
    ∃ w x y z : ℕ, t^12*n = 2*w^2+x^3+4*y^3+z^4 :=
  scale t n (through_two_pow_twenty n hn)

/-- Odd twelfth-power-free targets above the initial interval. -/
def H1 : Prop := ∀ k : ℕ, 1048576 < 2*k+1 →
    (∀ p : ℕ, p.Prime → ¬ p^12 ∣ 2*k+1) →
    ∃ w a y b : ℕ,
      let base := w^2 + 4*a^3 + 2*y^3 + 8*b^4
      k = base + (6*a^2+3*a) ∨ k = base + (16*b^3+12*b^2+4*b)

/-- Even twelfth-power-free targets above the initial interval. -/
def H2 : Prop := ∀ k : ℕ, 1048576 < 2*k →
    (∀ p : ℕ, p.Prime → ¬ p^12 ∣ 2*k) →
    ∃ w a y b : ℕ,
      let base := w^2 + 4*a^3 + 2*y^3 + 8*b^4
      k = base ∨ k = base + (6*a^2+3*a) + (16*b^3+12*b^2+4*b) + 1

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_5_R1.H2 := by
  intro odd even n hn
  clear hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 1048576
    · exact through_two_pow_twenty n small
    by_cases primitive : ∀ p : ℕ, p.Prime → ¬ p^12 ∣ n
    · obtain ⟨k,hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
      rcases hk with rfl | rfl
      · exact (even_forms k).mpr (even k (by omega) primitive)
      · exact (odd_forms k).mpr (odd k (by omega) primitive)
    · push Not at primitive
      obtain ⟨p,hp,k,hk⟩ := primitive
      have hp12 : 1 < p^12 := one_lt_pow₀ hp.one_lt (by decide)
      have hkpos : 0 < k := by
        by_contra! hz
        have : k = 0 := by omega
        simp [this] at hk
        omega
      have hkn : k < n := by
        rw [hk]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp12 hkpos
      rw [hk]
      exact scale p k (ih k hkn)

end OMA.R_OeisA262824_conjecture_5_R1_H2_R2

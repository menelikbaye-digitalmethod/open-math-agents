import OMAReductions.R_OeisA262824_conjecture_3_R1
import Mathlib.Data.Finset.Prod

-- Reduction OeisA262824.conjecture_3.R1.H2.R2 of step OeisA262824.conjecture_3.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA262824_conjecture_3_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 4999 < n → n ≤ 8000 →
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 8000 < n →
    (((Finset.range 8).product (Finset.range 2)).filter fun p : ℕ × ℕ =>
      ¬ ∃ w x y : ℕ, n - (3 * p.1 ^ 4 + p.2) = w ^ 2 + x ^ 3 + 2 * y ^ 3).card ≤ 7

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_3_R1.H2 := by
  classical
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 8000
  · exact h1 n hn hsmall
  · have hlarge : 8000 < n := Nat.lt_of_not_ge hsmall
    by_contra hnone
    refine (Nat.not_succ_le_self 7) (le_trans ?_ (h2 n hlarge))
    calc
      8 = (Finset.range 8).card := (Finset.card_range 8).symm
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun z : ℕ => (z, 0))
        · intro z hz
          change z ∈ Finset.range 8 at hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, by simp⟩, ?_⟩
          rintro ⟨w, x, y, h⟩
          have hz' : z ≤ 7 := Nat.le_of_lt_succ (Finset.mem_range.mp hz)
          have hshift : 3 * z ^ 4 ≤ n := by
            calc
              3 * z ^ 4 ≤ 3 * 7 ^ 4 :=
                Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hz' 4)
              _ ≤ 8000 := by decide
              _ ≤ n := Nat.le_of_lt hlarge
          change n - 3 * z ^ 4 = w ^ 2 + x ^ 3 + 2 * y ^ 3 at h
          refine hnone ⟨w, x, y, z, ?_⟩
          calc
            n = (n - 3 * z ^ 4) + 3 * z ^ 4 := (Nat.sub_add_cancel hshift).symm
            _ = _ := by rw [h]
        · intro a _ b _ hab
          exact congrArg Prod.fst hab

end OMA.R_OeisA262824_conjecture_3_R1_H2_R2

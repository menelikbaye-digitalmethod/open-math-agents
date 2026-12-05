import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1
import Mathlib.Data.Nat.ModEq

open Finset AdditiveCombinatorics in
theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H1 := by
  classical
  intro A g m hm cover cap
  let T : Set ℕ := {x | x % m ∈ A ∧ x / m ∈ A}
  change (∀ n, ∃ a ∈ T, ∃ b ∈ T, a + b = n) ∧ ∀ n, sumRep T n ≤ 2 * g ^ 2
  constructor
  · intro n
    obtain ⟨r, hr, s, hs, hrs⟩ := cover (n % m)
    obtain ⟨u, hu, v, hv, huv⟩ := cover (n / m)
    have hmod := Nat.mod_lt n hm
    have hrm : r < m := by omega
    have hsm : s < m := by omega
    have lift {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (ham : a < m) : a + m * b ∈ T := by
      change (a + m * b) % m ∈ A ∧ (a + m * b) / m ∈ A
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ham, Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt ham, zero_add]
      exact ⟨ha, hb⟩
    refine ⟨r + m * u, lift hr hu hrm, s + m * v, lift hs hv hsm, ?_⟩
    calc
      _ = (r + s) + m * (u + v) := by rw [Nat.mul_add]; ac_rfl
      _ = n := by rw [hrs, huv, Nat.mod_add_div]
  · intro n
    let count (B : Set ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
      (antidiagonal k).filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)
    have mem_count {B : Set ℕ} {k a b : ℕ} :
        (a,b) ∈ count B k ↔ a + b = k ∧ a ∈ B ∧ b ∈ B := by
      simp [count]
    let C0 := count A (n % m) ×ˢ count A (n / m)
    let C1 := count A (n % m + m) ×ˢ count A (n / m - 1)
    let digits (p : ℕ × ℕ) :=
      ((p.1 % m, p.2 % m), (p.1 / m, p.2 / m))
    have maps : Set.MapsTo digits (count T n : Set (ℕ × ℕ))
        ((C0 ∪ C1 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : Set _) := by
      intro p hp
      obtain ⟨a,b⟩ := p
      obtain ⟨hab, ha, hb⟩ := mem_count.mp (mem_coe.mp hp)
      change a % m ∈ A ∧ a / m ∈ A at ha
      change b % m ∈ A ∧ b / m ∈ A at hb
      apply mem_coe.mpr
      apply mem_union.mpr
      by_cases carry : m ≤ a % m + b % m
      · right
        refine mem_product.mpr ⟨mem_count.mpr ⟨?_, ha.1, hb.1⟩,
          mem_count.mpr ⟨?_, ha.2, hb.2⟩⟩
        · symm
          simpa only [hab] using Nat.add_mod_add_of_le_add_mod carry
        · have e := Nat.add_div_eq_of_le_mod_add_mod carry hm
          rw [hab] at e
          change a / m + b / m = n / m - 1
          rw [e, Nat.add_sub_cancel]
      · left
        have hc : a % m + b % m < m := Nat.lt_of_not_ge carry
        refine mem_product.mpr ⟨mem_count.mpr ⟨?_, ha.1, hb.1⟩,
          mem_count.mpr ⟨?_, ha.2, hb.2⟩⟩
        · symm
          simpa only [hab] using Nat.add_mod_of_add_mod_lt hc
        · symm
          simpa only [hab] using Nat.add_div_eq_of_add_mod_lt hc
    let combine (p : (ℕ × ℕ) × (ℕ × ℕ)) :=
      (p.1.1 + m * p.2.1, p.1.2 + m * p.2.2)
    have hleft : Function.LeftInverse combine digits := by
      intro p
      exact Prod.ext (Nat.mod_add_div p.1 m) (Nat.mod_add_div p.2 m)
    have rect (r q : ℕ) : (count A r ×ˢ count A q).card ≤ g ^ 2 := by
      rw [card_product, pow_two]
      exact Nat.mul_le_mul (by simpa only [sumRep_def, count] using cap r)
        (by simpa only [sumRep_def, count] using cap q)
    have le : (count T n).card ≤ (C0 ∪ C1).card :=
      card_le_card_of_injOn digits maps hleft.injective.injOn
    rw [sumRep_def]
    change (count T n).card ≤ 2 * g ^ 2
    exact le.trans ((card_union_le C0 C1).trans (by
      rw [two_mul]
      exact Nat.add_le_add (rect _ _) (rect _ _)))

import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1

/-!
For the coprime remainder of A004290, explicit decimal block constructions
give short binary multiples for four infinite families. Any divisor of one
of their moduli inherits the same multiple. Its length bound still works
at every larger decimal width. This removes divisors of all four families
from the remaining search.
-/
namespace OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop := ∀ a j : ℕ, 2 ≤ a → a ≤ 9 → 5 ≤ j →
  ∃ m < (10 ^ (9 * (j)) - 1) / 9, 0 < m ∧ (10^j-a) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

def H2 : Prop :=
  (∀ l : List ℕ, (∀ d ∈ l, d ≤ 1) → 0 < Nat.ofDigits 10 l →
    ∃ m < (10 ^ (9 * (l.length)) - 1) / 9, 0 < m ∧ (10^l.length - 9 * Nat.ofDigits 10 l) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
  (∀ l : List (Fin 3), 0 < l.length →
    let a := Nat.ofDigits 10 (l.map (fun d => if d = 0 then 0 else 1))
    let b := Nat.ofDigits 10 (l.map (fun d => if d = 2 then 1 else 0))
    1+9*a < 10^l.length →
    ∃ m < (10 ^ (9 * (2*l.length)) - 1) / 9, 0 < m ∧ (10^l.length * (1+9*a) + (1+9*b)) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1)

def H3 : Prop := ∀ d q j : ℕ, 0 < d → d ≤ 9 → 0 < q → q ≤ (10^j-1)/9 → d*q < 10^j-1 →
    (∀ x ∈ Nat.digits 10 q, x = 0 ∨ x = 1) →
  ∃ m < (10 ^ (9 * (j)) - 1) / 9, 0 < m ∧ (d*q) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

def H4 : Prop :=
  ∀ k n : ℕ, 0 < n → n < 10 ^ k - 1 → 10 ^ 5 - 1 ≤ n → Nat.Coprime n 10 →
    (∀ t : ℕ, 0 < t → t ≤ k → ¬ n ∣ 10 ^ t - 1) →
    (∀ t : ℕ, 0 < t → t < 9 * k → ¬ 9 * n ∣ 10 ^ t - 1) →
    (8 ≤ k → ¬ n ∣ 10 ^ (k + 1) - 1) →
    (∀ a j : ℕ, 2 ≤ a → a ≤ 9 → 5 ≤ j → j ≤ k → ¬ n ∣ 10^j-a) →
    (∀ l : List ℕ, (∀ d ∈ l, d ≤ 1) → 0 < Nat.ofDigits 10 l → l.length ≤ k → ¬ n ∣ 10^l.length - 9*Nat.ofDigits 10 l) →
    (∀ l : List (Fin 3), 0 < l.length →
    let a := Nat.ofDigits 10 (l.map (fun d => if d = 0 then 0 else 1))
    let b := Nat.ofDigits 10 (l.map (fun d => if d = 2 then 1 else 0))
    1+9*a < 10^l.length → 2*l.length ≤ k → ¬ n ∣ 10^l.length * (1+9*a) + (1+9*b)) →
    (∀ d q j : ℕ, 0 < d → d ≤ 9 → 0 < q → q ≤ (10^j-1)/9 → d*q < 10^j-1 →
    (∀ x ∈ Nat.digits 10 q, x = 0 ∨ x = 1) → j ≤ k → ¬ n ∣ d*q) →
    ∃ m < (10 ^ (9 * (k)) - 1) / 9, 0 < m ∧ (n) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1

private theorem inherit_witness {j k n v : ℕ} (size : j ≤ k) (factor : n ∣ v)
    (w : ∃ m < (10 ^ (9 * (j)) - 1) / 9, 0 < m ∧ (v) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) :
    ∃ m < (10 ^ (9 * (k)) - 1) / 9, 0 < m ∧ (n) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  obtain ⟨m, hm, hp, hv, bits⟩ := w
  have hpow : (10:ℕ)^(9*j) ≤ 10^(9*k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨m, hm.trans_le (Nat.div_le_div_right (Nat.sub_le_sub_right hpow 1)), hp, factor.trans hv, bits⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1.H4 := by
  classical
  intro near complements blocks rest k n hn hlt hlarge hcop period repunit nextPeriod
  by_contra no
  apply no
  apply rest k n hn hlt hlarge hcop period repunit nextPeriod
  · intro a j ha hb hj size dvd
    exact no (inherit_witness size dvd (near a j ha hb hj))
  · intro l bits pos size dvd
    exact no (inherit_witness size dvd (complements.1 l bits pos))
  · intro l len a b room size dvd
    exact no (inherit_witness size dvd (complements.2 l len room))
  · intro d q j hd h9 hq room fits bits size dvd
    exact no (inherit_witness size dvd (blocks d q j hd h9 hq room fits bits))

end OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1

import OMAStatements.S_oeis_a261176

/-!
A proposed value of the minimum requires both an attainable cost and a lower bound for all
permutations. The small witness range includes order six, the first order for which the OEIS
entry labels the value conjectural. A layout of cost at most the target suffices.
-/

namespace OMA.R_oeis_a261176_R1

open Finset OMA.S_oeis_a261176

/-- Construct layouts attaining the proposed upper bounds in the small orders. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0

/-- Construct layouts for the remaining orders in the table. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 23 →
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0

/-- Lower-bound the geometric contributions from cells whose labels share a divisor. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 23 →
    ∀ f : Fin n × Fin n → ℕ, Function.Injective f →
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) → data.getD (n - 1) 0 ≤
      (∑ d ∈ Icc 1 (n ^ 2), d.totient *
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          if d ∣ f p ∧ d ∣ f q then
            ((Int.natAbs (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))) ^ 2 +
             (Int.natAbs (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))) ^ 2)
          else 0) / 2

lemma gcd_eq_sum_totient_common_divisors (a b N : ℕ) (ha : 0 < a) (haN : a ≤ N) :
    Nat.gcd a b = ∑ d ∈ Icc 1 N, if d ∣ a ∧ d ∣ b then d.totient else 0 := by
  have hg : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have heq : (Icc 1 N).filter (fun d => d ∣ a ∧ d ∣ b) = (Nat.gcd a b).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hda, hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, hg⟩
    · rintro ⟨hd, _⟩
      have hda := dvd_trans hd (Nat.gcd_dvd_left a b)
      have hdb := dvd_trans hd (Nat.gcd_dvd_right a b)
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hg)
      exact ⟨⟨hdpos, (Nat.le_of_dvd ha hda).trans haN⟩, hda, hdb⟩
  rw [← sum_filter, heq, Nat.sum_totient]

lemma cost_eq_sum_totient_distance (n : ℕ) (f : Fin n × Fin n → ℕ)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) :
    cost n f =
      (∑ d ∈ Icc 1 (n ^ 2), d.totient *
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          if d ∣ f p ∧ d ∣ f q then
            ((Int.natAbs (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))) ^ 2 +
             (Int.natAbs (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))) ^ 2)
          else 0) / 2 := by
  classical
  let D (p q : Fin n × Fin n) : ℕ :=
    ((Int.natAbs (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))) ^ 2 +
     (Int.natAbs (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))) ^ 2)
  change (∑ p, ∑ q, Nat.gcd (f p) (f q) * D p q) / 2 =
    (∑ d ∈ Icc 1 (n ^ 2), d.totient * ∑ p, ∑ q,
      if d ∣ f p ∧ d ∣ f q then D p q else 0) / 2
  congr 1
  calc
    (∑ p, ∑ q, Nat.gcd (f p) (f q) * D p q) =
        ∑ p, ∑ q, ∑ d ∈ Icc 1 (n ^ 2),
          d.totient * (if d ∣ f p ∧ d ∣ f q then D p q else 0) := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [gcd_eq_sum_totient_common_divisors (f p) (f q) (n ^ 2)
        (by have := (hr p).1; omega) (hr p).2, sum_mul]
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp_all
    _ = ∑ p, ∑ d ∈ Icc 1 (n ^ 2), ∑ q,
          d.totient * (if d ∣ f p ∧ d ∣ f q then D p q else 0) := by
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
    _ = ∑ d ∈ Icc 1 (n ^ 2), ∑ p, ∑ q,
          d.totient * (if d ∣ f p ∧ d ∣ f q then D p q else 0) := by
      rw [sum_comm]
    _ = ∑ d ∈ Icc 1 (n ^ 2), d.totient * ∑ p, ∑ q,
          if d ∣ f p ∧ d ∣ f q then D p q else 0 := by
      simp only [mul_sum]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261176.main := by
  intro hsmall hlarge lower n hn htop
  obtain ⟨f, hi, hr, hf⟩ := (by
    by_cases h : n ≤ 6
    · exact hsmall n hn h
    · exact hlarge n (by omega) htop :
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0)
  let costs : Set ℕ := {c | ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
    (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ c = cost n f}
  have hm : cost n f ∈ costs := ⟨f, hi, hr, rfl⟩
  change sInf costs = _
  apply Nat.le_antisymm ((Nat.sInf_le hm).trans hf)
  obtain ⟨g, hgi, hgr, heq⟩ := Nat.sInf_mem (s := costs) ⟨_, hm⟩
  rw [heq]
  rw [cost_eq_sum_totient_distance n g hgr]
  exact lower n hn htop g hgi hgr

end OMA.R_oeis_a261176_R1

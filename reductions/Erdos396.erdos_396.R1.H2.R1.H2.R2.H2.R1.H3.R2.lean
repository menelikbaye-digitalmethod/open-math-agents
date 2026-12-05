import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1

/-!
# Relative retention in the cubic and deeper prime ranges

In the range between the third and fourth powers of a dividing prime, the
valuation test reduces to two residue comparisons. After this test, the
remaining relative loss concerns only primes whose fourth powers are at most
twice an endpoint.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R2

open Finset
open scoped Classical

def H1 : Prop := ∃ D L : ℕ, ∀ N ≥ L,
  let S := (range N).filter (fun m => 9 ≤ m ∧
    ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
    p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2))
  let M := S.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → 2*n < p^4 →
    (n.descFactorial 9).factorization p ≤
      (if p^2 ≤ 2*(n%p^2) then 1 else 0) + (if p^3 ≤ 2*(n%p^3) then 1 else 0))
  S.card ≤ D * M.card

def H2 : Prop := ∃ D L : ℕ, ∀ N ≥ L,
  let S := (range N).filter (fun m => 9 ≤ m ∧
    ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
    p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2))
  let M := S.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → 2*n < p^4 →
    (n.descFactorial 9).factorization p ≤
      (if p^2 ≤ 2*(n%p^2) then 1 else 0) + (if p^3 ≤ 2*(n%p^3) then 1 else 0))
  let F := M.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^4 ≤ 2*n →
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p)
  M.card ≤ D * F.card

theorem middle_carries {p n : ℕ} (hp : p.Prime)
    (hfour : 2 * n < p ^ 4) (hunit : 2 * (n % p) < p) :
    n.centralBinom.factorization p =
      (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) +
      (if p ^ 3 ≤ 2 * (n % p ^ 3) then 1 else 0) := by
  have hlog : Nat.log p (n + n) < 4 :=
    Nat.log_lt_of_lt_pow' (by decide) (by simpa only [two_mul] using hfour)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hlog]
  have hI : Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hI]
  have hu : ¬ p ≤ n % p + n % p := by omega
  calc
    _ = ∑ j ∈ ({1, 2, 3} : Finset ℕ), (if p ^ j ≤ n % p ^ j + n % p ^ j then 1 else 0) := by
      rw [sum_boole, Nat.cast_id]
    _ = _ := by simp [-Finset.sum_boole, Finset.sum_insert, pow_one, hu, two_mul]

theorem middle_test {p n : ℕ} (hp : p.Prime) (hp17 : 17 < p) (hn : 9 ≤ n)
    (hfour : 2 * n < p ^ 4)
    (h : (n.descFactorial 9).factorization p ≤
      (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) +
      (if p ^ 3 ≤ 2 * (n % p ^ 3) then 1 else 0)) :
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p := by
  by_cases hv : (n.descFactorial 9).factorization p = 0
  · rw [hv]
    exact Nat.zero_le _
  have hd := Nat.dvd_of_factorization_pos hv
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hil := mem_range.mp hi
  have hip : i < p := by omega
  have hrem : n % p = i := by
    rw [show n = (n - i) + i by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpi]
    simp [Nat.mod_eq_of_lt hip]
  have hunit : 2 * (n % p) < p := by omega
  rwa [middle_carries hp hfour hunit]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3 := by
  rintro ⟨D₁, L₁, h₁⟩ ⟨D₂, L₂, h₂⟩
  refine ⟨D₁ * D₂, max L₁ L₂, ?_⟩
  intro N hN
  let S := (range N).filter (fun m => 9 ≤ m ∧
    ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
    p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2))
  let M := S.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → 2*n < p^4 →
    (n.descFactorial 9).factorization p ≤
      (if p^2 ≤ 2*(n%p^2) then 1 else 0) + (if p^3 ≤ 2*(n%p^3) then 1 else 0))
  let F := M.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^4 ≤ 2*n →
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p)
  let T := S.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n →
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p)
  change S.card ≤ (D₁ * D₂) * T.card
  have sub : F ⊆ T := by
    intro m hm
    obtain ⟨hM, hdeep⟩ := mem_filter.mp hm
    obtain ⟨hS, hmid⟩ := mem_filter.mp hM
    refine mem_filter.mpr ⟨hS, ?_⟩
    intro n hn p hp hp17 hcube
    by_cases hfour : p ^ 4 ≤ 2 * n
    · exact hdeep n hn p hp hp17 hfour
    · have hm9 : 9 ≤ m := (mem_filter.mp hS).2.1
      have hn9 : 9 ≤ n := by
        simp only [mem_insert, mem_singleton] at hn
        rcases hn with rfl | rfl <;> omega
      exact middle_test hp hp17 hn9 (lt_of_not_ge hfour)
        (hmid n hn p hp hp17 hcube (lt_of_not_ge hfour))
  have first : S.card ≤ D₁ * M.card := h₁ N ((le_max_left ..).trans hN)
  have second : M.card ≤ D₂ * F.card := h₂ N ((le_max_right ..).trans hN)
  calc
    S.card ≤ D₁ * M.card := first
    _ ≤ D₁ * (D₂ * F.card) := Nat.mul_le_mul_left _ second
    _ ≤ D₁ * D₂ * T.card := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (card_le_card sub)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R2

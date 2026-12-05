import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

/-! Bounds for the 1-mod-3 part of the binary exponent, using its
prime-power layers. Size and multiplicity are separate obstructions. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-- Bound the largest prime factor in the 1-mod-3 part. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    ∀ p ∈ ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)), p ≤ A

/-- Bound the total number of these factors, counted with multiplicity,
given the fresh prime witnesses for all their tower layers. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    (∀ p ∈ ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)), ∀ j : ℕ,
      j < (padicValNat 2 n).factorization p → ∃ q : ℕ, q.Prime ∧ q ∣ 2^(p^(j+1))+1 ∧ ¬ q ∣ 2^(p^j)+1) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)).length ≤ A

/-- Prime-power layers have genuinely new divisors, even when p is 1 modulo 3. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ j : ℕ, ∃ q : ℕ, q.Prime ∧ q ∣ 2^(p^(j+1))+1 ∧ ¬ q ∣ 2^(p^j)+1

private theorem bounded_prod (B : ℕ) (L : List ℕ) (h : ∀ p ∈ L, p ≤ B) :
    L.prod ≤ B ^ L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    rw [mul_comm (B ^ L.length) B]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨B, sizes⟩ ⟨K, count⟩ layers
  refine ⟨(B+1)^K, ?_⟩
  intro n hn hrep he hodd hlarge hsieve hcard hlen
  let L := ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1))
  have allLayers : ∀ p ∈ L, ∀ j : ℕ, j < (padicValNat 2 n).factorization p →
      ∃ q : ℕ, q.Prime ∧ q ∣ 2^(p^(j+1))+1 ∧ ¬ q ∣ 2^(p^j)+1 := by
    intro p hp j _
    obtain ⟨hmem,hmod⟩ := List.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactorsList hmem
    have hres : p % 3 = 1 := by simpa using hmod
    exact layers p hpr (by omega) (by omega) j
  have hk := count n hn hrep he hodd hlarge hsieve hcard hlen allLayers
  have hb := sizes n hn hrep he hodd hlarge hsieve hcard hlen
  exact (bounded_prod (B+1) L (fun p hp => (hb p hp).trans (Nat.le_succ B))).trans
    (Nat.pow_le_pow_right (Nat.succ_pos B) hk)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H1.R2.H2
-- Credit: @davidNbreslauer

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2_H2_R1

/-! A visit to 1 modulo 17 forces all later internal vertices to stay there,
and fixes each later exponent to 1 modulo 8. Since the original jumps
have exponent at least 5, every such jump has multiplier at least 512. Splitting after index A
gives a prefix avoiding residues 1 and 14 or a locked suffix.
A visit to 14 also enters residue 1 on the next edge. One spare edge rules out
the exceptional terminal residue -1. Both uniform bounds remain to be proved. -/

private theorem pow_period (k : ℕ) : 2^k % 17 = 2^(k%8) % 17 := by
  conv => lhs; rw [← Nat.div_add_mod k 8, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
    Nat.pow_mod (2^8), show 2^8 % 17 = 1 by decide, Nat.one_pow, Nat.mod_mul_mod,
    Nat.one_mul, Nat.mod_mod]

private theorem transition {p q k : ℕ} (edge : p+1 = 2^k*q)
    (phase : k%4 = 1) (ok : q%17 ≠ 16) :
    (p%17 = 1 → q%17 = 1 ∧ k%8 = 1) ∧
    (p%17 = 14 → q%17 = 1 ∧ k%8 = 5) := by
  have h := congrArg (· % 17) edge
  rw [Nat.mul_mod, pow_period] at h
  have cases : k%8 = 1 ∨ k%8 = 5 := by omega
  rcases cases with v|v <;> rw [v] at h <;> simp at h <;>
    constructor <;> intro start <;> omega

private theorem child_ne {q r k : ℕ} (edge : q+1 = 2^k*r)
    (prime : r.Prime) (stationary : r%480 = 31) : q%17 ≠ 16 := by
  intro h
  have hd : 17 ∣ q+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rw [edge] at hd
  have hp : Nat.Prime 17 := by decide
  rcases hp.dvd_mul.mp hd with hpow | hr
  · have htwo := hp.dvd_of_dvd_pow hpow
    omega
  · have heq := (prime.dvd_iff_eq (by decide : 17 ≠ 1)).mp hr
    omega

private theorem blocks (A B : ℕ) (f e : ℕ → ℕ)
    (lock : ∀ i < A+1+B, f i % 17 = 1 → f (i+1) % 17 = 1 ∧ e i % 8 = 1)
    (enters : ∀ i ≤ A, f i % 17 = 14 → f (i+1) % 17 = 1) :
    (∀ i ≤ A, f i % 17 ≠ 1 ∧ f i % 17 ≠ 14) ∨
    (∀ t < B, f (A+1+t) % 17 = 1 ∧ f (A+1+t+1) % 17 = 1 ∧ e (A+1+t) % 8 = 1) := by
  have extend (i j : ℕ) (hij : i ≤ j) (hj : j ≤ A+1+B)
      (initial : f i % 17 = 1) : f j % 17 = 1 := by
    induction j with
    | zero =>
      have eq : i = 0 := by omega
      simpa [eq] using initial
    | succ j ih =>
      by_cases eq : i = j+1
      · simpa [eq] using initial
      · exact (lock j (by omega) (ih (by omega) (by omega))).1
  by_cases middle : f (A+1) % 17 = 1
  · right
    intro t ht
    have here := extend (A+1) (A+1+t) (by omega) (by omega) middle
    exact ⟨here, lock (A+1+t) (by omega) here⟩
  · left
    intro i hi
    exact ⟨fun initial => middle (extend i (A+1) (by omega) (by omega) initial),
      fun visit => middle (extend (i+1) (A+1) (by omega) (by omega) (enters i hi visit))⟩

/-- Bound for chains avoiding residues 1 and 14 modulo 17 at every vertex. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) → (∀ i < L, f i % 480 = 31 ∧ f (i+1)%480 = 31 ∧ (1+f i).factorization 2%4 = 1) →
      (∀ i < L,
        (2 ^ ((1 + f i).factorization 2 % 8) * f (i + 1)) % 17 ≠ 1 ∧
        (2 ^ ((1 + f i).factorization 2 % 5) * f (i + 1)) % 31 ≠ 1) →
      (∀ i ≤ L, f i % 17 ≠ 1 ∧ f i % 17 ≠ 14) → False

/-- Bound for chains in residue 1 modulo 17 with jumps divisible by 512. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) → (∀ i < L, f i % 480 = 31 ∧ f (i+1)%480 = 31 ∧ (1+f i).factorization 2%4 = 1) →
      (∀ i < L,
        (2 ^ ((1 + f i).factorization 2 % 8) * f (i + 1)) % 17 ≠ 1 ∧
        (2 ^ ((1 + f i).factorization 2 % 5) * f (i + 1)) % 31 ≠ 1) →
      (∀ i < L, f i % 17 = 1 ∧ f (i+1) % 17 = 1 ∧ (1+f i).factorization 2 % 8 = 1 ∧ 512 ∣ 1+f i) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2.H2 := by
  intro avoid locked c hc hpower
  obtain ⟨A, hA⟩ := avoid c hc hpower
  obtain ⟨B, hB⟩ := locked c hc hpower
  refine ⟨A+1+B+1, ?_⟩
  intro a S b u ha hsize hsub primes balance f members edges stationary exclusions
  let e (i : ℕ) := (1+f i).factorization 2
  have edge (i : ℕ) (hi : i < A+1+B+1) : f i + 1 = 2^(e i) * f (i+1) := by
    rw [← (edges i hi).2, Nat.add_comm (f i) 1]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have admissible (i : ℕ) (hi : i < A+1+B) : f (i+1) % 17 ≠ 16 := by
    have next := edge (i+1) (by omega)
    have prime := (primes _ (members (i+1+1) (by omega))).1
    exact child_ne next prime (stationary (i+1) (by omega)).2.1
  have lock (i : ℕ) (hi : i < A+1+B) (start : f i % 17 = 1) :=
    (transition (edge i (by omega)) (stationary i (by omega)).2.2 (admissible i hi)).1 start
  have enters (i : ℕ) (hi : i ≤ A) (start : f i % 17 = 14) :=
    ((transition (edge i (by omega)) (stationary i (by omega)).2.2 (admissible i (by omega))).2 start).1
  rcases blocks A B f e lock enters with avoided | suffix
  · exact hA a S ha hsize hsub primes balance f
      (fun i hi => members i (by omega)) (fun i hi => edges i (by omega))
      (fun i hi => stationary i (by omega)) (fun i hi => exclusions i (by omega)) avoided
  · exact hB a S ha hsize hsub primes balance (fun t => f (A+1+t))
      (fun t ht => members (A+1+t) (by omega))
      (fun t ht => edges (A+1+t) (by omega)) (fun t ht => stationary (A+1+t) (by omega))
      (fun t ht => exclusions (A+1+t) (by omega)) (fun t ht => by
        obtain ⟨here, next, exponent⟩ := suffix t ht
        have nonzero : 1 + f (A+1+t) ≠ 0 := by omega
        have low : 5 ≤ e (A+1+t) :=
          (Nat.prime_two.pow_dvd_iff_le_factorization nonzero).mp (edges (A+1+t) (by omega)).1
        have high : 9 ≤ e (A+1+t) := by omega
        exact ⟨here, next, exponent,
          (Nat.prime_two.pow_dvd_iff_le_factorization nonzero).mpr high⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2_H2_R1

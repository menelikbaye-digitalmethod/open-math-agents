import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1

/-! Use counts of even residues to bound odd triples at long odd-run endpoints. -/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1_H1_R1

private theorem count_succ (f : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).countP f = (List.range n).countP f + (if f n then 1 else 0) := by
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]

private theorem even_odd {a : ℕ → ℕ} (ha : ∀ n, a (n + 1) = 3 * a n / 2) (n : ℕ) :
    a n % 4 = 2 ↔ a n % 2 = 0 ∧ a (n + 1) % 2 ≠ 0 := by
  rw [ha n]
  omega

private theorem even_odd_odd {a : ℕ → ℕ} (ha : ∀ n, a (n + 1) = 3 * a n / 2) (n : ℕ) :
    a n % 8 = 6 ↔ a n % 2 = 0 ∧ a (n + 1) % 2 ≠ 0 ∧ a (n + 2) % 2 ≠ 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega, ha (n + 1), ha n]
  omega

private theorem odd_odd_odd {a : ℕ → ℕ} (ha : ∀ n, a (n + 1) = 3 * a n / 2) (n : ℕ) :
    a n % 8 = 1 ↔ a n % 2 ≠ 0 ∧ a (n + 1) % 2 ≠ 0 ∧ a (n + 2) % 2 ≠ 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega, ha (n + 1), ha n]
  omega

private theorem even_after_residue_seventeen {a : ℕ → ℕ} (ha : ∀ n, a (n + 1) = 3 * a n / 2)
    (i : ℕ) (hi : a i % 32 = 17) : a (i + 4) % 2 = 0 := by
  have h1 := ha i
  have h2 := ha (i + 1)
  have h3 := ha (i + 2)
  have h4 := ha (i + 3)
  rw [show i + 1 + 1 = i + 2 by omega] at h2
  rw [show i + 2 + 1 = i + 3 by omega] at h3
  rw [show i + 3 + 1 = i + 4 by omega] at h4
  omega

/-- Every odd term after the two initial even terms either starts an odd run,
is the second term of one, or completes an odd triple. At an even endpoint
all starts of the first two patterns are fully contained in the prefix. -/
theorem counts_at_even_endpoint (a : ℕ → ℕ) (h0 : a 0 = 8)
    (ha : ∀ n, a (n + 1) = 3 * a n / 2) {n : ℕ} (hn : 2 ≤ n) (he : a n % 2 = 0) :
    (List.range (n - 2)).countP (fun i => a i % 8 == 1) +
      (List.range n).countP (fun i => a i % 2 == 0) +
      (List.range n).countP (fun i => a i % 4 == 2) +
      (List.range n).countP (fun i => a i % 8 == 6) = n := by
  let C (k : ℕ) := (List.range k).countP (fun i => a i % 8 == 1)
  let E (k : ℕ) := (List.range k).countP (fun i => a i % 2 == 0)
  let R (k : ℕ) := (List.range k).countP (fun i => a i % 4 == 2)
  let Q (k : ℕ) := (List.range k).countP (fun i => a i % 8 == 6)
  have hC (k : ℕ) : C (k + 1) = C k +
      (if a k % 2 ≠ 0 ∧ a (k + 1) % 2 ≠ 0 ∧ a (k + 2) % 2 ≠ 0 then 1 else 0) := by
    simpa only [C, beq_iff_eq, odd_odd_odd ha k] using count_succ (fun i => a i % 8 == 1) k
  have hE (k : ℕ) : E (k + 1) = E k + (if a k % 2 = 0 then 1 else 0) := by
    simpa only [E, beq_iff_eq] using count_succ (fun i => a i % 2 == 0) k
  have hR (k : ℕ) : R (k + 1) = R k + (if a k % 2 = 0 ∧ a (k + 1) % 2 ≠ 0 then 1 else 0) := by
    simpa only [R, beq_iff_eq, even_odd ha k] using count_succ (fun i => a i % 4 == 2) k
  have hQ (k : ℕ) : Q (k + 1) = Q k +
      (if a k % 2 = 0 ∧ a (k + 1) % 2 ≠ 0 ∧ a (k + 2) % 2 ≠ 0 then 1 else 0) := by
    simpa only [Q, beq_iff_eq, even_odd_odd ha k] using count_succ (fun i => a i % 8 == 6) k
  have hcount (k : ℕ) : C k + E (k + 2) + R (k + 1) + Q k = k + 2 := by
    induction k with
    | zero =>
      have h1 : a 1 = 12 := by rw [show (1 : ℕ) = 0 + 1 by rfl, ha 0, h0]
      simp [C, E, R, Q, List.range_succ, h0, h1]
    | succ k hk =>
      change C (k + 1) + E ((k + 2) + 1) + R ((k + 1) + 1) + Q (k + 1) = (k + 2) + 1
      rw [hC, hE, hR, hQ]
      by_cases h₀ : a k % 2 = 0 <;> by_cases h₁ : a (k + 1) % 2 = 0 <;>
        by_cases h₂ : a (k + 2) % 2 = 0 <;> simp [h₀, h₁, h₂] <;> omega
  let k := n - 2
  have hk : k + 2 = n := by omega
  have hkEven : a (k + 2) % 2 = 0 := hk.symm ▸ he
  have htailR : R (k + 2) = R (k + 1) := by rw [hR (k + 1)]; simp [hkEven]
  have htailQ₁ : Q (k + 1) = Q k := by rw [hQ k]; simp [hkEven]
  have htailQ₂ : Q (k + 2) = Q (k + 1) := by rw [hQ (k + 1)]; simp [hkEven]
  change C k + E n + R n + Q n = n
  rw [← hk, htailR, htailQ₂, htailQ₁]
  exact hcount k

/-- At the specified endpoints, at least seven sixteenths of the prefix consists of even terms. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, 1048576 < n → a (n - 4) % 32 = 17 → a (n - 5) % 2 ≠ 0 →
      7 * n ≤ 16 * (List.range n).countP (fun i => a i % 2 == 0)

/-- At the specified endpoints, count starts of even–odd and even–odd–odd patterns
with multiplicity. Their sum is at least five sixteenths of the prefix length. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, 1048576 < n → a (n - 4) % 32 = 17 → a (n - 5) % 2 ≠ 0 →
      5 * n ≤ 16 * ((List.range n).countP (fun i => a i % 4 == 2) +
        (List.range n).countP (fun i => a i % 8 == 6))

theorem main : H1 → H2 →
    OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1.H1 := by
  intro hE hR a h0 ha n hn hres hodd
  have he := even_after_residue_seventeen ha (n - 4) hres
  rw [show n - 4 + 4 = n by omega] at he
  have hc := counts_at_even_endpoint a h0 ha (by omega : 2 ≤ n) he
  have h1 := hE a h0 ha n hn hres hodd
  have h2 := hR a h0 ha n hn hres hodd
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1_H1_R1

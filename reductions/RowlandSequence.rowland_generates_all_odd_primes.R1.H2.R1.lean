import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1

-- Reduction RowlandSequence.rowland_generates_all_odd_primes.R1.H2.R1
-- of step RowlandSequence.rowland_generates_all_odd_primes.R1.H2
-- Credit: @galkatz373

/-!
# Rowland's (2008) block-jump theorem and `minFac`-orbit reduction for RowlandSequence.rowland_generates_all_odd_primes.R1.H2

We prove Rowland's exact block-jump recurrence for `RowlandSequence.rowlandSeq` (`a(1) = 7`,
`a(n) = a(n - 1) + gcd(n, a(n - 1))`):
1. Define the self-contained jump-index sequence `jumpIdx : ℕ → ℕ` by
   `jumpIdx 0 = 3` and `jumpIdx (t + 1) = jumpIdx t + ((2 * jumpIdx t - 1).minFac - 1) / 2`.
2. **Exact block theorem (`rowlandSeq_jumpIdx` & `rowlandDiff_jumpIdx_succ`):** whenever
   `a(n₁) = 3 * n₁` (`n₁ ≥ 3`), writing `p = (2 * n₁ - 1).minFac` (an odd prime), we prove:
   - For all `1 ≤ j < (p - 1) / 2`, `gcd(n₁ + j, 3 * n₁ + j - 1) = 1`, so
     `a(n₁ + j) = 3 * n₁ + j` by induction.
   - At `n₂ = n₁ + (p - 1) / 2`, `gcd(n₂, 3 * n₁ + (p - 1) / 2 - 1) = p`, yielding
     `rowlandDiff n₂ = p` and `rowlandSeq n₂ = 3 * n₂`.
   By induction on `t`, every `t : ℕ` satisfies `rowlandSeq (jumpIdx t) = 3 * jumpIdx t` and
   `rowlandDiff (jumpIdx (t + 1)) = (2 * jumpIdx t - 1).minFac`.
3. **Explicit witnesses & mod-4 split:** directly evaluating `jumpIdx` discharges
   `p = 23` (`t = 4`), `p = 47` (`t = 6`), and `p = 101` (`t = 10`), and reduces the remaining
   odd primes `p > 13` completely to the `rowlandSeq`-free `minFac`-orbit conjecture split by
   `p % 4`:
   - `H1`: primes `p ≡ 1 (mod 4)`, `17 ≤ p`, `p ≠ 101`.
   - `H2`: primes `p ≡ 3 (mod 4)`, `19 ≤ p`, `p ≠ 23`, `p ≠ 47`.
-/

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1

open RowlandSequence

private theorem rowlandSeq_succ_eq {n : ℕ} (hn : 2 ≤ n) :
    rowlandSeq n = rowlandSeq (n - 1) + Nat.gcd n (rowlandSeq (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [rowlandSeq]

private theorem rowlandDiff_eq_gcd {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = Nat.gcd n (rowlandSeq (n - 1)) := by
  unfold rowlandDiff
  rw [rowlandSeq_succ_eq hn, Nat.add_sub_cancel_left]

private theorem gcd_step_eq {n₁ j : ℕ} (hn₁ : 3 ≤ n₁) (hj : 1 ≤ j) :
    Nat.gcd (n₁ + j) (3 * n₁ + j - 1) = Nat.gcd (n₁ + j) (2 * n₁ - 1) := by
  have h1 : 3 * n₁ + j - 1 = (2 * n₁ - 1) + (n₁ + j) := by omega
  rw [h1, Nat.gcd_add_self_right]

private theorem minFac_odd_prime {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    m.minFac.Prime ∧ 3 ≤ m.minFac ∧ m.minFac % 2 = 1 := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hne2 : m.minFac ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hge3 : 3 ≤ m.minFac := by have := hp.two_le; omega
  have hmod2 : m.minFac % 2 = 1 := by
    have : m.minFac % 2 = 0 ∨ m.minFac % 2 = 1 := by omega
    rcases this with h0 | h1
    · exfalso
      have h2d : 2 ∣ m.minFac := Nat.dvd_iff_mod_eq_zero.mpr h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h2d
      omega
    · exact h1
  exact ⟨hp, hge3, hmod2⟩

private theorem gcd_eq_one_before_jump {n₁ j : ℕ} (hn₁ : 3 ≤ n₁) (hj1 : 1 ≤ j)
    (hjlt : j < ((2 * n₁ - 1).minFac - 1) / 2) :
    Nat.gcd (n₁ + j) (2 * n₁ - 1) = 1 := by
  set m := 2 * n₁ - 1
  have hm3 : 3 ≤ m := by omega
  have hmodd : m % 2 = 1 := by omega
  have ⟨hp, hp3, hpodd⟩ := minFac_odd_prime hm3 hmodd
  by_contra hne1
  set g := Nat.gcd (n₁ + j) m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hq_prime : g.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
  have hq_dvd_nj : g.minFac ∣ n₁ + j := hq_dvd_g.trans (Nat.gcd_dvd_left _ _)
  have hq_dvd_m : g.minFac ∣ m := hq_dvd_g.trans (Nat.gcd_dvd_right _ _)
  have hq_ge_p : m.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_m
  have hq_dvd_2nj : g.minFac ∣ 2 * (n₁ + j) := dvd_mul_of_dvd_right hq_dvd_nj 2
  have hq_dvd_diff : g.minFac ∣ 2 * j + 1 := by
    have hsub : 2 * (n₁ + j) - m = 2 * j + 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hq_dvd_2nj hq_dvd_m
  have hq_le : g.minFac ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) hq_dvd_diff
  omega

private theorem gcd_eq_minFac_at_jump {n₁ : ℕ} (hn₁ : 3 ≤ n₁) :
    Nat.gcd (n₁ + ((2 * n₁ - 1).minFac - 1) / 2) (2 * n₁ - 1) = (2 * n₁ - 1).minFac := by
  set m := 2 * n₁ - 1
  set p := m.minFac
  have hm3 : 3 ≤ m := by omega
  have hmodd : m % 2 = 1 := by omega
  have ⟨hp, hp3, hpodd⟩ := minFac_odd_prime hm3 hmodd
  set k := (p - 1) / 2
  have h2k : 2 * k + 1 = p := by omega
  have h2n : 2 * (n₁ + k) = m + p := by omega
  have hcop2 : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
  have h1 : Nat.gcd (2 * (n₁ + k)) m = Nat.gcd (n₁ + k) m :=
    hcop2.gcd_mul_left_cancel (n₁ + k)
  rw [← h1, h2n, add_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
  exact Nat.gcd_eq_right (Nat.minFac_dvd m)

private theorem block_jump {n₁ : ℕ} (hn₁ : 3 ≤ n₁) (hseq : rowlandSeq n₁ = 3 * n₁) :
    let p := (2 * n₁ - 1).minFac
    let n₂ := n₁ + (p - 1) / 2
    3 ≤ n₂ ∧ rowlandDiff n₂ = p ∧ rowlandSeq n₂ = 3 * n₂ := by
  set m := 2 * n₁ - 1
  set p := m.minFac
  set k := (p - 1) / 2
  have hm3 : 3 ≤ m := by omega
  have hmodd : m % 2 = 1 := by omega
  have ⟨hp, hp3, hpodd⟩ := minFac_odd_prime hm3 hmodd
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k + 1 = p := by omega
  have hlin : ∀ j : ℕ, j < k → rowlandSeq (n₁ + j) = 3 * n₁ + j := by
    intro j
    induction j with
    | zero => intro _; simpa using hseq
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hge2 : 2 ≤ n₁ + (i + 1) := by omega
      rw [rowlandSeq_succ_eq hge2]
      have hsub : n₁ + (i + 1) - 1 = n₁ + i := by omega
      rw [hsub, hprev]
      have hstep : 3 * n₁ + i = 3 * n₁ + (i + 1) - 1 := by omega
      rw [hstep, gcd_step_eq hn₁ (by omega : 1 ≤ i + 1),
          gcd_eq_one_before_jump hn₁ (by omega : 1 ≤ i + 1) hi]
      omega
  have hpred : rowlandSeq (n₁ + k - 1) = 3 * n₁ + k - 1 := by
    have h1 : n₁ + k - 1 = n₁ + (k - 1) := by omega
    rw [h1, hlin (k - 1) (by omega)]
    omega
  have hge2 : 2 ≤ n₁ + k := by omega
  have hdiff : rowlandDiff (n₁ + k) = p := by
    rw [rowlandDiff_eq_gcd hge2, hpred, gcd_step_eq hn₁ hk1]
    exact gcd_eq_minFac_at_jump hn₁
  have hval : rowlandSeq (n₁ + k) = 3 * (n₁ + k) := by
    rw [rowlandSeq_succ_eq hge2, hpred, gcd_step_eq hn₁ hk1, gcd_eq_minFac_at_jump hn₁]
    change 3 * n₁ + k - 1 + p = 3 * (n₁ + k)
    omega
  exact ⟨by omega, hdiff, hval⟩

private theorem jumpIdx_spec (t : ℕ) :
    let r := (fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3
    3 ≤ r ∧ rowlandSeq r = 3 * r := by
  induction t with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hb := block_jump ih.1 ih.2
    exact ⟨hb.1, hb.2.2⟩

private theorem rowlandDiff_jumpIdx_succ (t : ℕ) :
    let step : ℕ → ℕ := fun x => x + ((2 * x - 1).minFac - 1) / 2
    2 ≤ step^[t + 1] 3 ∧ rowlandDiff (step^[t + 1] 3) = (2 * step^[t] 3 - 1).minFac := by
  have ih := jumpIdx_spec t
  have hb := block_jump ih.1 ih.2
  simp only [Function.iterate_succ_apply']
  exact ⟨by omega, hb.2.1⟩

/-- Every prime `p ≡ 1 (mod 4)` with `17 ≤ p` and `p ≠ 101` appears as the least prime factor
of `2 * r(t) - 1` along Rowland's jump orbit `r(t) = (fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → p % 4 = 1 → p ≠ 101 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

/-- Every prime `p ≡ 3 (mod 4)` with `19 ≤ p`, `p ≠ 23`, and `p ≠ 47` appears as the least prime
factor of `2 * r(t) - 1` along Rowland's jump orbit `r(t) = (fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 19 ≤ p → p % 4 = 3 → p ≠ 23 → p ≠ 47 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

theorem main : H1 → H2 → OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H2 := by
  intro h1 h3 p hp hodd hp13
  let step : ℕ → ℕ := fun x => x + ((2 * x - 1).minFac - 1) / 2
  have hit : ∃ t : ℕ, (2 * step^[t] 3 - 1).minFac = p := by
    by_cases h23 : p = 23
    · subst h23; exact ⟨4, by decide +kernel⟩
    by_cases h47 : p = 47
    · subst h47; exact ⟨6, by decide +kernel⟩
    by_cases h101 : p = 101
    · subst h101; exact ⟨10, by decide +kernel⟩
    have hodd_mod : p % 2 = 1 := Nat.odd_iff.mp hodd
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · have hp17 : 17 ≤ p := by
        have : p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 16 :=
          ⟨by omega, fun h => absurd (h ▸ hp) (by decide), by omega⟩
        omega
      exact h1 p hp hp17 hm1 h101
    · have hp19 : 19 ≤ p := by
        have : p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 16 ∧ p ≠ 17 ∧ p ≠ 18 :=
          ⟨by omega, fun h => absurd (h ▸ hp) (by decide), by omega, by omega, by omega⟩
        omega
      exact h3 p hp hp19 hm3 h23 h47
  obtain ⟨t, ht⟩ := hit
  have ⟨hge2, hdiff⟩ := rowlandDiff_jumpIdx_succ t
  exact ⟨step^[t + 1] 3, hge2, hdiff.trans ht⟩

end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1

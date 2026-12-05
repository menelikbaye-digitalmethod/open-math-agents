import OMAReductions.R_Erdos396_erdos_396_R10
import Mathlib.Tactic

-- Reduction Erdos396.erdos_396.R10.H2.R3 of step Erdos396.erdos_396.R10.H2
-- Credit: @JustinFleenor

/-!
# Factorial-Power Progression Sieve, Radical Valuation Collapse, and Legendre Quotient-Jump Reduction

Reduces `OMA.R_Erdos396_erdos_396_R10.H2` (existence of `n > k` satisfying prime-valuation bounds
for `p = 2 ∨ 3 * p ≤ 2 * n` and avoiding odd primes in `(2 * n / 3, n]`) onto the progression
`n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1` (`2 ≤ B`, `k < B`), completely orthogonal to single-integer
`√(2n)`-smooth Kummer reductions:

Unconditionally proved below:
1. `small_primes_settled`: for every `p ≤ B`, `p ^ ((k + 1) ^ 2) ∣ n + 1 ∣ C(2n, n)` dominates
   `(n.descFactorial (k + 1)).factorization p ≤ (k + 1) * k`.
2. `gt_B_of_three_le_of_two_mul_lt`: for every `B ≥ 2`, `3 ≤ p` and `2 * n < 3 * p` automatically
   forces `B < p` (via `B! ≥ 2 * B` for `B ≥ 3`, giving `2 * n ≥ 4 * B - 2 > 3 * B`).
3. `squarefree_window_val_le_one`: for every prime `p > k` avoiding squares across `[n - k, n]`,
   `(n.descFactorial (k + 1)).factorization p ≤ 1`, reducing valuation comparison to `p ∣ C(2n, n)`.

This splits `R10.H2` into:
- `H1`: pigeonhole square-sieve bound `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` on parameters
  `t < T` with `p ^ 2 ∣ M * (t + 1) - 1 - i` (`p > B`).
- `H2`: Legendre floor-quotient parity jump sufficiency (`2 * (n / p ^ j) < (2 * n) / p ^ j` for
  some `j ≥ 1` implies `p ∣ Nat.centralBinom n`).
- `H3`: existence of a positive-excess endpoint set `G ⊆ range T` avoiding `(2 * n / 3)`-gap primes
  and exhibiting a Legendre floor-quotient jump at medium primes `B < p ≤ 2 * n / 3`.
-/

namespace OMA.R_Erdos396_erdos_396_R10_H2_R3

open Finset

/-- Pigeonhole square-sieve bound over progression endpoints `t < T`. -/
def H1 : Prop :=
  ∀ k B M T : ℕ, k < B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad

/-- Legendre floor-quotient parity jump sufficiency: if `(2 * n) / p ^ j` strictly exceeds
`2 * (n / p ^ j)` at some scale `j ≥ 1`, then `p ∣ Nat.centralBinom n`. -/
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime →
    (∃ j : ℕ, 1 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j) →
    p ∣ Nat.centralBinom n

/-- Positive-excess endpoint set `G ⊆ range T` on `n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1` avoiding
primes in `(2 * n / 3, ∞)` and providing a Legendre floor-quotient jump on `(B, 2 * n / 3]`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        (2 * n < 3 * p → ∀ i ≤ k, ¬ p ∣ n - i) ∧
        (3 * p ≤ 2 * n → (∃ i ≤ k, p ∣ n - i) →
          ∃ j : ℕ, 1 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j)

lemma val_le_of_pow_dvd_succ {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k + 1) ∣ n + 1) :
    ∀ m ≤ k, m ≤ n → (n - m).factorization p ≤ k := by
  intro m hm hmn
  have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le _
  by_contra h
  have h' : k + 1 ≤ (n - m).factorization p := by omega
  have hpos : n - m ≠ 0 := by
    intro h0
    have hnm : n = m := by omega
    subst hnm
    have h1 : p ^ (k + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) hE
    omega
  have hd : p ^ (k + 1) ∣ n - m := (hp.pow_dvd_iff_le_factorization hpos).mpr h'
  have hsub : p ^ (k + 1) ∣ (n + 1) - (n - m) := Nat.dvd_sub hE hd
  have heq : (n + 1) - (n - m) = m + 1 := by omega
  rw [heq] at hsub
  have h1 : p ^ (k + 1) ≤ m + 1 := Nat.le_of_dvd (by omega) hsub
  omega

lemma descFactorial_val_le {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k + 1) ∣ n + 1)
    (hkn : k + 1 ≤ n) : ∀ m ≤ k + 1, (n.descFactorial m).factorization p ≤ m * k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hne1 : n - m ≠ 0 := by omega
    have hne2 : n.descFactorial m ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul hne1 hne2, Finsupp.add_apply]
    have h1 := val_le_of_pow_dvd_succ hp hE m (by omega) (by omega)
    have h2 := ih (by omega)
    nlinarith

theorem small_primes_settled (k B : ℕ) (hB : 2 ≤ B) :
    k + 1 < B.factorial ^ ((k + 1) ^ 2) ∧
    (∀ p : ℕ, p.Prime → p ∣ B.factorial ^ ((k + 1) ^ 2) → p ≤ B) ∧
    ∀ t p : ℕ, p.Prime → p ≤ B →
      ((B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1).descFactorial (k + 1)).factorization p ≤
        (B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1).centralBinom.factorization p := by
  have hF : 2 ≤ B.factorial := le_trans hB (Nat.self_le_factorial B)
  have hMgt : k + 1 < B.factorial ^ ((k + 1) ^ 2) :=
    calc k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ ((k + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ B.factorial ^ ((k + 1) ^ 2) := Nat.pow_le_pow_left hF _
  refine ⟨hMgt, ?_, ?_⟩
  · intro p hp hpM
    exact (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow hpM)
  · intro t p hp hpB
    set M := B.factorial ^ ((k + 1) ^ 2) with hM
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    set n := M * (t + 1) - 1
    have hn1 : n + 1 = M * (t + 1) := by omega
    have hkn : k + 1 ≤ n := by omega
    have hpF : p ∣ B.factorial := (Nat.Prime.dvd_factorial hp).mpr hpB
    have hpE : p ^ ((k + 1) ^ 2) ∣ n + 1 := by
      rw [hn1, hM]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpF _) _
    have hcb : (k + 1) ^ 2 ≤ n.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
        (hpE.trans (Nat.succ_dvd_centralBinom n))
    have hE : p ^ (k + 1) ∣ n + 1 := (pow_dvd_pow p (by nlinarith)).trans hpE
    have hd := descFactorial_val_le hp hE hkn (k + 1) le_rfl
    nlinarith

lemma dvd_descFactorial_iff_exists_shift {n m p : ℕ} (hp : p.Prime) :
    p ∣ n.descFactorial m ↔ ∃ i < m, p ∣ n - i := by
  induction m with
  | zero =>
    constructor
    · intro hd
      exact (hp.not_dvd_one (by simpa [Nat.descFactorial] using hd)).elim
    · rintro ⟨i, hi, _⟩; omega
  | succ m ih =>
    rw [Nat.descFactorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (hlast | ⟨i, hi, hd⟩)
      · exact ⟨m, Nat.lt_succ_self m, hlast⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hd⟩
    · rintro ⟨i, hi, hd⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
      · exact Or.inl hd
      · exact Or.inr ⟨i, hlt, hd⟩

theorem squarefree_window_val_le_one {n k p : ℕ} (hp : p.Prime) (hkn : k < n) (hkp : k < p)
    (hsq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  have hn0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  by_contra hgt
  have hge2 : 2 ≤ (n.descFactorial (k + 1)).factorization p := by omega
  have hp2_dvd : p ^ 2 ∣ n.descFactorial (k + 1) :=
    (hp.pow_dvd_iff_le_factorization hn0).mpr hge2
  revert hp2_dvd hkn hkp hsq
  clear hn0 hgt hge2
  induction k with
  | zero =>
    intro _ _ hsq hd
    exact hsq 0 le_rfl (by simpa [Nat.descFactorial] using hd)
  | succ k ih =>
    intro hkn hkp hsq hd
    rw [Nat.descFactorial_succ] at hd
    by_cases hlast : p ∣ n - (k + 1)
    · have hprev : ¬ p ∣ n.descFactorial (k + 1) := by
        intro h
        obtain ⟨i, hi, hdiv⟩ := (dvd_descFactorial_iff_exists_shift hp).mp h
        have heq : (n - i) - (n - (k + 1)) = k + 1 - i := by omega
        have hgap : p ∣ k + 1 - i := heq ▸ Nat.dvd_sub hdiv hlast
        have hle := Nat.le_of_dvd (by omega) hgap
        omega
      have hc := (hp.coprime_iff_not_dvd.mpr hprev).pow_left 2
      exact hsq (k + 1) le_rfl (hc.dvd_of_dvd_mul_right hd)
    · have hc := (hp.coprime_iff_not_dvd.mpr hlast).pow_left 2
      exact ih (by omega) (by omega) (fun i hi => hsq i (by omega))
        (hc.dvd_of_dvd_mul_left hd)

/-- For every `B ≥ 2`, any odd prime `p ≥ 3` satisfying `2 * n < 3 * p` on the progression
`n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1` must satisfy `B < p`. -/
theorem gt_B_of_three_le_of_two_mul_lt {k B t p : ℕ} (hB : 2 ≤ B) (hp3 : 3 ≤ p)
    (hgap : 2 * (B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1) < 3 * p) :
    B < p := by
  by_cases hB2 : B = 2
  · omega
  · have hB3 : 3 ≤ B := by omega
    obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have hm_fac : 2 ≤ m.factorial := le_trans hm2 (Nat.self_le_factorial m)
    have hB_fac : 2 * (m + 1) ≤ (m + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm 2 (m + 1)]
      exact Nat.mul_le_mul_left (m + 1) hm_fac
    have hM_ge : 2 * (m + 1) ≤ (m + 1).factorial ^ ((k + 1) ^ 2) := by
      calc
        2 * (m + 1) ≤ (m + 1).factorial := hB_fac
        _ = (m + 1).factorial ^ 1 := (pow_one _).symm
        _ ≤ (m + 1).factorial ^ ((k + 1) ^ 2) :=
            Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k))
    have hMt : (m + 1).factorial ^ ((k + 1) ^ 2) ≤
        (m + 1).factorial ^ ((k + 1) ^ 2) * (t + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R10.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, T, G, hGT, hsize, hgood⟩ := h3 k
  obtain ⟨hM, hsm, hs⟩ := small_primes_settled k B hB2
  set M := B.factorial ^ ((k + 1) ^ 2)
  obtain ⟨bad, hbad_card, hbad⟩ := h1 k B M T hkB hM hsm
  have hnot_sub : ¬ G ⊆ bad := fun hsub =>
    (hbad_card.trans_lt hsize).not_ge (Finset.card_le_card hsub)
  obtain ⟨t, htG, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
  let n := M * (t + 1) - 1
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hkn : k < n := by change k < M * (t + 1) - 1; omega
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hcond
    by_cases hpB : p ≤ B
    · exact hs t p hp hpB
    · have hp_gt_B : B < p := by omega
      have hp_ne2 : p ≠ 2 := by omega
      have h3p : 3 * p ≤ 2 * n := hcond.resolve_left hp_ne2
      by_cases hpd : p ∣ n.descFactorial (k + 1)
      · obtain ⟨i, hi_lt, hi_dvd⟩ := (dvd_descFactorial_iff_exists_shift hp).mp hpd
        have hjump := (hgood t htG p hp hp_gt_B).2 h3p ⟨i, by omega, hi_dvd⟩
        have hcb_dvd : p ∣ n.centralBinom := h2 n p hp hjump
        have hcb_pos : 1 ≤ n.centralBinom.factorization p :=
          hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hcb_dvd
        have hval1 : (n.descFactorial (k + 1)).factorization p ≤ 1 :=
          squarefree_window_val_le_one hp hkn (by omega) fun j hj hsq =>
            ht_not_bad (hbad t (Finset.mem_range.mp (hGT htG)) j hj p hp hp_gt_B hsq)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
  · intro p hp hp3 hgap hpd
    have hp_gt_B : B < p := gt_B_of_three_le_of_two_mul_lt hB2 hp3 hgap
    obtain ⟨i, hi_lt, hi_dvd⟩ := (dvd_descFactorial_iff_exists_shift hp).mp hpd
    exact (hgood t htG p hp hp_gt_B).1 hgap i (by omega) hi_dvd

end OMA.R_Erdos396_erdos_396_R10_H2_R3

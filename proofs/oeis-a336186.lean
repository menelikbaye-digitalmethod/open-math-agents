import OMAStatements.S_oeis_a336186
import Mathlib

open OMA.S_oeis_a336186 PowerSeries

namespace OMA.S_oeis_a336186.Proof

/-- Closed forms of the row sums and of the block sum, over `ℚ`. -/
private lemma twelve_mul_squareSum (m : ℕ) : 12 * squareSum m = 7 * m ^ 4 + 5 * m ^ 2 := by
  have F (r k : ℕ) : ∑ c ∈ Finset.range k, (board r c : ℚ) =
      ((r + k - 1) * (r + k) * (r + k + 1) - (r - 1) * r * (r + 1)) / 6 + k * (r + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, board, Nat.cast_add, Nat.cast_add,
        Nat.cast_div (r + k).even_mul_succ_self.two_dvd (by norm_num)]
      push_cast
      ring
  have G (j : ℕ) : ∑ r ∈ Finset.range j, ∑ c ∈ Finset.range m, (board r c : ℚ) =
      ((m + j - 2) * (m + j - 1) * (m + j) * (m + j + 1) - (m - 2) * (m - 1) * m * (m + 1) -
        (j - 2) * (j - 1) * j * (j + 1)) / 24 + m * j * (j + 1) / 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, F]
      push_cast
      ring
  qify
  simp only [squareSum, Nat.cast_sum, G]
  ring

private lemma isSquare_squareSum_iff {m : ℕ} (hm : 1 ≤ m) :
    IsSquare (squareSum m) ↔ ∃ y : ℕ, y ^ 2 = 21 * m ^ 2 + 15 := by
  have h := twelve_mul_squareSum m
  constructor
  · rintro ⟨k, hk⟩
    have e : (6 * k) ^ 2 = m ^ 2 * (21 * m ^ 2 + 15) := by rw [hk] at h; linarith
    obtain ⟨y, hy⟩ : m ∣ 6 * k := (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨_, e⟩
    exact ⟨y, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < m ^ 2) (by rw [← e, hy]; ring)⟩
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ : 6 ∣ m * y := (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨squareSum m, by
      rw [mul_pow, hy]; linarith⟩
    exact ⟨k, by nlinarith⟩

/-- Pell orbit sequence generating all positive solutions `(y_k, m_k)` to `y^2 - 21 * m^2 = 15`. -/
private def solPair : ℕ → ℕ × ℕ
  | 0 => (6, 1)
  | 1 => (78, 17)
  | k + 2 =>
    let p := solPair k
    (55 * p.1 + 252 * p.2, 12 * p.1 + 55 * p.2)

private lemma solPair_eq (k : ℕ) : (solPair k).1 ^ 2 = 21 * (solPair k).2 ^ 2 + 15 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 => decide
    | r + 2 =>
      have := ih r (by omega)
      simp only [solPair]
      nlinarith

private lemma solPair_snd_strictMono : StrictMono (fun k => (solPair k).2) := by
  have h (k : ℕ) : (solPair k).1 < (solPair (k + 1)).1 ∧ (solPair k).2 < (solPair (k + 1)).2 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 | 1 => decide
      | r + 2 =>
        have := ih r (by omega)
        simp only [solPair]
        omega
  exact strictMono_nat_of_lt_succ fun k => (h k).2

private lemma small_solutions (m y : ℕ) (hm1 : 1 ≤ m) (hm46 : m ≤ 46)
    (hy : y ^ 2 = 21 * m ^ 2 + 15) : (y, m) = (6, 1) ∨ (y, m) = (78, 17) := by
  have hcheck : ∀ n ∈ Finset.Icc 1 46, ∀ y ∈ Finset.Icc (45 * n / 10) (46 * n / 10 + 4),
      y ^ 2 = 21 * n ^ 2 + 15 → (y, n) = (6, 1) ∨ (y, n) = (78, 17) := by
    decide
  exact hcheck m (Finset.mem_Icc.2 ⟨hm1, hm46⟩) y
    (Finset.mem_Icc.2 ⟨by nlinarith [Nat.mul_div_le (45 * m) 10], by nlinarith [Nat.lt_mul_div_succ (46 * m) (show 0 < 10 by norm_num)]⟩) hy

/-- Descent: `(y, m) ↦ (55 y - 252 m, 55 m - 12 y)` inverts one step of `solPair`. -/
private lemma exists_solPair_of_eq (m y : ℕ) (hm : 1 ≤ m) (hy : y ^ 2 = 21 * m ^ 2 + 15) :
    ∃ k, solPair k = (y, m) := by
  induction m using Nat.strongRecOn generalizing y with
  | ind m ih =>
    by_cases hle : m ≤ 46
    · rcases small_solutions m y hm hle hy with h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
    · have h1 : 12 * y < 55 * m := by nlinarith
      have h2 : 252 * m < 55 * y := by nlinarith
      have h3 : 54 * m < 12 * y := by nlinarith
      obtain ⟨k, hk⟩ := ih (55 * m - 12 * y) (by omega) (55 * y - 252 * m) (by omega) (by
        zify [h1.le, h2.le] at hy ⊢
        linear_combination hy)
      refine ⟨k + 2, ?_⟩
      simp only [solPair, hk, Prod.mk.injEq]
      omega

private lemma a_succ_eq_solPair (k : ℕ) : a (k + 1) = (solPair k).2 := by
  have hmem (j : ℕ) : 1 ≤ (solPair j).2 ∧ IsSquare (squareSum (solPair j).2) :=
    have h := solPair_snd_strictMono.monotone (Nat.zero_le j)
    ⟨h, (isSquare_squareSum_iff h).2 ⟨_, solPair_eq j⟩⟩
  rw [a]
  refine (Nat.nth_comp_of_strictMono solPair_snd_strictMono ?_ ?_).symm.trans ?_
  · rintro m ⟨h1, h2⟩
    obtain ⟨y, hy⟩ := (isSquare_squareSum_iff h1).1 h2
    obtain ⟨j, hj⟩ := exists_solPair_of_eq m y h1 hy
    exact ⟨j, by simp [hj]⟩
  · exact fun h => (h.not_infinite
      (Set.infinite_of_injective_forall_mem solPair_snd_strictMono.injective hmem)).elim
  · rw [Nat.nth_of_forall fun i _ => hmem i]

private lemma recurrence :
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 110 * (a (n - 2) : ℤ) - (a (n - 4) : ℤ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [show k + 5 - 2 = k + 2 + 1 by omega, show k + 5 - 4 = k + 1 by omega,
    a_succ_eq_solPair, solPair]
  push_cast
  ring

private lemma gf_identity :
    (1 - 110 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
      PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X * (1 + PowerSeries.X) * (1 + 16 * PowerSeries.X + PowerSeries.X ^ 2) := by
  ext n
  rw [show ∀ p : ℤ⟦X⟧, (1 - 110 * X ^ 2 + X ^ 4) * p = p - C 110 * (X ^ 2 * p) + X ^ 4 * p by
      intro; simp only [map_ofNat]; ring,
    show X * (1 + X) * (1 + 16 * X + X ^ 2) = (X : ℤ⟦X⟧) ^ 1 + C 17 * X ^ 2 + C 17 * X ^ 3 + X ^ 4 by
      simp only [map_ofNat]; ring]
  rcases n with _ | _ | _ | _ | _ | k <;>
    simp [coeff_X_pow_mul', coeff_X_pow, coeff_X, show a 0 = 0 from rfl, a_succ_eq_solPair, solPair, -eq_intCast]
  have := recurrence (k + 5) (by omega)
  simp [a_succ_eq_solPair] at this
  linarith

end OMA.S_oeis_a336186.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a336186.main :=
  ⟨OMA.S_oeis_a336186.Proof.recurrence, OMA.S_oeis_a336186.Proof.gf_identity⟩

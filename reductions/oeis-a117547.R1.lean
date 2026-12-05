import OMAStatements.S_oeis_a117547
import Mathlib

-- Reduction oeis-a117547.R1 of A117547: numbers k such that 2*k^2+1 is a perfect power.
-- Credit: @shunendo181-boop
-- Proved here: (1) 2k^2+1 = x^2 forces k = 2*y_j for the Pell sequence x^2 - 8y^2 = 1
-- (Mathlib's Pell.eq_pell with a = 3), so once the odd prime exponents are settled the terms are
-- 0, 2, 11, 12, 70, 408, ... and the recurrence and the generating function follow.
-- (2) For odd k and a prime p = 3 (mod 4), 2k^2+1 = y^p is impossible: (y+1) m = y^p + 1 =
-- 2(k^2+1) with m = sum_{i<p} (-y)^i = 3 (mod 4), and -1 is not a square mod m.
-- What remains is Nagell's equation 2k^2+1 = y^p for odd primes p, split into H1 (k even:
-- only k = 0) and H2 (k odd, p = 1 (mod 4): only k = 11, where 2*11^2+1 = 3^5).

namespace OMA.R_oeis_a117547_R1
open OMA.S_oeis_a117547 PowerSeries

/-- If `b ≡ 3 (mod 4)` then `-1` is not a square mod `b`, so `b ∤ x² + 1`. -/
lemma not_dvd_sq_add_one (b : ℕ) (hb : b % 4 = 3) (x : ℤ) :
    ¬ (b : ℤ) ∣ x ^ 2 + 1 := by
  intro hd
  have hodd : Odd b := by rw [Nat.odd_iff]; omega
  have hJ : jacobiSym (-1) b = -1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
    have h2 : b % 2 = 1 := by omega
    simp [hb, h2]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨(x : ZMod b), ?_⟩
  have h0 : ((x ^ 2 + 1 : ℤ) : ZMod b) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at h0 ⊢
  linear_combination -h0

lemma pow_odd_zmod8 (x : ZMod 8) (i : ℕ) :
    x ^ (3 + 2 * i) = if x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 then x else 0 := by
  induction i with
  | zero => revert x; decide
  | succ i ih =>
    have key : ∀ y : ZMod 8, (if y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7 then y else 0) * y ^ 2 =
        if y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7 then y else 0 := by decide
    rw [show 3 + 2 * (i + 1) = (3 + 2 * i) + 2 by ring, pow_add, ih]
    exact key x

lemma geom_zmod8 (x : ZMod 8) (hx : x ^ 2 = 1) (j : ℕ) :
    ∑ i ∈ Finset.range (2 * j + 1), x ^ i = (j + 1) + j * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : x ^ (2 * j + 1) = x := by rw [pow_succ, pow_mul, hx, one_pow, one_mul]
    have h2 : x ^ (2 * j + 1 + 1) = 1 := by rw [pow_succ, h1, ← sq, hx]
    rw [h1, h2]; push_cast; ring

/-- The open case for even `k`: only `k = 0`. -/
def H1 : Prop := ∀ k y p : ℕ, p.Prime → p ≠ 2 → k % 2 = 0 → y ^ p = 2 * k ^ 2 + 1 → k = 0

/-- The open case for odd `k`, `p ≡ 1 (mod 4)`: only `k = 11` (`2·11² + 1 = 3⁵`). -/
def H2 : Prop := ∀ k y p : ℕ, p.Prime → p % 4 = 1 → k % 2 = 1 → y ^ p = 2 * k ^ 2 + 1 → k = 11

/-- Odd `k` with `p ≡ 3 (mod 4)`: `(y + 1) m = y^p + 1 = 2 (k² + 1)` with `m ≡ 3 (mod 4)`. -/
theorem closed (k y p : ℕ) (hp : 3 ≤ p) (hp4 : p % 4 = 3) (hk : k % 2 = 1) :
    y ^ p ≠ 2 * k ^ 2 + 1 := by
  intro he
  obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by omega⟩
  set m : ℤ := ∑ i ∈ Finset.range (2 * j + 1), (-(y : ℤ)) ^ i with hm
  have hprod : m * ((y : ℤ) + 1) = 2 * ((k : ℤ) ^ 2 + 1) := by
    have g := geom_sum_mul (-(y : ℤ)) (2 * j + 1)
    have hy : ((y : ℤ)) ^ (2 * j + 1) = 2 * (k : ℤ) ^ 2 + 1 := by exact_mod_cast he
    rw [Odd.neg_pow ⟨j, rfl⟩, hy] at g
    linear_combination -g
  have hy8 : (y : ZMod 8) = 2 * (k : ZMod 8) ^ 2 + 1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod 8)) he
    push_cast at h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (i + 1) + 1 = 3 + 2 * i by ring, pow_odd_zmod8] at h
    generalize (y : ZMod 8) = u at h ⊢
    generalize (k : ZMod 8) = z at h ⊢
    revert u z
    decide
  have hy3 : (y : ZMod 8) = 3 := by
    have hn : (k : ZMod 8) = ((k % 8 : ℕ) : ZMod 8) := by simp [ZMod.natCast_mod]
    rw [hy8, hn]
    have : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8 : (k % 8) <;> first | omega | decide
  have hsq : (-(y : ZMod 8)) ^ 2 = 1 := by rw [hy3]; decide
  have hm8 : (m : ZMod 8) = (j + 1) + j * (-(y : ZMod 8)) := by
    rw [hm]; push_cast; exact geom_zmod8 _ hsq j
  have hj : (j : ZMod 8) = ((j % 8 : ℕ) : ZMod 8) := by simp [ZMod.natCast_mod]
  have hres : (m : ZMod 8) = 3 ∨ (m : ZMod 8) = 7 := by
    rw [hm8, hj, hy3]
    have : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8 : (j % 8) <;> first | omega | decide
  have hmpos : 0 < m := by
    have h2 : (0 : ℤ) < 2 * ((k : ℤ) ^ 2 + 1) := by positivity
    rw [← hprod] at h2
    exact pos_of_mul_pos_left h2 (by positivity)
  have hmod : m % 8 = 3 ∨ m % 8 = 7 := by
    rcases hres with h | h
    · left
      have := (ZMod.intCast_eq_intCast_iff' m 3 8).mp (by simpa using h)
      simpa using this
    · right
      have := (ZMod.intCast_eq_intCast_iff' m 7 8).mp (by simpa using h)
      simpa using this
  have hcop : IsCoprime m 2 := ⟨1, -(m / 2), by omega⟩
  have hdvd : m ∣ (k : ℤ) ^ 2 + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨y + 1, by linear_combination -hprod⟩
  have hb : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmpos.le
  refine not_dvd_sq_add_one m.toNat ?_ k (hb ▸ hdvd)
  omega

theorem odd_pow (h1 : H1) (h2 : H2) (k y p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : y ^ p = 2 * k ^ 2 + 1) : k = 0 ∨ k = 11 := by
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact Or.inl (h1 k y p hp hp2 hk he)
  · by_cases hp4 : p % 4 = 1
    · exact Or.inr (h2 k y p hp hp4 hk he)
    · exact absurd he (closed k y p h3 (by omega) hk)

lemma a1 : 1 < 3 := by norm_num

lemma pell8 {x y : ℕ} (h : x * x - 8 * y * y = 1) : ∃ n, x = Pell.xn a1 n ∧ y = Pell.yn a1 n := by
  have key : ∀ D : ℕ, (D : ℤ) = 3 * 3 - 1 → x * x - D * y * y = 1 := by
    intro D hD; have : D = 8 := by omega
    subst this; exact h
  exact Pell.eq_pell a1 (key _ (by simpa [Pell.az] using Pell.dz_val a1))

lemma pell_eq8 (j : ℕ) : Pell.xn a1 j * Pell.xn a1 j - 8 * Pell.yn a1 j * Pell.yn a1 j = 1 := by
  have key : ∀ D : ℕ, (D : ℤ) = 3 * 3 - 1 →
      Pell.xn a1 j * Pell.xn a1 j - D * Pell.yn a1 j * Pell.yn a1 j = 1 →
      Pell.xn a1 j * Pell.xn a1 j - 8 * Pell.yn a1 j * Pell.yn a1 j = 1 := by
    intro D hD h; have : D = 8 := by omega
    subst this; exact h
  exact key _ (by simpa [Pell.az] using Pell.dz_val a1) (Pell.pell_eq a1 j)

lemma xn_succ8 (n : ℕ) : Pell.xn a1 (n + 1) = Pell.xn a1 n * 3 + 8 * Pell.yn a1 n := by
  have h := Pell.xn_succ a1 n
  have hd : _ := (by simpa [Pell.az] using Pell.dz_val a1)
  rw [h]
  have key : ∀ D : ℕ, (D : ℤ) = 3 * 3 - 1 →
      Pell.xn a1 n * 3 + D * Pell.yn a1 n = Pell.xn a1 n * 3 + 8 * Pell.yn a1 n := by
    intro D hD; have : D = 8 := by omega
    subst this; rfl
  exact key _ hd

/-- Squares: `x² = 2k² + 1` forces `k = 2 yₙ` for the Pell sequence `x² - 8 y² = 1`. -/
lemma sq_case (x k : ℕ) (h : x ^ 2 = 2 * k ^ 2 + 1) : ∃ j, k = 2 * Pell.yn a1 j := by
  have hk : k % 2 = 0 := by
    by_contra hk
    have hk1 : k % 2 = 1 := by omega
    have h8 := congrArg (fun t : ℕ => (t : ZMod 8)) h
    push_cast at h8
    have hn : (k : ZMod 8) = ((k % 8 : ℕ) : ZMod 8) := by simp [ZMod.natCast_mod]
    have hx : (x : ZMod 8) = ((x % 8 : ℕ) : ZMod 8) := by simp [ZMod.natCast_mod]
    rw [hn, hx] at h8
    have : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h8k : (k % 8) <;> interval_cases h8x : (x % 8) <;> first | omega | revert h8; decide
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have hxx : x * x = 8 * t * t + 1 := by rw [← sq, h]; ring
  have hp : x * x - 8 * t * t = 1 := by omega
  obtain ⟨n, -, hn⟩ := pell8 hp
  exact ⟨n, by rw [hn]⟩

lemma isTerm_iff (h1 : H1) (h2 : H2) (k : ℕ) :
    isTerm k ↔ (∃ j, k = 2 * Pell.yn a1 j) ∨ k = 11 := by
  constructor
  · rintro ⟨m, e, he2, hme⟩
    by_cases h2e : 2 ∣ e
    · obtain ⟨f, rfl⟩ := h2e
      left
      exact sq_case (m ^ f) k (by rw [← pow_mul, mul_comm]; exact hme)
    · have hp := Nat.minFac_prime (show e ≠ 1 by omega)
      obtain ⟨t, ht⟩ := Nat.minFac_dvd e
      have hp2 : e.minFac ≠ 2 := by
        intro h; apply h2e; rw [← h]; exact Nat.minFac_dvd e
      have hpow : (m ^ t) ^ e.minFac = 2 * k ^ 2 + 1 := by
        rw [← pow_mul, mul_comm, ← ht]; exact hme
      rcases odd_pow h1 h2 k (m ^ t) e.minFac hp hp2 hpow with h | h
      · left; exact ⟨0, by simp [h]⟩
      · right; exact h
  · rintro (⟨j, rfl⟩ | rfl)
    · refine ⟨Pell.xn a1 j, 2, le_rfl, ?_⟩
      have := pell_eq8 j
      have h8 : Pell.xn a1 j * Pell.xn a1 j = 8 * Pell.yn a1 j * Pell.yn a1 j + 1 := by omega
      rw [sq, h8]; ring
    · exact ⟨3, 5, by norm_num, by norm_num⟩

lemma yn2 : Pell.yn a1 2 = 6 := by
  simp [Pell.yn_succ, Pell.xn_succ]

variable (g : ℕ → ℕ)
  (hg : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 11 ∧ ∀ j, g (j + 3) = 2 * Pell.yn a1 (j + 2))

include hg in
lemma g_strictMono : StrictMono g := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 => rw [hg0, hg1]; norm_num
  | 1 => rw [hg1, hg2]; norm_num
  | 2 => rw [hg2, hg3, yn2]; norm_num
  | j + 3 =>
    rw [hg3, hg3]
    have := Pell.strictMono_y a1 (show j + 2 < j + 1 + 2 by omega)
    omega

include hg in
lemma g_term (h1 : H1) (h2 : H2) (n : ℕ) : isTerm (g n) := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  rw [isTerm_iff h1 h2]
  match n with
  | 0 => exact Or.inl ⟨0, by simp [hg0]⟩
  | 1 => exact Or.inl ⟨1, by simp [hg1]⟩
  | 2 => exact Or.inr hg2
  | j + 3 => exact Or.inl ⟨j + 2, hg3 j⟩

include hg in
lemma term_g (h1 : H1) (h2 : H2) (k : ℕ) (hk : isTerm k) : ∃ n, g n = k := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  rw [isTerm_iff h1 h2] at hk
  rcases hk with ⟨j, rfl⟩ | rfl
  · match j with
    | 0 => exact ⟨0, by simp [hg0]⟩
    | 1 => exact ⟨1, by simp [hg1]⟩
    | i + 2 => exact ⟨i + 3, hg3 i⟩
  · exact ⟨2, hg2⟩

include hg in
lemma nth_eq (h1 : H1) (h2 : H2) (n : ℕ) : Nat.nth isTerm n = g n := by
  have hinf : (Set.ofPred isTerm).Infinite :=
    Set.infinite_of_injective_forall_mem (g_strictMono g hg).injective (g_term g hg h1 h2)
  have hall : n ∈ {n : ℕ | ∀ hf : (Set.ofPred isTerm).Finite, n < hf.toFinset.card} :=
    fun hf => absurd hf hinf
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g ?_ ?_ ?_ hall).symm
  · intro k hk
    obtain ⟨m, hm⟩ := term_g g hg h1 h2 k hk
    exact ⟨m, fun hf => absurd hf hinf, hm⟩
  · intro m _
    exact g_term g hg h1 h2 m
  · exact (g_strictMono g hg).strictMonoOn _

include hg in
lemma rec_g (j : ℕ) : (g (j + 5) : ℤ) = 6 * (g (j + 4) : ℤ) - (g (j + 3) : ℤ) := by
  obtain ⟨-, -, -, hg3⟩ := hg
  rw [show j + 5 = (j + 2) + 3 by ring, show j + 4 = (j + 1) + 3 by ring, hg3, hg3, hg3]
  have := Pell.yn_succ_succ a1 (j + 2)
  push_cast
  have h' : (Pell.yn a1 (j + 2 + 2) : ℤ) + Pell.yn a1 (j + 2) = 2 * 3 * Pell.yn a1 (j + 2 + 1) := by
    exact_mod_cast this
  rw [show j + 2 + 2 = j + 4 by ring, show j + 2 + 1 = j + 3 by ring] at h'
  rw [show j + 1 + 2 = j + 3 by ring, show j + 2 + 2 = j + 4 by ring]
  linear_combination 2 * h'

include hg in
lemma g_vals : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 11 ∧ g 3 = 12 ∧ g 4 = 70 := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  refine ⟨hg0, hg1, hg2, ?_, ?_⟩
  · rw [hg3 0, yn2]
  · rw [hg3 1]
    simp only [Pell.yn_succ, xn_succ8, Pell.xn_one, Pell.yn_one, Pell.xn_zero, Pell.yn_zero]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117547.main := by
  intro h1 h2
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ,
      g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 11 ∧ ∀ j, g (j + 3) = 2 * Pell.yn a1 (j + 2) :=
    ⟨fun n => match n with
      | 0 => 0
      | 1 => 2
      | 2 => 11
      | j + 3 => 2 * Pell.yn a1 (j + 2), rfl, rfl, rfl, fun _ => rfl⟩
  have ha : ∀ n, a n = g (n - 1) := fun n => nth_eq g hg h1 h2 (n - 1)
  have hrec : ∀ n : ℕ, 5 < n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - (a (n - 2) : ℤ) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
    rw [ha, ha, ha]
    show (g (j + 5) : ℤ) = 6 * (g (j + 4) : ℤ) - (g (j + 3) : ℤ)
    exact rec_g g hg j
  refine ⟨hrec, ?_⟩
  obtain ⟨v0, v1, v2, v3, v4⟩ := g_vals g hg
  have hc : ∀ n, (if n = 0 then (0 : ℤ) else (a n : ℤ)) = (a n : ℤ) := by
    intro n
    by_cases h : n = 0
    · subst h; simp [ha, v0]
    · simp [h]
  have hA : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.mk (fun n => (g (n - 1) : ℤ)) := by
    congr 1; funext n; rw [hc, ha]
  rw [hA]
  set A := PowerSeries.mk (fun n => (g (n - 1) : ℤ)) with hAdef
  have hC : ∀ c : ℕ, (C (R := ℤ) (c : ℤ) : ℤ⟦X⟧) = (c : ℤ⟦X⟧) := fun c => map_natCast _ c
  have hL : (1 - 6 * X + X ^ 2) * A = A - C (R := ℤ) ((6 : ℕ) : ℤ) * (X * A) + X * (X * A) := by
    rw [hC]; push_cast; ring
  have hR : (X ^ 2 * (2 - X - 52 * X ^ 2 + 9 * X ^ 3) : ℤ⟦X⟧) =
      C (R := ℤ) ((2 : ℕ) : ℤ) * X ^ 2 - X ^ 3 - C (R := ℤ) ((52 : ℕ) : ℤ) * X ^ 4 +
        C (R := ℤ) ((9 : ℕ) : ℤ) * X ^ 5 := by
    rw [hC, hC, hC]; push_cast; ring
  rw [hL, hR]
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | n <;>
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_succ_X_mul, coeff_zero_X_mul,
      hAdef, coeff_mk] <;> norm_num [v0, v1, v2, v3, v4]
  have := rec_g g hg n
  push_cast at this ⊢
  linear_combination this

end OMA.R_oeis_a117547_R1

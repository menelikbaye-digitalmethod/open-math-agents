import FormalConjectures.OEIS.«253187»

/-!
# Squarefree parts of the ternary form for A253187

Completing the squares gives the form `2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2`.
Opposite nonzero residues modulo six on the first two coordinates survive scaling
by a number coprime to six, up to swapping the coordinates.
-/

-- Reduction OeisA253187.conjecture_1.R2 of Representations of $n$ as the sum of two pentagonal and a generalized decagonal number — conjecture 1
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA253187_conjecture_1_R2

private theorem multiplier_mod_six {d k : ℕ} (h : (d * k ^ 2) % 24 = 7) :
    k % 6 = 1 ∨ k % 6 = 5 := by
  have hmod : (d * k ^ 2) % 6 = 1 := by omega
  rw [Nat.mul_mod d (k ^ 2), Nat.pow_mod k 2] at hmod
  have hbound : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases k % 6 <;> norm_num at hmod <;> omega

private theorem square_mod_twenty_four {k : ℕ} (hk : k % 6 = 1 ∨ k % 6 = 5) :
    k ^ 2 % 24 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_mod_of_dvd k (show 6 ∣ 24 by norm_num)
  rw [← h] at hk
  have hbound : k % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases k % 24 <;> norm_num <;> norm_num at hk

private theorem scale_rep {d k : ℕ} (hk : k % 6 = 1 ∨ k % 6 = 5)
    (h : ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d) :
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d * k ^ 2 := by
  obtain ⟨a, b, c, ha, hb, heq⟩ := h
  have hscaled : 2 * (a * k) ^ 2 + 2 * (b * k) ^ 2 + 3 * (c * k) ^ 2 = d * k ^ 2 := by
    calc
      _ = (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2) * k ^ 2 := by ring
      _ = _ := by rw [heq]
  rcases hk with hk | hk
  · exact ⟨a * k, b * k, c * k, by rw [Nat.mul_mod, ha, hk],
      by rw [Nat.mul_mod, hb, hk], hscaled⟩
  · exact ⟨b * k, a * k, c * k, by rw [Nat.mul_mod, hb, hk],
      by rw [Nat.mul_mod, ha, hk], by simpa only [add_comm (2 * (b * k) ^ 2)] using hscaled⟩

private theorem first_pentagonal {a : ℕ} (ha : a % 6 = 5 ∨ a = 1) :
    ∃ x : ℕ, x ≤ Nat.polygonalNumber 5 x ∧ a ^ 2 = 24 * Nat.polygonalNumber 5 x + 1 := by
  rcases ha with ha | rfl
  · let t := a / 6
    have ha' : a = 6 * t + 5 := by dsimp [t]; omega
    have hEven : 2 ∣ 3 * (t + 1) * t := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mul_mod (3 * (t + 1)) t, Nat.mul_mod 3 (t + 1)]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · simp [h]
      · have h' : (t + 1) % 2 = 0 := by omega
        simp [h']
    have hDiv := Nat.mul_div_cancel' hEven
    refine ⟨t + 1, ?_, ?_⟩
    · unfold Nat.polygonalNumber
      exact Nat.le_add_left _ _
    · unfold Nat.polygonalNumber
      change a ^ 2 = 24 * (3 * (t + 1) * t / 2 + (t + 1)) + 1
      rw [ha']
      nlinarith only [hDiv]
  · exact ⟨0, Nat.zero_le _, by simp⟩

private theorem second_pentagonal {b : ℕ} (hb : b % 6 = 1) :
    ∃ y : ℕ, y ≤ Nat.generalizedPolygonalNumber 5 (-(y : ℤ)) ∧
      b ^ 2 = 24 * Nat.generalizedPolygonalNumber 5 (-(y : ℤ)) + 1 := by
  let y := b / 6
  have hb' : b = 6 * y + 1 := by dsimp [y]; omega
  have hForm : Nat.generalizedPolygonalNumber 5 (-(y : ℤ)) = (3 * y ^ 2 + y) / 2 := by
    unfold Nat.generalizedPolygonalNumber
    rw [if_pos (by norm_num : 3 ≤ (5 : ℕ))]
    have hCast : ((5 : ℕ) : ℤ) - 2 = 3 := by norm_num
    have hCast' : ((5 : ℕ) : ℤ) - 4 = 1 := by norm_num
    rw [hCast, hCast']
    have hNum : 3 * (-(y : ℤ)) ^ 2 - 1 * (-(y : ℤ)) = ((3 * y ^ 2 + y : ℕ) : ℤ) := by
      push_cast
      ring
    have hDivCast := Int.natCast_ediv (3 * y ^ 2 + y) 2
    norm_num only [Nat.cast_ofNat] at hDivCast
    rw [hNum, ← hDivCast, Int.toNat_natCast]
  have hEven : 2 ∣ 3 * y ^ 2 + y := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod 3 (y ^ 2), Nat.pow_mod y 2]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]
  have hDiv := Nat.mul_div_cancel' hEven
  refine ⟨y, ?_, ?_⟩ <;> rw [hForm]
  · nlinarith only [hDiv, Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) y]
  · rw [hb']
    nlinarith only [hDiv]

private theorem positive_of_rep (n : ℕ) {a b c : ℕ}
    (ha : a % 6 = 5 ∨ a = 1) (hb : b % 6 = 1)
    (h : 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = 48 * n + 31) : 0 < OeisA253187.a n := by
  obtain ⟨x, hx, ha'⟩ := first_pentagonal ha
  obtain ⟨y, hy, hb'⟩ := second_pentagonal hb
  let s := Nat.polygonalNumber 5 x + Nat.generalizedPolygonalNumber 5 (-(y : ℤ))
  have hsum : 48 * s + 3 * c ^ 2 + 4 = 48 * n + 31 := by dsimp [s]; omega
  have hs : s ≤ n := by omega
  have hxs : x ≤ s := le_trans hx (Nat.le_add_right _ _)
  have hys : y ≤ s := le_trans hy (Nat.le_add_left _ _)
  have hsq : c ^ 2 = 16 * (n - s) + 9 := by omega
  have hcount : OeisA253187.countGeneralizedDecagonalIndex (n - s) = 1 := by
    unfold OeisA253187.countGeneralizedDecagonalIndex
    rw [← hsq, Nat.sqrt_eq', ← pow_two, if_pos rfl]
  unfold OeisA253187.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  change 0 < (if s ≤ n then OeisA253187.countGeneralizedDecagonalIndex (n - s) else 0)
  rw [if_pos hs, hcount]
  exact Nat.one_pos

private theorem exceptional_base {n d : ℕ}
    (hd : d ∈ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ))
    (heq : d = 48 * n + 31) : 0 < OeisA253187.a n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact positive_of_rep n (a := 1) (b := 1) (c := 3) (Or.inr rfl) rfl (by norm_num; omega)
  · omega
  · omega
  · omega
  · exact positive_of_rep n (a := 1) (b := 25) (c := 11) (Or.inr rfl) rfl (by norm_num; omega)
  · omega
  · exact positive_of_rep n (a := 1) (b := 31) (c := 3) (Or.inr rfl) rfl (by norm_num; omega)

/-- Squarefree inputs in the progression `7 mod 24`, away from the small exceptions. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

/-- Prime-square multiples of the eight exceptional squarefree inputs. -/
def H2 : Prop :=
  ∀ d p : ℕ, d ∈ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    Nat.Prime p → 5 ≤ p →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d * p ^ 2

theorem main : H1 → H2 → type_of% @OeisA253187.conjecture_1 := by
  intro h1 h2 n
  obtain ⟨d, k, heq, hdSq⟩ := Nat.sq_mul_squarefree (48 * n + 31)
  have heq' : d * k ^ 2 = 48 * n + 31 := by simpa only [mul_comm] using heq
  have hmod : (d * k ^ 2) % 24 = 7 := by rw [heq']; omega
  have hk := multiplier_mod_six hmod
  have hd : d % 24 = 7 := by
    rw [Nat.mul_mod, square_mod_twenty_four hk, mul_one, Nat.mod_mod] at hmod
    exact hmod
  by_cases hExc : d ∈ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ)
  · by_cases hOne : k = 1
    · exact exceptional_base hExc (by simpa [hOne] using heq')
    · obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hOne
      have heqp : (d * q ^ 2) * p ^ 2 = 48 * n + 31 := by
        rw [← heq']
        ring
      have hpMod : p % 6 = 1 ∨ p % 6 = 5 := multiplier_mod_six (by rw [heqp]; omega)
      have hpGe : 5 ≤ p := by have := hp.two_le; omega
      have heqq : (d * p ^ 2) * q ^ 2 = 48 * n + 31 := by
        rw [← heq']
        ring
      have hq := multiplier_mod_six (show ((d * p ^ 2) * q ^ 2) % 24 = 7 by rw [heqq]; omega)
      obtain ⟨a, b, c, ha, hb, habc⟩ := scale_rep hq (h2 d p hExc hp hpGe)
      exact positive_of_rep n (Or.inl ha) hb (habc.trans heqq)
  · obtain ⟨a, b, c, ha, hb, habc⟩ := scale_rep hk (h1 d hdSq hd hExc)
    exact positive_of_rep n (Or.inl ha) hb (habc.trans heq')

end OMA.R_OeisA253187_conjecture_1_R2

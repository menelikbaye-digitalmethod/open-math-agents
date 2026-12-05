import OMAReductions.R_oeis_a175424_R1

/-!
# First-step images of the decimal digit-power iteration

Source: https://oeis.org/A175424
Credit: @William7743

The iterated exponentiation folds into a single power. Its exponent is a
product of decimal digits; bases 4, 8 and 9 are absorbed into bases 2 and 3.
Thus it suffices to study three further steps from five bases, with no prime
factor of the exponent larger than seven. Bases 5 and 6 retain their units
digit under positive powers; for these two bases the remaining problem is
an iteration on exponents, with terminal exponents zero and one. Three
congruence computations force a zero digit and remove infinite families
from the surviving exponent ranges.
-/

namespace OMA.R_oeis_a175424_R1_H2_R1

open OMA.S_oeis_a175424

private theorem fold_power (ds : List ℕ) (b : ℕ) :
    ds.foldl (· ^ ·) b = b ^ ds.prod := by
  induction ds generalizing b with
  | nil => simp
  | cons d ds ih => simp [ih, pow_mul]

private theorem smooth_product {ds : List ℕ} (digits : ∀ d ∈ ds, d < 10)
    (pos : ds.prod ≠ 0) {p : ℕ} (hp : p.Prime) (dvd : p ∣ ds.prod) : p ≤ 7 := by
  induction ds with
  | nil => simp [hp.not_dvd_one] at dvd
  | cons d ds ih =>
    simp only [List.prod_cons] at dvd pos
    rcases hp.dvd_mul.mp dvd with hd | hs
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (left_ne_zero_of_mul pos)) hd
      have hlt := digits d (by simp)
      by_contra! h
      have : p = 8 ∨ p = 9 := by omega
      rcases this with rfl | rfl <;> norm_num at hp
    · exact ih (fun z hz => digits z (by simp [hz])) (right_ne_zero_of_mul pos) hs

private theorem image_classification (n : ℕ) :
    step n < 10 ∨ ∃ b e : ℕ, (b = 5 ∨ b = 6 ∨ b = 2 ∨ b = 3 ∨ b = 7) ∧
      0 < e ∧ (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) ∧ step n = b^e := by
  unfold step
  cases he : Nat.digits 10 n with
  | nil => simp
  | cons d ds =>
    simp only [fold_power]
    by_cases hz : ds.prod = 0
    · simp [hz]
    have smooth := @smooth_product ds (fun z hz => Nat.digits_lt_base (by decide : 1 < 10)
      (he ▸ List.mem_cons_of_mem d hz)) hz
    have hd := Nat.digits_lt_base (by decide : 1 < 10) (he ▸ List.mem_cons_self (a := d) (l := ds))
    have rep {b c : ℕ} (hb : b = 5 ∨ b = 6 ∨ b = 2 ∨ b = 3 ∨ b = 7)
        (hc : c = 1 ∨ c = 2 ∨ c = 3) (h : d = b^c) :
        ∃ b e : ℕ, (b = 5 ∨ b = 6 ∨ b = 2 ∨ b = 3 ∨ b = 7) ∧
          0 < e ∧ (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) ∧ d^ds.prod = b^e := by
      refine ⟨b, c*ds.prod, hb, Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hz), ?_, ?_⟩
      · intro p hp hdiv
        rcases hp.dvd_mul.mp hdiv with hpc | hpe
        · have := Nat.le_of_dvd (show 0 < c by omega) hpc
          omega
        · exact smooth hp hpe
      · rw [h, pow_mul]
    interval_cases d
    · simp [zero_pow hz]
    · simp
    · exact Or.inr (rep (b := 2) (c := 1) (by decide) (by decide) (by decide))
    · exact Or.inr (rep (b := 3) (c := 1) (by decide) (by decide) (by decide))
    · exact Or.inr (rep (b := 2) (c := 2) (by decide) (by decide) (by decide))
    · exact Or.inr (rep (b := 5) (c := 1) (by decide) (by decide) (by decide))
    · exact Or.inr (rep (b := 6) (c := 1) (by decide) (by decide) (by decide))
    · exact Or.inr (rep (b := 7) (c := 1) (by decide) (by decide) (by decide))
    · exact Or.inr (rep (b := 2) (c := 3) (by decide) (by decide) (by decide))
    · exact Or.inr (rep (b := 3) (c := 2) (by decide) (by decide) (by decide))

private theorem zero_mem_digits_at {n j : ℕ} (large : 10^j ≤ n)
    (zero : n / 10^j % 10 = 0) : 0 ∈ Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one] at large zero
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), zero]
    simp
  | succ j ih =>
    rw [pow_succ] at large zero
    have bound : 10^j ≤ n/10 := (Nat.le_div_iff_mul_le (by decide)).2 large
    have hd := ih bound (by rwa [Nat.div_div_eq_div_mul, Nat.mul_comm 10])
    have hp : 0 < 10^j := by positivity
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n)]
    exact List.mem_cons_of_mem _ hd

private theorem even_residue_zero {b e : ℕ} (hb : b = 2 ∨ b = 6)
    (he : 0 < e) (hdiv : 2500 ∣ e) : 0 ∈ Nat.digits 10 (b^e) := by
  obtain ⟨k, rfl⟩ := hdiv
  cases k with
  | zero => simp at he
  | succ k =>
    have base : b^2500 % 100000 = 9376 := by
      rw [show 2500 = 100*25 by decide, pow_mul, Nat.pow_mod]
      rcases hb with rfl | rfl <;> norm_num
    have res (k : ℕ) : (b^2500)^(k+1) % 100000 = 9376 := by
      induction k with
      | zero => simpa using base
      | succ k ih =>
        rw [pow_succ _ (k+1), Nat.mul_mod, ih, base]
    have large (t : ℕ) (ht : 14 ≤ t) : 10000 ≤ b^t := by
      have h₁ : 10000 ≤ b^14 := by rcases hb with rfl | rfl <;> decide
      exact h₁.trans (Nat.pow_le_pow_right (by omega) ht)
    apply zero_mem_digits_at (j := 4) (large _ (by omega))
    have h := res k
    rw [pow_mul]
    norm_num
    omega

private theorem zero_mem_terminal {n : ℕ} (hz : 0 ∈ Nat.digits 10 n) :
    step n < 10 := by
  unfold step
  cases he : Nat.digits 10 n with
  | nil => simp [he] at hz
  | cons d ds =>
    change ds.foldl (· ^ ·) d < 10
    rw [fold_power]
    rw [he] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · by_cases hp : ds.prod = 0 <;> simp [hp, zero_pow]
    · simp [List.prod_eq_zero hz]

private theorem zero_digit_terminal {n i : ℕ} (hsize : 10 ^ (i + 1) ≤ n)
    (hzero : n / 10 ^ (i + 1) % 10 = 0) : step n < 10 :=
  zero_mem_terminal (zero_mem_digits_at hsize hzero)

private theorem residue_terminal {b e : ℕ}
    (cases : ((b = 3 ∨ b = 7) ∧ 100 ∣ e ∧ 0 < e) ∨
      (b = 5 ∧ 4 ∣ e ∧ 8 ≤ e)) : step (b ^ e) < 10 := by
  rcases cases with ⟨hb, hdiv, hpos⟩ | ⟨rfl, hdiv, hlarge⟩
  · obtain ⟨k, rfl⟩ := hdiv
    have base : b ^ 100 % 1000 = 1 := by
      rcases hb with rfl | rfl <;> norm_num
    have residue (k : ℕ) : (b ^ 100) ^ k % 1000 = 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, base]
    have hbpos : 0 < b := by omega
    have hsmall : 10 ≤ b ^ 3 := by rcases hb with rfl | rfl <;> decide
    have hsize := hsmall.trans (Nat.pow_le_pow_right hbpos (show 3 ≤ 100 * k by omega))
    apply zero_digit_terminal (i := 0) hsize
    have h := residue k
    rw [← pow_mul] at h
    norm_num
    omega
  · obtain ⟨k, rfl⟩ := hdiv
    have residue (k : ℕ) : (5 ^ 4 : ℕ) ^ (k + 1) % 10000 = 625 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ _ (k + 1), Nat.mul_mod, ih]
        decide
    have hsmall : 1000 ≤ (5 : ℕ) ^ 8 := by decide
    have hsize := hsmall.trans (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) hlarge)
    have h := residue (k - 1)
    rw [show k - 1 + 1 = k by omega, ← pow_mul] at h
    apply zero_digit_terminal (i := 2) hsize
    norm_num
    omega

/-- The units digit of every positive power of 5 or 6 is its base. -/
private theorem units_fixed {b : ℕ} (hb : b = 5 ∨ b = 6) (e : ℕ) :
    b^(e+1) % 10 = b := by
  induction e with
  | zero => rcases hb with rfl | rfl <;> decide
  | succ e ih =>
    rw [pow_succ b (e+1), Nat.mul_mod, ih]
    rcases hb with rfl | rfl <;> decide

/-- Removing the units digit leaves exactly the digits that form the next exponent. -/
private theorem fixed_orbit {b : ℕ} (hb : b = 5 ∨ b = 6) (e k : ℕ) :
    step^[k] (b^e) =
      b ^ ((fun t : ℕ => if t = 0 then 0 else (Nat.digits 10 (b^t / 10)).prod)^[k] e) := by
  let F (t : ℕ) := if t = 0 then 0 else (Nat.digits 10 (b^t / 10)).prod
  have semiconj : Function.Semiconj (fun t : ℕ => b^t) F step := by
    intro t
    cases t with
    | zero =>
      change b^(F 0) = step (b^0)
      simp [F, step]
    | succ t =>
      have hpos : 0 < b := by omega
      unfold step
      rw [Nat.digits_def' (by decide : 1 < 10) (pow_pos hpos (t+1)), units_fixed hb]
      simp [F, fold_power]
  exact (semiconj.iterate_right k e).symm

private theorem small_power {b e : ℕ} (hb : b = 5 ∨ b = 6) : b^e < 10 ↔ e ≤ 1 := by
  constructor
  · intro h
    by_contra! he
    have hle := Nat.pow_le_pow_right (by omega : 0 < b) (show 2 ≤ e by omega)
    rcases hb with rfl | rfl <;> norm_num at hle <;> omega
  · intro h
    have hle := Nat.pow_le_pow_right (show 0 < b by omega) h
    rw [pow_one] at hle
    omega

/-- The exponent dynamics for powers whose units digit is constant. -/
def H1 : Prop := ∀ b e : ℕ, ((b = 5 ∧ (e < 8 ∨ ¬ 4 ∣ e)) ∨ (b = 6 ∧ ¬ 2500 ∣ e)) →
    0 < e → (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) →
    let F := fun t : ℕ => if t = 0 then 0 else (Nat.digits 10 (b^t / 10)).prod
    (∃ k : ℕ, F^[k] e ≤ 1) → ∃ k ≤ 3, F^[k] e ≤ 1

/-- Powers of the three remaining bases. -/
def H2 : Prop := ∀ b e : ℕ, ((b = 2 ∧ ¬ 2500 ∣ e) ∨ ((b = 3 ∨ b = 7) ∧ ¬ 100 ∣ e)) →
    0 < e → (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) → (∃ k : ℕ, step^[k] (b^e) < 10) →
    ∃ k ≤ 3, step^[k] (b^e) < 10

theorem main : H1 → H2 → OMA.R_oeis_a175424_R1.H2 := by
  intro h₁ h₂ x hx
  obtain ⟨n, rfl⟩ := hx
  classical
  unfold a
  split
  next hit =>
    suffices bound : Nat.find hit ≤ 4 by exact_mod_cast bound
    by_cases small : n < 10
    · exact (Nat.find_min' hit (m := 0) small).trans (by decide)
    have next_hit : ∃ k : ℕ, step^[k] (step n) < 10 := by
      obtain ⟨k, hk⟩ := hit
      cases k with
      | zero => exact (small hk).elim
      | succ k => exact ⟨k, hk⟩
    have bound : ∃ k ≤ 3, step^[k] (step n) < 10 := by
      rcases image_classification n with hs | ⟨b,e,hb,he,hp,eq⟩
      · exact ⟨0, by decide, hs⟩
      rw [eq] at next_hit ⊢
      by_cases evenCase : (b = 2 ∨ b = 6) ∧ 2500 ∣ e
      · exact ⟨1, by decide, zero_mem_terminal (even_residue_zero evenCase.1 he evenCase.2)⟩
      by_cases oddCase : ((b = 3 ∨ b = 7) ∧ 100 ∣ e ∧ 0 < e) ∨
          (b = 5 ∧ 4 ∣ e ∧ 8 ≤ e)
      · exact ⟨1, by decide, residue_terminal oddCase⟩
      rcases or_assoc.symm.mp hb with fixed | other
      · simp only [fixed_orbit fixed, small_power fixed] at next_hit ⊢
        refine h₁ b e ?_ he hp next_hit
        rcases fixed with rfl | rfl
        · exact Or.inl ⟨rfl, by by_contra! h; exact oddCase (Or.inr ⟨rfl,h.2,h.1⟩)⟩
        · exact Or.inr ⟨rfl, fun d => evenCase ⟨Or.inr rfl,d⟩⟩
      · refine h₂ b e ?_ he hp next_hit
        rcases other with rfl | h
        · exact Or.inl ⟨rfl, fun d => evenCase ⟨Or.inl rfl,d⟩⟩
        · exact Or.inr ⟨h, fun d => oddCase (Or.inl ⟨h,d,he⟩)⟩
    obtain ⟨k, hk, hterm⟩ := bound
    exact (Nat.find_min' hit (m := k+1) hterm).trans (by omega)
  next => norm_num

end OMA.R_oeis_a175424_R1_H2_R1

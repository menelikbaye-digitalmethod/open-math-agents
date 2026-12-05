import OMAStatements.S_oeis_a354242
import Mathlib

namespace OMA.S_oeis_a354242

private def Δ : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, x => f x
  | j + 1, f, x => Δ j f (x + 1) - Δ j f x

private lemma Δ_mul (f : ℕ → ℤ) (j x : ℕ) :
    Δ (j + 1) (fun y => (y : ℤ) * f y) x =
      (x + j + 1 : ℤ) * Δ (j + 1) f x + (j + 1 : ℤ) * Δ j f x := by
  induction j generalizing x with
  | zero => simp [Δ]; ring
  | succ j ih =>
    change Δ (j + 1) _ (x + 1) - Δ (j + 1) _ x = _
    rw [ih (x + 1), ih x]
    have hx : Δ (j + 1) f x = Δ j f (x + 1) - Δ j f x := rfl
    have hs : Δ (j + 2) f x = Δ (j + 1) f (x + 1) - Δ (j + 1) f x := rfl
    rw [hs]; push_cast; linear_combination -((j : ℤ) + 1) * hx

private lemma Δ_one (j x : ℕ) : Δ (j + 1) (fun _ => 1) x = 0 := by
  induction j generalizing x with
  | zero => simp [Δ]
  | succ j ih => change Δ (j + 1) _ (x + 1) - Δ (j + 1) _ x = 0; rw [ih, ih, sub_self]

private lemma Δ_pow (n j : ℕ) :
    Δ j (fun x => (x : ℤ) ^ n) 0 = ((j.factorial * Nat.stirlingSecond n j : ℕ) : ℤ) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [Δ]
    | succ j => simp [Δ_one]
  | succ n ih =>
    cases j with
    | zero => simp [Δ, pow_succ]
    | succ j =>
      simp only [pow_succ']
      rw [Δ_mul, ih (j + 1), ih j, Nat.stirlingSecond_succ_succ]
      simp [Nat.factorial_succ]; ring

private lemma pow_per {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (x : ℕ) :
    x ^ (n + k.totient) ≡ x ^ n [MOD k] := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Nat.ModEq, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n + k.totient ≠ 0)]
  have hle : x ^ n ≤ x ^ (n + k.totient) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by omega)
  refine ((Nat.modEq_iff_dvd' hle).2 ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p e hp hpk =>
    (Nat.modEq_iff_dvd' hle).1 ?_.symm)).symm
  by_cases hpx : p ∣ x
  · have he : e ≤ n := (Nat.lt_pow_self hp.one_lt).le.trans ((Nat.le_of_dvd hk hpk).trans hn)
    have hz : ∀ m, e ≤ m → x ^ m ≡ 0 [MOD p ^ e] := fun m hm =>
      Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow_of_dvd_of_le hpx hm)
    exact (hz _ he).trans (hz _ (by omega)).symm
  · have hE : x ^ (p ^ e).totient ≡ 1 [MOD p ^ e] :=
      Nat.ModEq.pow_totient (hp.coprime_pow_of_not_dvd hpx)
    obtain ⟨t, ht⟩ := Nat.totient_dvd_of_dvd hpk
    rw [pow_add, ht, pow_mul]
    simpa using ((hE.pow t).mul_left (x ^ n)).symm

private lemma Δ_mod {k : ℕ} {f g : ℕ → ℤ} (h : ∀ x, f x ≡ g x [ZMOD k]) (j x : ℕ) :
    Δ j f x ≡ Δ j g x [ZMOD k] := by
  induction j generalizing x with
  | zero => exact h x
  | succ j ih => exact (ih (x + 1)).sub (ih x)

private lemma trunc (g : ℕ → ℤ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    egfSequence g n ≡ ∑ j ∈ Finset.range k, g j * j.factorial * Nat.stirlingSecond n j [ZMOD k] := by
  unfold egfSequence
  rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ n + 1 by omega)]
  have htail : (∑ j ∈ Finset.Ico k (n + 1), g j * j.factorial * Nat.stirlingSecond n j) ≡ 0 [ZMOD k] :=
    Int.ModEq.sum_zero fun j hj => Int.modEq_zero_iff_dvd.2
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (Nat.dvd_factorial hk (Finset.mem_Ico.1 hj).1)) _) _)
  simpa using htail.add_left (∑ j ∈ Finset.range k, g j * j.factorial * Nat.stirlingSecond n j)

private lemma S_per (g : ℕ → ℤ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (j : ℕ) :
    g j * j.factorial * Nat.stirlingSecond (n + k.totient) j ≡
      g j * j.factorial * Nat.stirlingSecond n j [ZMOD k] := by
  have h := Δ_mod (fun x => by simpa [Nat.cast_pow] using Int.natCast_modEq_iff.2 (pow_per hk hn x)) j 0
  rw [Δ_pow, Δ_pow] at h
  simpa [Nat.cast_mul, mul_assoc] using h.mul_left (g j)

private lemma per (g : ℕ → ℤ) : totientPeriod (egfSequence g) := fun k hk =>
  ⟨k.totient, Nat.totient_pos.2 hk, dvd_refl _, k, fun n hn =>
    (trunc g hk (by omega)).trans
      ((Int.ModEq.sum fun j _ => S_per g hk hn j).trans (trunc g hk hn).symm)⟩

end OMA.S_oeis_a354242

theorem OMA.solution : type_of% @OMA.S_oeis_a354242.main :=
  ⟨OMA.S_oeis_a354242.per fun j => (Nat.choose (2 * j) j : ℤ), OMA.S_oeis_a354242.per⟩

import OMAStatements.S_oeis_a363414
import Mathlib

namespace OMA.A363414proof

open OMA.S_oeis_a363414

/-- The factor `1 + 2 (k + 1) i`. -/
def f (k : ℕ) : ℤ√(-1) := ⟨1, 2 * ((k : ℤ) + 1)⟩

def g (n : ℕ) : ℤ√(-1) := ∏ k ∈ Finset.range n, f k

lemma prod_eq (n : ℕ) : prod n = ((g n).re, (g n).im) := by
  induction n with
  | zero => simp [prod, g]
  | succ n ih =>
    rw [prod, ih]
    simp only [g, Finset.prod_range_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, f]
    ext <;> simp <;> ring

lemma im_dvd {s : Finset ℕ} (h : ℕ → ℤ√(-1)) (m : ℤ) (hh : ∀ k ∈ s, m ∣ (h k).im) :
    m ∣ (∏ k ∈ s, h k).im := by
  refine Finset.prod_induction h (fun z => m ∣ z.im) (fun z w hz hw => ?_) (by simp) hh
  rw [Zsqrtd.im_mul]
  exact dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_left hz _)

lemma pair (m : ℕ) : g (2 * m) = ∏ k ∈ Finset.range m, (f k * f (2 * m - 1 - k)) := by
  rw [g, Finset.prod_mul_distrib, two_mul, Finset.prod_range_add]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 1; omega

lemma odd_case (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : (p : ℤ) ∣ a (p - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := hp.eq_two_or_odd'.resolve_left h2
  have hpim : (p : ℤ) ∣ (g (p - 1)).im := by
    rw [show p - 1 = 2 * m by omega, pair]
    refine im_dvd _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Zsqrtd.im_mul]
    simp only [f]
    rw [show ((2 * m - 1 - k : ℕ) : ℤ) = 2 * m - 1 - k by
      rw [Nat.cast_sub (by omega : k ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring]
    exact ⟨2, by rw [hm]; push_cast; ring⟩
  have h2im : (2 : ℤ) ∣ (g (p - 1)).im := by
    refine im_dvd _ _ fun k _ => ?_
    exact ⟨(k : ℤ) + 1, by simp [f]⟩
  obtain ⟨c, hc⟩ := h2im
  have ha : a (p - 1) = c := by
    unfold a; rw [prod_eq]; simp only; rw [hc]; omega
  rw [ha]
  rw [hc] at hpim
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp'.dvd_or_dvd hpim with h | h
  · exfalso
    have := Int.le_of_dvd (by norm_num) h
    have := hp.two_le
    omega
  · exact h

theorem a363414 : type_of% @OMA.S_oeis_a363414.main := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2
    exact ⟨3, by norm_num, by decide⟩
  · exact ⟨p - 1, by have := hp.two_le; omega, odd_case p hp h2⟩

end OMA.A363414proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363414.main := OMA.A363414proof.a363414

import OMAReductions.R_oeis_a067992_R2_H3_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
For a modulus d with at least four units, count the units over v complete
periods. For moduli 4 and 6, send each unit to the start of its block
of length p, where p is a prime factor of u.
Credit: @Haruzame0
-/

namespace A067992Count

open Finset

private def count (a v : ℕ) : ℕ :=
  ((range v).filter (Nat.Coprime a)).card

private theorem count_blocks (d v : ℕ) : count d (d * v) = d.totient * v := by
  exact OMA.R_oeis_a067992_R2.below_blocks d v

private theorem same_coprimes {d u : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) (x : ℕ) :
    Nat.Coprime (d * u) x ↔ Nat.Coprime d x := by
  rw [Nat.coprime_mul_iff_left]
  refine ⟨And.left, fun hd => ⟨hd, ?_⟩⟩
  by_contra hn
  obtain ⟨p, hp, hpu, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h p hp hpu, hpx⟩) hd

private theorem totient_four {d : ℕ} (hd : 4 ≤ d) (h4 : d ≠ 4) (h6 : d ≠ 6) :
    4 ≤ d.totient := by
  by_contra! small
  have bound := OMA.R_oeis_a067992_R2.small_totient_bound d (by omega) (by omega)
  have cert : ∀ k : Fin 19, 4 ≤ k.val → k.val ≠ 4 → k.val ≠ 6 →
      4 ≤ k.val.totient := by decide +kernel
  exact (Nat.not_le_of_lt small) (cert ⟨d, by omega⟩ hd h4 h6)

private theorem small_count {d u p v : ℕ} (hp : p.Prime) (hpu : p ∣ u)
    (hinj : ∀ x y : ℕ, Nat.Coprime d x → Nat.Coprime d y → x / p = y / p → x = y) :
    count u v + count d v ≤ v := by
  have inj : ((range v).filter (Nat.Coprime d)).card ≤
      ((range v).filter (fun x => ¬ Nat.Coprime u x)).card := by
    apply card_le_card_of_injOn (fun x => x / p * p)
    · intro x hx
      have hx' : x < v := mem_range.mp (mem_filter.mp hx).1
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ((Nat.div_mul_le_self x p).trans_lt hx'), ?_⟩
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp, hpu, dvd_mul_left p (x / p)⟩
    · intro x hx y hy he
      exact hinj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
        (Nat.eq_of_mul_eq_mul_right hp.pos he)
  have add := card_filter_add_card_filter_not (s := range v) (Nat.Coprime u)
  simpa only [count, card_range] using (Nat.add_le_add_left inj _).trans_eq add

private theorem odd_inj {d : ℕ} (even : 2 ∣ d) (x y : ℕ)
    (hx : Nat.Coprime d x) (hy : Nat.Coprime d y) (h : x / 2 = y / 2) : x = y := by
  obtain ⟨i, hi⟩ := (hx.of_dvd_left even).odd_of_left
  obtain ⟨j, hj⟩ := (hy.of_dvd_left even).odd_of_left
  omega

private theorem coprime_six_residue {x : ℕ} (h : Nat.Coprime 6 x) :
    x % 6 = 1 ∨ x % 6 = 5 := by
  have hx : Nat.Coprime 6 (x % 6) := by
    apply (Nat.coprime_add_mul_left_right 6 (x % 6) (x / 6)).mp
    simpa only [Nat.mod_add_div] using h
  have hlt := Nat.mod_lt x (by decide : 0 < 6)
  have tab : ∀ r : Fin 6, Nat.Coprime 6 r.val → r.val = 1 ∨ r.val = 5 := by
    decide +kernel
  exact tab ⟨x % 6, hlt⟩ hx

private theorem six_inj (x y : ℕ) (hx : Nat.Coprime 6 x) (hy : Nat.Coprime 6 y)
    (h : x / 3 = y / 3) : x = y := by
  have rx := coprime_six_residue hx
  have ry := coprime_six_residue hy
  omega

theorem counting_step : ∀ d u v : ℕ, 1 < d → 1 < u → 0 < v →
    (∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) →
    ((range (d * v)).filter (Nat.Coprime (d * u))).card <
      2 * ((range v).filter (Nat.Coprime u)).card +
      2 * ((range v).filter (Nat.Coprime (d * u))).card →
    d = 2 ∨ d = 3 := by
  intro d u v hd hu _ h hlt
  by_contra hn
  have hd₄ : 4 ≤ d := by omega
  have eq (w : ℕ) : count (d * u) w = count d w := by
    unfold count
    simp only [same_coprimes h]
  change count (d * u) (d * v) < 2 * count u v + 2 * count (d * u) v at hlt
  rw [eq, eq, count_blocks] at hlt
  by_cases h4 : d = 4
  · subst d
    obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd (ne_of_gt hu)
    have hp4 : p ∣ 4 := h p hp hpu
    have hp2 : p = 2 := by
      have dvd := (hp.dvd_mul.mp (show p ∣ 2 * 2 from hp4)).elim id id
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp dvd
    subst p
    have bound := small_count (d := 4) (v := v) (by decide) hpu (odd_inj (by decide))
    rw [show Nat.totient 4 = 2 by decide +kernel] at hlt
    omega
  by_cases h6 : d = 6
  · subst d
    obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd (ne_of_gt hu)
    have hp6 := h p hp hpu
    have hp23 : p = 2 ∨ p = 3 := by
      rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hp6) with hp2 | hp3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3)
    have bound : count u v + count 6 v ≤ v := by
      rcases hp23 with rfl | rfl
      · exact small_count hp hpu (odd_inj (by decide))
      · exact small_count hp hpu six_inj
    rw [show Nat.totient 6 = 2 by decide +kernel] at hlt
    omega
  have hφ := totient_four hd₄ h4 h6
  have hlow : 4 * v ≤ d.totient * v := Nat.mul_le_mul_right v hφ
  have hu' : count u v ≤ v := by
    simpa [count] using card_filter_le (s := range v) (p := Nat.Coprime u)
  have hd' : count d v ≤ v := by
    simpa [count] using card_filter_le (s := range v) (p := Nat.Coprime d)
  omega

end A067992Count

theorem OMA.solution : OMA.R_oeis_a067992_R2_H3_R1.H1 :=
  A067992Count.counting_step

import OMAStatements.S_oeis_a256171
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem D (t : ℕ) : ∀ w a b : ℤ, t*w = a^2+a*b+b^2 →
    (∀ q : ℕ, q.Prime → q ∣ t → (q:ℤ) ∣ w → q % 3 ≠ 2) → t % 3 ≠ 2 := by
  refine Nat.strong_induction_on t fun t ih w a b h hq => ?_
  by_cases r : t < 2
  · omega
  obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have := hp.two_le
  have o : (p:ℤ) ≠ 0 := by omega
  push_cast at h
  by_cases c : p % 3 = 2
  · have : (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b := by
      have := Fact.mk hp
      have h : ((a^2+a*b+b^2 : ℤ) : ZMod p) = 0 := by rw [← h]; simp
      push_cast at h
      simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have k : ∀ x : ZMod p, (x^3)^(2*(p/3)+1) = x := fun x => by
        rw [← pow_mul, show 3*(2*(p/3)+1) = p+(p-1) by omega, pow_add, ZMod.pow_card, ← pow_succ',
          Nat.sub_add_cancel hp.one_lt.le, ZMod.pow_card]
      have e : (a:ZMod p) = b := by
        rw [← k a, ← k b, show (a:ZMod p)^3 = b^3 by linear_combination (a - b : ZMod p) * h]
      have : ((3*(p/3)+2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ⟨1, by omega⟩
      push_cast at this
      have : (b:ZMod p)^2 = 0 := by
        linear_combination (1 + ((p/3 : ℕ) : ZMod p)) * (h - (a+2*b : ZMod p) * e) - (b:ZMod p)^2 * this
      simp_all
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := this
    have e : (t:ℤ)*w = p*(a^2+a*b+b^2) := mul_left_cancel₀ o (by linear_combination h)
    obtain ⟨t, rfl⟩ := Int.natCast_dvd_natCast.mp (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
      ⟨_, e⟩).resolve_right (hq p hp (dvd_mul_right p t) · c))
    have := ih t (by nlinarith [Nat.le_mul_of_pos_left t hp.pos]) w a b
      (mul_left_cancel₀ o (by push_cast at e; linear_combination e))
      fun q r h2 => hq q r ((h2.mul_left _).mul_left _)
    rw [Nat.mul_mod, Nat.mul_mod p, c]
    omega
  · have := ih t (by nlinarith) (p*w) a b (by linear_combination h) fun q r h2 h3 =>
      ((Nat.prime_iff_prime_int.mp r).dvd_or_dvd h3).elim
        (fun h4 => (Nat.prime_dvd_prime_iff_eq r hp).1 (Int.natCast_dvd_natCast.mp h4) ▸ c)
        (hq q r (h2.mul_left _))
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1) with h | h <;> simp [Nat.mul_mod, h] <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256171.main) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.2 14 (by omega) (by omega))
  obtain ⟨p, hp, g, m⟩ := Nat.exists_prime_gt_modEq_one N (k := 12) (by omega)
  obtain ⟨J, rfl⟩ : ∃ J, p = 12*J+13 :=
    ⟨p/12-1, by have := hp.two_le; have : p % 12 = 1 := m; omega⟩
  obtain ⟨x, y, z, e⟩ := hN (18*J^2+39*J+18) (by omega)
  push_cast [OMA.S_oeis_a256171.genPolygonal] at e
  generalize hu : 3*(J:ℤ)+2+x+y+z = u
  have hc : 12*(u*J)+11*u-2*(u*(u-1)) = 4*(x^2+y^2+z^2-x*y-y*z-x*z) := by
    subst hu; ring_nf at e ⊢; omega
  obtain ⟨t, rfl⟩ : 4 ∣ u := by have := (Int.even_mul_pred_self u).two_dvd; omega
  lift t to ℕ using (by nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)])
  exact D t (12*J+13-8*t) (x-y) (y-z) (mul_left_cancel₀ four_ne_zero (by linear_combination hc))
    (fun q hq h4 h5 => by
      have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (Int.natCast_dvd_natCast.1 (by
        simpa using dvd_add h5 ((Int.natCast_dvd_natCast.2 h4).mul_left 8)))
      omega) (by omega)

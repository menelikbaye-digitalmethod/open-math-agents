import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1

/-!
The square-prime step was first proved by @ppleskov following the reduction
by @marcusbuffett. The order argument below works for arbitrary prime powers.
-/

open Polynomial

private theorem unit_prime_power {p e n : ℕ} (hp : p.Prime) (he : 0 < e)
    (hd : p ∣ n) (u : (ZMod (p ^ e))ˣ) (hu : u ^ n = u) (hn : 0 < n) :
    u ^ (p - 1) = 1 := by
  have ho : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one (by
    apply mul_right_cancel (b := u)
    simpa [← pow_succ, Nat.sub_add_cancel hn] using hu)
  have hc : (orderOf u).Coprime p := by
    apply Nat.Coprime.coprime_dvd_left ho
    apply Nat.Coprime.coprime_dvd_right hd
    exact (Nat.coprime_self_sub_left hn).mpr (Nat.coprime_one_left _)
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hord := orderOf_dvd_natCard u
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he] at hord
  exact orderOf_dvd_iff_pow_eq_one.mp ((hc.pow_right _).dvd_of_dvd_mul_left hord)

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1.H1 := by
  intro n r hn
  dsimp only
  intro h p hp hd
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have he := congrArg (eval (1 : ZMod n)) hg
  norm_num at he
  let φ := ZMod.castHom hd (ZMod (p ^ 2))
  have h3 : (3 : ZMod (p ^ 2)) ^ n = 3 := by
    simpa only [map_pow, map_ofNat] using congrArg φ (sub_eq_zero.mp he)
  have hne : p ≠ 3 := by
    rintro rfl
    rw [show n = (n - 2) + 2 by omega, pow_add,
      show (3 : ZMod (3 ^ 2)) ^ 2 = 0 by decide, mul_zero] at h3
    exact (by decide : (0 : ZMod (3 ^ 2)) ≠ 3) h3
  refine ⟨hne, ?_⟩
  let u := ZMod.unitOfCoprime 3 (((Nat.coprime_primes (by decide) hp).mpr hne.symm).pow_right 2)
  have hv : (u : ZMod (p ^ 2)) = 3 := rfl
  have hu : u ^ n = u := Units.ext (by simpa [hv] using h3)
  have hh := unit_prime_power hp (by decide) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd) u hu (by omega)
  simpa [hv] using congrArg Units.val hh

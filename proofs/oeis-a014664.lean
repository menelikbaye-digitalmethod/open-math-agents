import OMAStatements.S_oeis_a014664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a014664.main := by
  intro p k hp hodd hw hk
  have := Fact.mk hp
  have hp2 := hp.two_le
  have E (N n : ℕ) : (2 : ZMod N) ^ n = 1 ↔ N ∣ 2 ^ n - 1 := by
    rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow, ← ZMod.natCast_eq_natCast_iff]; push_cast; exact eq_comm
  have h2 : ¬ p ∣ 2 := fun h => by
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h; exact absurd hodd (by decide)
  have Z (n : ℕ) (h : n ≠ 0) : 2 ^ n - 1 ≠ 0 := (Nat.sub_pos_of_lt (Nat.one_lt_two_pow h)).ne'
  set d := orderOf (2 : ZMod p)
  have hA (n) : p ∣ 2 ^ n - 1 ↔ d ∣ n := by rw [← E, orderOf_dvd_iff_pow_eq_one]
  obtain ⟨e, he⟩ : d ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one fun h => h2 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
  have hd : d ≠ 0 := by rintro h; simp [h] at he; omega
  have he0 : e ≠ 0 := by rintro rfl; omega
  have hV (m) (hm : m ≠ 0) :
      padicValNat p (2 ^ (d * m) - 1) = padicValNat p (2 ^ d - 1) + padicValNat p m := by
    have := padicValNat.pow_sub_pow hodd (Nat.one_lt_two_pow hd) ((hA d).2 dvd_rfl)
      (fun h => h2 (hp.dvd_of_dvd_pow h)) hm
    rwa [one_pow, ← pow_mul] at this
  have v1 := hV e he0
  have hpe : ¬ p ∣ e := fun h => by
    have := Nat.le_of_dvd (by omega) h; have := Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero hd); omega
  rw [← he, padicValNat.eq_zero_of_not_dvd hpe, add_zero] at v1
  rw [padicValNat_dvd_iff_le (Z _ (by omega)), v1] at hw
  have := one_le_padicValNat_of_dvd (Z d hd) ((hA d).2 dvd_rfl)
  have K (n) : p ^ k ∣ 2 ^ n - 1 ↔ d * p ^ (k - 1) ∣ n := by
    by_cases hn : d ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rw [Nat.mul_dvd_mul_iff_left (by omega), padicValNat_dvd_iff_le (Z _ (by positivity)),
        padicValNat_dvd_iff_le hm, hV m hm]
      omega
    · exact iff_of_false (fun h => hn ((hA n).1 ((dvd_pow_self p (by omega)).trans h)))
        fun h => hn ((dvd_mul_right _ _).trans h)
  exact Nat.dvd_right_iff_eq.1 fun n => by rw [orderOf_dvd_iff_pow_eq_one, E, K]

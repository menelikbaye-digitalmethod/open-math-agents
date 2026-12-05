import OMAStatements.S_mo_384666
import Mathlib

open OMA.S_mo_384666

private def unitPart (p x : ℕ) : ℕ := x / p ^ padicValNat p x

private def colourAt (p w x : ℕ) : Fin 2 × Bool :=
  (⟨(padicValNat p x / w) % 2, Nat.mod_lt _ (by decide)⟩,
    decide (unitPart p x % p ≤ p / 2))

private theorem residue_sum_ne_zero {p r s : ℕ} (hp : p % 2 = 1)
    (hr : 0 < r) (hs : 0 < s) (hrp : r < p) (hsp : s < p)
    (h : decide (r ≤ p / 2) = decide (s ≤ p / 2)) : (r + s) % p ≠ 0 := by
  by_cases hlow : r ≤ p / 2
  · have hslow : s ≤ p / 2 := by simpa [hlow, eq_comm] using h
    rw [Nat.mod_eq_of_lt (show r + s < p by omega)]
    omega
  · have hshi : ¬ s ≤ p / 2 := by simpa [hlow, eq_comm] using h
    have he : r + s = (r + s - p) + p := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (show r + s - p < p by omega)]
    omega

private theorem val_sum {p x y : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hx : 0 < x) (hy : 0 < y)
    (h : decide (unitPart p x % p ≤ p / 2) = decide (unitPart p y % p ≤ p / 2)) :
    padicValNat p (x + y) = min (padicValNat p x) (padicValNat p y) := by
  by_cases hv : padicValNat p x = padicValNat p y
  · have hfactor (z : ℕ) : unitPart p z * p ^ padicValNat p z = z :=
      Nat.div_mul_cancel pow_padicValNat_dvd
    have hunit (z : ℕ) (hz : 0 < z) : 0 < unitPart p z % p := by
      have hval : padicValNat p (unitPart p z) = 0 := by
        simpa only [unitPart, Nat.sub_self] using
          (padicValNat.div_pow (p := p) (b := z) pow_padicValNat_dvd :
            padicValNat p (z / p ^ padicValNat p z) = padicValNat p z - padicValNat p z)
      have hnz : unitPart p z ≠ 0 := by
        intro he
        have hf := hfactor z
        rw [he, zero_mul] at hf
        omega
      by_contra! hn
      have hd := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hn)
      have := one_le_padicValNat_of_dvd hnz hd
      omega
    have pp : 0 < p := (Fact.out : p.Prime).pos
    have hd : ¬ p ∣ unitPart p x + unitPart p y := by
      intro hd
      have hmod := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod] at hmod
      exact residue_sum_ne_zero hp (hunit x hx) (hunit y hy)
        (Nat.mod_lt _ pp) (Nat.mod_lt _ pp) h hmod
    have hf : (unitPart p x + unitPart p y) * p ^ padicValNat p x = x + y := by
      rw [add_mul, hfactor x, hv, hfactor y]
    have hne : unitPart p x + unitPart p y ≠ 0 := by
      intro he
      exact hd (he.symm ▸ dvd_zero p)
    rw [← hf, padicValNat.mul hne (pow_ne_zero _ pp.ne'), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hd, zero_add, hv, min_self]
  · have hne : padicValRat p (x : ℚ) ≠ padicValRat p (y : ℚ) := by
      rw [padicValRat.of_nat, padicValRat.of_nat]
      exact_mod_cast hv
    have he := padicValRat.add_eq_min (p := p) (q := x) (r := y)
      (by positivity) (by positivity) (by positivity) hne
    rw [← Nat.cast_add, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat] at he
    exact_mod_cast he

private theorem level_sum {p w x y : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hx : 0 < x) (hy : 0 < y) (h : colourAt p w x = colourAt p w y) :
    (colourAt p w (x + y)).1 = (colourAt p w x).1 := by
  have hunit := congrArg Prod.snd h
  have he := val_sum hp hx hy hunit
  apply Fin.ext
  change (padicValNat p (x + y) / w) % 2 = (padicValNat p x / w) % 2
  rw [he]
  rcases le_total (padicValNat p x) (padicValNat p y) with hxy | hyx
  · rw [min_eq_left hxy]
  · rw [min_eq_right hyx]
    exact (congrArg (fun c : Fin 2 × Bool => c.1.val) h).symm

private theorem colour_odd_left {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : m.Coprime n) (hodd : m % 2 = 1) :
    ∃ colour : ℕ → Fin 2 × Bool, Avoids m n colour := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have hpn : ¬ p ∣ n := by
    intro hpn
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
  have hp2 : p ≠ 2 := by
    intro he
    have hz := Nat.mod_eq_zero_of_dvd (he ▸ hpm)
    omega
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let w := padicValNat p m
  have hw : 0 < w := one_le_padicValNat_of_dvd (by omega) hpm
  refine ⟨colourAt p w, ?_⟩
  intro a b c d ha hb hc hd hab hac had he
  have hcd := hac.symm.trans had
  have hlevel : (colourAt p w (a + b)).1 = (colourAt p w (c + d)).1 :=
    (level_sum hpodd ha hb hab).trans
      ((congrArg Prod.fst hac).trans (level_sum hpodd hc hd hcd).symm)
  rw [← mul_add, ← mul_add] at he
  have hv := congrArg (padicValNat p) he
  rw [padicValNat.mul (by omega) (by omega), padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd hpn, zero_add] at hv
  change w + padicValNat p (a + b) = padicValNat p (c + d) at hv
  have hval := congrArg Fin.val hlevel
  change (padicValNat p (a + b) / w) % 2 = (padicValNat p (c + d) / w) % 2 at hval
  rw [← hv, add_comm w, Nat.add_div_right _ hw] at hval
  omega

theorem OMA.solution : type_of% @OMA.S_mo_384666.main := by
  intro m n hm hn hcop
  by_cases hmOdd : m % 2 = 1
  · exact colour_odd_left hm hn hcop hmOdd
  · have hnOdd : n % 2 = 1 := by
      by_contra! hne
      have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have hn2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have hg : 2 ∣ m.gcd n := Nat.dvd_gcd hm2 hn2
      have hc : m.gcd n = 1 := hcop
      rw [hc] at hg
      omega
    obtain ⟨colour, hcolour⟩ := colour_odd_left hn hm hcop.symm hnOdd
    refine ⟨colour, ?_⟩
    intro a b c d ha hb hc hd hab hac had he
    exact hcolour c d a b hc hd ha hb (hac.symm.trans had) hac.symm
      (hac.symm.trans hab) he.symm

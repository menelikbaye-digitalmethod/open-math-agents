import OMAStatements.S_mo_453373
import Mathlib

open OMA.S_mo_453373

namespace ModularCarries

lemma residue_cast (a p n : ℕ) : (powerResidue a p n : ZMod p) = (a : ZMod p)^n := by
  simp [powerResidue, ZMod.natCast_mod]

lemma residue_val (a p n : ℕ) [NeZero p] :
    ((a : ZMod p)^n).val = powerResidue a p n := by
  rw [← residue_cast, ZMod.val_natCast]
  exact Nat.mod_mod _ _

lemma shift (a p n r : ℕ) [NeZero p] :
    powerResidue a p (n+r) = (powerResidue a p r * powerResidue a p n) % p := by
  rw [← residue_val a p (n+r), ← ZMod.val_natCast p (powerResidue a p r * powerResidue a p n)]
  simp only [Nat.cast_mul, residue_cast, pow_add, mul_comm]

lemma reduce (a p n : ℕ) [NeZero p] :
    powerResidue a p (n % orderOf (a : ZMod p)) = powerResidue a p n := by
  rw [← residue_val, pow_mod_orderOf, residue_val]

lemma carry_iff (a p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a % p ≠ 0) :
    isPeriod a p q r ↔ carryCondition a p q r := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hq1 : 1 % q = 1 := Nat.mod_eq_of_lt hq.one_lt
  have hp1 : powerResidue a p 0 = 1 := by simp [powerResidue, Nat.mod_eq_of_lt hp.one_lt]
  have hpc : (p : ZMod q) ≠ 0 := by
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp h)).symm
  let b := powerResidue a p r
  have test (hb : b % q = 1) (j : ℕ) :
      powerResidue a p (j+r) % q = powerResidue a p j % q ↔
        q ∣ (b * powerResidue a p j) / p := by
    have hb' : (b : ZMod q) = 1 := by rw [← ZMod.natCast_mod b q, hb]; simp
    have eq' : (powerResidue a p (j+r) : ZMod q) +
        (p : ZMod q) * (((b * powerResidue a p j) / p : ℕ) : ZMod q) =
        (b : ZMod q) * (powerResidue a p j : ZMod q) := by
      rw [shift a p j r]
      change ((b * powerResidue a p j % p : ℕ) : ZMod q) + _ = _
      simpa only [Nat.cast_add, Nat.cast_mul] using
        congrArg (fun x : ℕ => (x : ZMod q)) (Nat.mod_add_div (b * powerResidue a p j) p)
    rw [hb', one_mul] at eq'
    rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      exact (mul_eq_zero.mp (by linear_combination eq' - h)).resolve_left hpc
    · intro h
      simpa [h] using eq'
  constructor
  · intro h
    have hb : b % q = 1 := by simpa [b, hp1, hq1] using h 0
    exact ⟨hb, fun j _ => (test hb j).mp (h j)⟩
  · rintro ⟨hb, hc⟩ n
    apply (test hb n).mpr
    have ha' : (a : ZMod p) ≠ 0 := by
      intro h
      exact ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h))
    rw [← reduce a p n]
    have hpos : 0 < orderOf (a : ZMod p) := by
      simpa only [← orderOf_units, Units.val_mk0] using orderOf_pos (Units.mk0 (a : ZMod p) ha')
    exact hc _ (Nat.mod_lt _ hpos)

end ModularCarries

theorem OMA.solution : type_of% @OMA.S_mo_453373.main := by
  open ModularCarries in
  constructor
  · intro a p q hp hq hpq ha
    letI : Fact p.Prime := ⟨hp⟩
    letI : Fact (1 < p) := ⟨hp.one_lt⟩
    have hcarry := carry_iff a p q
    refine ⟨fun r => hcarry r hp hq hpq ha, ?_⟩
    intro orbit r
    let b := powerResidue a p r
    have ha' : (a : ZMod p) ≠ 0 := by
      intro h
      exact ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h))
    have hb0 : 0 < b := by
      rw [show b = ((a : ZMod p)^r).val from (residue_val a p r).symm]
      exact Nat.pos_of_ne_zero (by simpa using pow_ne_zero r ha')
    have hbp : b < p := Nat.mod_lt _ hp.pos
    have hpos : 0 < orderOf (a : ZMod p) := by
      simpa only [← orderOf_units, Units.val_mk0] using orderOf_pos (Units.mk0 (a : ZMod p) ha')
    constructor
    · intro hr
      obtain ⟨hb, hc⟩ := (hcarry r hp hq hpq ha).mp hr
      have hp2 := hp.one_lt
      have hone : b = 1 := by
        by_contra h
        have hb2 : 1 < b := by omega
        let x := (p-1)/b+1
        have hx : x < p := by
          have hd := Nat.div_lt_self (show 0 < p-1 by omega) hb2
          dsimp [x]
          omega
        obtain ⟨j, hj⟩ := orbit x (Nat.succ_pos _) hx
        have hc' := hc (j % orderOf (a : ZMod p)) (Nat.mod_lt _ hpos)
        rw [reduce, hj] at hc'
        have low : p ≤ b*x := by
          have hlt := (Nat.div_lt_iff_lt_mul hb0).mp (show (p-1)/b < x by dsimp [x]; omega)
          rw [Nat.mul_comm] at hlt
          omega
        have high : b*x < 2*p := by
          have hd := Nat.div_mul_le_self (p-1) b
          dsimp [x]
          rw [Nat.mul_add, Nat.mul_comm b ((p-1)/b), mul_one]
          omega
        have he : (b*x)/p = 1 := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))
          · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using low)
        exact hq.not_dvd_one (he ▸ hc')
      apply orderOf_dvd_iff_pow_eq_one.mpr
      rw [← residue_cast]
      change (b : ZMod p) = 1
      simp [hone]
    · intro hd
      have hb : b = 1 := by
        rw [show b = ((a : ZMod p)^r).val from (residue_val a p r).symm,
          orderOf_dvd_iff_pow_eq_one.mp hd, ZMod.val_one]
      apply (hcarry r hp hq hpq ha).mpr
      change b % q = 1 ∧ ∀ j < orderOf (a : ZMod p), q ∣ (b * powerResidue a p j) / p
      refine ⟨by rw [hb]; exact Nat.mod_eq_of_lt hq.one_lt, ?_⟩
      intro j hj
      rw [hb, one_mul, Nat.div_eq_of_lt (show powerResidue a p j < p from Nat.mod_lt _ hp.pos)]
      exact dvd_zero _
  · have h3 : orderOf (3 : ZMod 13) = 3 := by
      have hd := orderOf_dvd_of_pow_eq_one (by decide : (3 : ZMod 13)^3 = 1)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
      · exact False.elim ((by decide : (3 : ZMod 13) ≠ 1) (orderOf_eq_one_iff.mp h))
      · exact h
    refine ⟨h3, ?_⟩
    intro n
    have aux : ∀ i : Fin 3, powerResidue 3 13 i.val % 2 = 1 := by decide
    have hodd (i : ℕ) : powerResidue 3 13 i % 2 = 1 := by
      have hr := reduce 3 13 i
      have hcast : (↑(3 : ℕ) : ZMod 13) = 3 := by norm_num
      rw [hcast, h3] at hr
      rw [← hr]
      exact aux ⟨i%3, Nat.mod_lt _ (by decide)⟩
    change powerResidue 3 13 (n+1) % 2 = powerResidue 3 13 n % 2
    rw [hodd (n+1), hodd n]
import OMAReductions.R_oeis_a394410_R1_H2_R1
import Mathlib.Tactic

/-! Prime terms in the parent branch have index one modulo three. Periodic
orbits of consecutive recurrence terms modulo 5, 13 and 29 remove three
infinite index progressions. The periodic orbit modulo 29 rules out one of
the three index classes modulo nine. -/

namespace OMA.R_oeis_a394410_R1_H2_R1_H1_R1

open OMA.S_oeis_a394410

private def orbit {p : ℕ} (t : ZMod p) : ℕ → ZMod p × ZMod p
  | 0 => (1,3)
  | k+1 => let s := orbit t k; (s.2, (s.2^2+s.1^2)*t)

private theorem orbit_spec {p : ℕ} {t : ZMod p} (ht : 2*t=1) (k : ℕ) :
    orbit t k = ((a (k+1) : ZMod p), (a (k+2) : ZMod p)) := by
  induction k with
  | zero => simp [orbit,a]
  | succ k ih =>
    change ((orbit t k).2, ((orbit t k).2^2+(orbit t k).1^2)*t) = (_, _)
    rw [ih]
    apply Prod.ext
    · rfl
    · change ((a (k+2) : ZMod p)^2+(a (k+1) : ZMod p)^2)*t = (a (k+3) : ZMod p)
      have hd := ((OMA.R_oeis_a394410_R1.odd_at_positive_index (k+1)).pow (n:=2)).add_odd ((OMA.R_oeis_a394410_R1.odd_at_positive_index k).pow (n:=2))
      have h : 2*a (k+3) = a (k+2)^2+a (k+1)^2 := by
        change 2*((a (k+2)^2+a (k+1)^2)/2) = _
        rw [Nat.mul_comm, Nat.div_mul_cancel hd.two_dvd]
      have hh := congrArg (fun v : ℕ => (v : ZMod p)) h
      push_cast at hh
      rw [← hh, mul_comm (2 : ZMod p), mul_assoc, ht, mul_one]

private theorem repeat_state {p : ℕ} {t : ZMod p} {b d : ℕ}
    (h : orbit t (b+d) = orbit t b) (m : ℕ) : orbit t (b+d+m) = orbit t (b+m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact congrArg (fun s : ZMod p × ZMod p => (s.2, (s.2^2+s.1^2)*t)) ih

private theorem zero_at {p : ℕ} {t : ZMod p} (ht : 2*t=1) {b d : ℕ}
    (hd : orbit t (b+d) = orbit t b) (hz : (orbit t b).1 = 0) (k : ℕ) :
    p ∣ a (b+d*k+1) := by
  have h : orbit t (b+d*k) = orbit t b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show b + (d*k+d) = b+d+d*k by omega]
      exact (repeat_state hd (d*k)).trans ih
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have e := congrArg Prod.fst (orbit_spec ht (b+d*k))
  exact e.symm.trans ((congrArg Prod.fst h).trans hz)

set_option maxRecDepth 10000 in
theorem factor5 (k : ℕ) : 5 ∣ a (6+4*k+1) :=
  zero_at (t:=3) (by decide) (by decide) (by decide) k

set_option maxRecDepth 10000 in
theorem factor13 (k : ℕ) : 13 ∣ a (13+10*k+1) :=
  zero_at (t:=7) (by decide) (by decide) (by decide) k

set_option maxRecDepth 10000 in
theorem factor29 (k : ℕ) : 29 ∣ a (6+9*k+1) :=
  zero_at (t:=15) (by decide) (by decide) (by decide) k

private theorem large (t : ℕ) : 29 < a (t+5) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 29 < (a (t+5)^2 + a (t+4)^2)/2
    have h : 900 ≤ a (t+5)^2 := Nat.pow_le_pow_left (by omega : 30 ≤ a (t+5)) 2
    omega

/-- Remaining candidates from indices congruent to one modulo nine. -/
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n % 9 = 1 → n % 4 ≠ 3 → n % 10 ≠ 4 →
  (a n).Prime → ∀ j : ℕ, 0 < j → let p := a n; let q := 4*p*j+1
    q.Prime → q^2 ≤ (p^p+1)/(p+1) → ¬ q ∣ p^p+1

/-- Remaining candidates from indices congruent to four modulo nine. -/
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → n % 9 = 4 → n % 4 ≠ 3 → n % 10 ≠ 4 →
  (a n).Prime → ∀ j : ℕ, 0 < j → let p := a n; let q := 4*p*j+1
    q.Prime → q^2 ≤ (p^p+1)/(p+1) → ¬ q ∣ p^p+1

theorem main : H1 → H2 → OMA.R_oeis_a394410_R1_H2_R1.H1 := by
  intro one four n hn hp h8
  have hn3 : n % 3 = 1 := by
    rw [OMA.Oeis394410Residues.mod_eight n (by omega)] at h8
    split_ifs at h8 with h
    · exact h
    · contradiction
  have hlarge : 29 < a n := by
    have h := large (n-5)
    rwa [Nat.sub_add_cancel (by omega : 5 ≤ n)] at h
  have exclude {p : ℕ} (hl : 1 < p) (hu : p ≤ 29) : ¬ p ∣ a n := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hf : n % 4 ≠ 3 := by
    intro h
    have he : n = 6 + 4*((n-7)/4) + 1 := by omega
    exact exclude (by decide : 1 < 5) (by decide) (he ▸ factor5 ((n-7)/4))
  have ht : n % 10 ≠ 4 := by
    intro h
    have he : n = 13 + 10*((n-14)/10) + 1 := by omega
    exact exclude (by decide : 1 < 13) (by decide) (he ▸ factor13 ((n-14)/10))
  have hs : n % 9 ≠ 7 := by
    intro h
    have he : n = 6 + 9*((n-7)/9) + 1 := by omega
    exact exclude (by decide : 1 < 29) (by decide) (he ▸ factor29 ((n-7)/9))
  rcases show n % 9 = 1 ∨ n % 9 = 4 by omega with h | h
  · exact one n hn h hf ht hp
  · exact four n hn h hf ht hp

end OMA.R_oeis_a394410_R1_H2_R1_H1_R1

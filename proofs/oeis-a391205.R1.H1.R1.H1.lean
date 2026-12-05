import OMAReductions.R_oeis_a391205_R1_H1_R1
import Mathlib

namespace SevenBlock
open OMA.R_oeis_a391205_R1

private def noSeven (c : ℕ) : Prop := c % 10 ≠ 7 ∧ c / 10 % 10 ≠ 7

private instance (c : ℕ) : Decidable (noSeven c) := by unfold noSeven; infer_instance

private def residues : Finset ℕ := {2, 4, 28, 32, 65, 66}

private theorem classify : ∀ u : Fin 100, u.val % 10 ≠ 0 →
    (∀ k : Fin 15, noSeven (k.val * u.val)) → u.val ∈ residues := by
  decide +kernel

private theorem obstruction : ∀ u : Fin 100, u.val ∈ residues →
    ∃ k : Fin 14, ¬ noSeven (k.val.choose 2 * u.val^2) ∨
      ¬ noSeven (k.val.choose 3 * u.val^3) := by
  decide +kernel

private theorem truncated_binomial (B t k : ℕ) :
    ∃ A : ℕ, (1+B*t)^k = 1+B*(k*t)+B^2*(k.choose 2*t^2)+
      B^3*(k.choose 3*t^3)+B^4*A := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨A*(1+B*t)+k.choose 3*t^4, ?_⟩
    rw [pow_succ, hA, Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 2,
      Nat.choose_one_right]
    ring

private theorem block {B L C U D : ℕ} (hB : 0 < B) (hL : L < B)
    (hD : 100 ∣ D) :
    (L+B*(C+D*U))/B%100 = C%100 := by
  rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hL, zero_add, Nat.add_mod]
  simp [Nat.mod_eq_zero_of_dvd (hD.trans (dvd_mul_right D U))]

private theorem noSeven_of_mod100 {a b : ℕ} (h : a % 100 = b % 100)
    (ha : noSeven a) : noSeven b := by
  rcases ha with ⟨ha0,ha1⟩
  exact ⟨by omega, by omega⟩

private theorem read_digits (j v : ℕ) (h : 7 ∉ Nat.digits 10 v) :
    noSeven (v / 10^j) := by
  refine ⟨fun h0 => h (mem7 j v h0), fun h1 => h (mem7 (j+1) v ?_)⟩
  simpa [pow_succ, Nat.div_div_eq_div_mul] using h1

private theorem mul_mod100 (t k : ℕ) :
    k*t%100 = k*(t%100)%100 := by
  simp only [Nat.mul_mod, Nat.mod_mod]

private theorem power_mod100 (t k r : ℕ) :
    k*t^r%100 = k*(t%100)^r%100 := by
  rw [Nat.mul_mod, Nat.pow_mod t r 100, ← Nat.mul_mod]

theorem bound (t j : ℕ) (hj : 2 ≤ j) (ht : t % 10 ≠ 0)
    (h : ∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    t % 100 ∈ residues ∧ 10^j ≤ 78*t^2 := by
  let B := 10^j
  have hB100 : 100 ∣ B := pow_dvd_pow 10 hj
  have hB : 1 < B := by
    have h' : 100 ≤ B := Nat.le_of_dvd (by positivity : 0 < B) hB100
    omega
  let u : Fin 100 := ⟨t%100, Nat.mod_lt _ (by decide)⟩
  have hu : u.val ∈ residues := by
    apply classify
    · change t % 100 % 10 ≠ 0
      omega
    · intro k
      obtain ⟨A,hA⟩ := truncated_binomial B t k.val
      have he : (1+B*t)^k.val =
          1+B*(k.val*t+B*(k.val.choose 2*t^2+B*(k.val.choose 3*t^3+B*A))) := by
        rw [hA]
        ring
      have hk15 : k.val < 15 := k.isLt
      apply noSeven_of_mod100 ?_ (read_digits j _ (h k.val (by omega)))
      change (1+B*t)^k.val/B%100 = k.val*(t%100)%100
      rw [he, block (by omega : 0 < B) hB hB100, mul_mod100]
  refine ⟨hu, ?_⟩
  by_contra! hgap
  obtain ⟨k,hk⟩ := obstruction u hu
  have hk13 : k.val ≤ 13 := by omega
  have ht1 : 1 ≤ t := by omega
  have hsmall1 : k.val*t < B := by
    refine lt_of_le_of_lt ?_ hgap
    have ha := Nat.mul_le_mul_right t hk13
    have hb := Nat.mul_le_mul_right t ht1
    nlinarith only [ha, hb, show 0 ≤ t by omega]
  have hsmall2 : k.val.choose 2*t^2 < B := by
    have hchoose : k.val.choose 2 ≤ 78 := by
      exact (Nat.choose_le_choose 2 hk13).trans (by decide)
    exact (Nat.mul_le_mul_right _ hchoose).trans_lt hgap
  have hB2 : 1+B*(k.val*t) < B^2 := calc
    _ < B+B*(k.val*t) := Nat.add_lt_add_right hB _
    _ = B*(k.val*t+1) := by ring
    _ ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  have hB3 : 1+B*(k.val*t)+B^2*(k.val.choose 2*t^2) < B^3 := calc
    _ < B^2+B^2*(k.val.choose 2*t^2) := Nat.add_lt_add_right hB2 _
    _ = B^2*(k.val.choose 2*t^2+1) := by ring
    _ ≤ B^3 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨A,hA⟩ := truncated_binomial B t k.val
  have h2 : noSeven (k.val.choose 2*u.val^2) := by
    apply noSeven_of_mod100 _ (read_digits (j*2) _ (h k.val (by omega)))
    change (1+B*t)^k.val/10^(j*2)%100 = k.val.choose 2*(t%100)^2%100
    rw [pow_mul]
    change (1+B*t)^k.val/B^2%100 = _
    have he : (1+B*t)^k.val = (1+B*(k.val*t))+
        B^2*(k.val.choose 2*t^2+B*(k.val.choose 3*t^3+B*A)) := by
      rw [hA]
      ring
    rw [he, block (pow_pos (by omega : 0 < B) 2) hB2 hB100, power_mod100]
  have h3 : noSeven (k.val.choose 3*u.val^3) := by
    apply noSeven_of_mod100 _ (read_digits (j*3) _ (h k.val (by omega)))
    change (1+B*t)^k.val/10^(j*3)%100 = k.val.choose 3*(t%100)^3%100
    rw [pow_mul]
    change (1+B*t)^k.val/B^3%100 = _
    have he : (1+B*t)^k.val = (1+B*(k.val*t)+B^2*(k.val.choose 2*t^2))+
        B^3*(k.val.choose 3*t^3+B*A) := by
      rw [hA]
      ring
    rw [he, block (pow_pos (by omega : 0 < B) 3) hB3 hB100, power_mod100]
  exact hk.elim (fun h => h h2) (fun h => h h3)

end SevenBlock

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R1.H1 := SevenBlock.bound

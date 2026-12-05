import OMAReductions.R_oeis_a000079_R1_H4_R1_H2_R1
import Mathlib

open OMA.S_oeis_a000079 OMA.R_oeis_a000079_R1

namespace OMA.HailstoneLiftsH4

-- Track the iterate as a * q + b for an arbitrary quotient q.
def descends (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    if a ≤ 65536 ∧ b < r then true
    else if a % 2 = 0 then
      if b % 2 = 0 then descends r fuel (a / 2) (b / 2)
      else descends r fuel (3 * a) (3 * b + 1)
    else false

lemma descends_sound (r q fuel a b : ℕ) (h : descends r fuel a b = true) :
    ∃ k : ℕ, hailstoneStep^[k] (a * q + b) < 65536 * q + r := by
  induction fuel generalizing a b with
  | zero => simp [descends] at h
  | succ fuel ih =>
    simp only [descends] at h
    split at h
    · rename_i hd
      exact ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hd.1) hd.2⟩
    split at h
    · rename_i ha
      have he : 2 * (a / 2) = a := by omega
      have hq : 2 * (a / 2 * q) = a * q := by rw [← Nat.mul_assoc, he]
      split at h
      · rename_i hb
        obtain ⟨k, hk⟩ := ih _ _ h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply,
          s_val (a * q + b) (a / 2 * q + b / 2) (Or.inl (by omega))]
        exact hk
      · rename_i hb
        obtain ⟨k, hk⟩ := ih _ _ h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply,
          s_val (a * q + b) (3 * a * q + (3 * b + 1)) (Or.inr ⟨by omega, by ring⟩)]
        exact hk
    · contradiction

lemma residue_check {rs : List ℕ} {r : ℕ} (hr : r ∈ rs)
    (hc : rs.all (fun x => descends x 36 65536 x) = true) :
    descends r 36 65536 r = true :=
  List.all_eq_true.mp hc r hr

end OMA.HailstoneLiftsH4

theorem OMA.solution : OMA.R_oeis_a000079_R1_H4_R1_H2_R1.H1 := by
  intro n _ _ hr
  have hc := HailstoneLiftsH4.residue_check hr (by decide +kernel)
  have hd := HailstoneLiftsH4.descends_sound _ (n / 65536) _ _ _ hc
  have hn : 65536 * (n / 65536) + n % 65536 = n := Nat.div_add_mod n 65536
  simpa only [hn] using hd

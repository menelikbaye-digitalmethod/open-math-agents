import OMAReductions.R_oeis_a281312_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic

namespace FermatMersenne

/-- The residue of two after squaring it t times modulo m. -/
def squareResidue (m : ℕ) : ℕ → ℕ
  | 0 => 2 % m
  | t + 1 => (squareResidue m t)^2 % m

lemma squareResidue_correct (m t : ℕ) :
    squareResidue m t ≡ 2^(2^t) [MOD m] := by
  induction t with
  | zero => simpa [squareResidue] using Nat.mod_modEq 2 m
  | succ t ih =>
    rw [pow_succ (2 : ℕ) t, pow_mul]
    exact (Nat.mod_modEq _ _).trans (ih.pow 2)

def passesFermat (t : ℕ) : Bool :=
  let q := 2^t + 3
  (squareResidue q t * 4) % q == 1

lemma passesFermat_of_prime (t : ℕ) (hp : (2^t+3).Prime) : passesFermat t = true := by
  let q := 2^t + 3
  have hq : 2 < q := Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 _)
  have hc : Nat.Coprime 2 q := (Nat.coprime_of_lt_prime (by decide) hq hp).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  have e : q - 1 = 2^t + 2 := rfl
  change 2^(q-1) ≡ 1 [MOD q] at hf
  rw [e, pow_add] at hf
  have h := ((squareResidue_correct q t).mul_right 4).trans hf
  change (squareResidue q t * 4) % q = 1 % q at h
  simpa [passesFermat, q, Nat.mod_eq_of_lt (show 1 < q by omega)] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma fermat_survivors :
    ((List.range 1024).filter fun t => decide (5 ≤ t) && passesFermat t) =
      [6, 7, 12, 15, 16, 18, 28, 30, 55, 67, 84, 228, 390, 784] := by
  decide +kernel

lemma fermat_factor {t : ℕ} (d : ℕ)
    (cert : 1 < d ∧ Nat.log 2 d < 2^t ∧ (squareResidue d t + 1) % d = 0) :
    ¬ (2^(2^t)+1).Prime := by
  obtain ⟨hd, hsize, hr⟩ := cert
  have h := (squareResidue_correct d t).symm.add_right 1
  have dvd := Nat.dvd_of_mod_eq_zero (Eq.trans h hr)
  have lt := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hsize
  exact Nat.not_prime_of_dvd_of_lt dvd hd (Nat.lt_succ_of_lt lt)

end FermatMersenne

open FermatMersenne

theorem OMA.solution : OMA.R_oeis_a281312_R1_H1_R1.H1 := by
  intro t ht bound ⟨hF, hM⟩
  have hp := exponent_prime (q := 2^t+3) (Nat.le_add_left_of_le (by decide : 2 ≤ 3)) hM
  have mem : t ∈ (List.range 1024).filter (fun k => decide (5 ≤ k) && passesFermat k) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr bound, by simp [ht, passesFermat_of_prime t hp]⟩
  rw [fermat_survivors] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (fermat_factor 274177 (by decide +kernel) hF)
  · exact False.elim (safe_composite (by decide) (by decide) hM (by norm_num))
  · exact False.elim (fermat_factor 114689 (by decide +kernel) hF)
  · exact False.elim (safe_composite (by decide) (by decide) hM (by norm_num))
  · exact False.elim (fermat_factor 825753601 (by decide +kernel) hF)
  · exact False.elim (fermat_factor 13631489 (by decide +kernel) hF)
  · exact False.elim (fermat_factor 1766730974551267606529 (by decide +kernel) hF)
  · exact False.elim (fermat_factor 640126220763137 (by decide +kernel) hF)
  · exact False.elim (fermat_factor (29*2^57+1) (by decide +kernel) hF)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact False.elim (fermat_factor (58*2^230+1) (by decide +kernel) hF)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

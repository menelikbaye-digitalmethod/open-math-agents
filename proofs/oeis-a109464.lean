import OMAStatements.S_oeis_a109464

/-! Consecutive Harshad intervals with Harshad concatenations.
Sources: https://oeis.org/A109464 and https://oeis.org/A112131. -/

namespace HarshadIntervals

open OMA.S_oeis_a109464

def scale (t : ℕ) : ℕ := 10 ^ (6 * (t + 1))

lemma scale_mod (t : ℕ) : scale t ≡ 1000000 [MOD 8190] := by
  induction t with
  | zero => decide
  | succ t ih =>
    have next : scale (t + 1) = scale t * 1000000 := by
      unfold scale
      rw [show 6 * (t + 1 + 1) = 6 * (t + 1) + 6 by omega, pow_add,
        show (10 : ℕ)^6 = 1000000 by decide]
    exact next ▸ (ih.mul_right 1000000).trans (by decide)

lemma suffix_sum (t d : ℕ) (hlen : (Nat.digits 10 d).length = 3) :
    (Nat.digits 10 (scale t + d)).sum = (Nat.digits 10 d).sum + 1 := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (m := 1) (n := d)
    (k := 6*t + 3) (by decide) (by decide)
  rw [hlen, show 3 + (6*t + 3) = 6 * (t+1) by omega, mul_one, add_comm d] at h
  unfold scale
  rw [← h, List.sum_append, List.sum_append]
  simp

lemma sum_concat (u v : ℕ) : (Nat.digits 10 (concat10 u v)).sum =
    (Nat.digits 10 u).sum + (Nat.digits 10 v).sum := by
  unfold concat10
  rw [add_comm, mul_comm u, ← Nat.digits_append_digits (by decide : 0 < 10), List.sum_append,
    add_comm]

lemma even_concat (u v : ℕ) (hv : 0 < v) (he : 2 ∣ v) : 2 ∣ concat10 u v := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne' : (Nat.digits 10 v).length ≠ 0)
  unfold concat10
  rw [hk, pow_succ]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _) _) he

lemma harshad_of_sum_eighteen {v : ℕ} (hv : 0 < v) (he : 2 ∣ v)
    (hs : (Nat.digits 10 v).sum = 18) : IsHarshad v := by
  have h9 := (Nat.nine_dvd_iff v).mpr (hs ▸ (by decide : 9 ∣ 18))
  exact ⟨hv, hs ▸ (by omega : 18 ∣ v)⟩

lemma family (t : ℕ) :
    let x := scale t + 129
    IsHarshad x ∧ IsHarshad (x+1) ∧ ¬ IsHarshad (x+2) ∧ IsHarshad (x+3) ∧
      IsHarshad (concat10 x (x+1)) ∧ IsHarshad (concat10 (concat10 (x+1) (x+2)) (x+3)) := by
  let q := scale t
  change IsHarshad (q+129) ∧ IsHarshad (q+130) ∧ ¬ IsHarshad (q+131) ∧
    IsHarshad (q+132) ∧ IsHarshad (concat10 (q+129) (q+130)) ∧
    IsHarshad (concat10 (concat10 (q+130) (q+131)) (q+132))
  have sums (d s : ℕ) (hlen : (Nat.digits 10 d).length = 3)
      (hs : (Nat.digits 10 d).sum + 1 = s) : (Nat.digits 10 (q+d)).sum = s :=
    (suffix_sum t d hlen).trans hs
  have s129 := sums 129 13 (by decide) (by decide)
  have s130 := sums 130 5 (by decide) (by decide)
  have s131 := sums 131 6 (by decide) (by decide)
  have s132 := sums 132 7 (by decide) (by decide)
  have hm : q % 8190 = 820 := scale_mod t
  refine ⟨⟨by omega, s129 ▸ (by omega : 13 ∣ q+129)⟩,
    ⟨by omega, s130 ▸ (by omega : 5 ∣ q+130)⟩, ?_,
    ⟨by omega, s132 ▸ (by omega : 7 ∣ q+132)⟩, ?_, ?_⟩
  · rintro ⟨_, h⟩
    rw [s131] at h
    omega
  · apply harshad_of_sum_eighteen (by unfold concat10; omega) (even_concat _ _ (by omega) (by omega))
    rw [sum_concat, s129, s130]
  · apply harshad_of_sum_eighteen (by unfold concat10; omega) (even_concat _ _ (by omega) (by omega))
    rw [sum_concat, sum_concat, s130, s131, s132]

lemma rank_witness (x : ℕ) (hx : IsHarshad x) (h1 : IsHarshad (x+1))
    (h2 : ¬ IsHarshad (x+2)) (h3 : IsHarshad (x+3))
    (hfirst : IsHarshad (concat10 x (x+1)))
    (hsecond : IsHarshad (concat10 (concat10 (x+1) (x+2)) (x+3))) :
    ∃ i : ℕ, nthHarshad i = x ∧ 1 ≤ i ∧ IsHarshad (a112131 i) ∧ IsHarshad (a112131 (i+1)) := by
  classical
  let r := Nat.count IsHarshad x
  have c1 : Nat.count IsHarshad (x+1) = r+1 := Nat.count_succ_eq_succ_count hx
  have c2 : Nat.count IsHarshad (x+2) = r+2 := by rw [Nat.count_succ_eq_succ_count h1, c1]
  have c3 : Nat.count IsHarshad (x+3) = r+2 := by rw [Nat.count_succ_eq_count h2, c2]
  have v0 : nthHarshad (r+1) = x := Nat.nth_count hx
  have v1 : nthHarshad (r+2) = x+1 := by simpa [nthHarshad, c1] using Nat.nth_count h1
  have v2 : nthHarshad (r+3) = x+3 := by simpa [nthHarshad, c3] using Nat.nth_count h3
  refine ⟨r+1, v0, by omega, ?_, ?_⟩
  · simpa [a112131, concatRange, v0, v1, show x+1+1-x=2 by omega, List.range'_succ, concat10] using hfirst
  · simpa [a112131, concatRange, v1, v2, show x+3+1-(x+1)=3 by omega, List.range'_succ, concat10] using hsecond

end HarshadIntervals

open HarshadIntervals OMA.S_oeis_a109464 in
theorem OMA.solution : type_of% @OMA.S_oeis_a109464.main := by
  have witnesses (t : ℕ) := by
    obtain ⟨h0, h1, h2, h3, first, second⟩ := family t
    exact rank_witness _ h0 h1 h2 h3 first second
  choose i hi hm using witnesses
  apply Set.infinite_of_injective_forall_mem (f := i) _ hm
  intro a b he
  have eq := (hi a).symm.trans ((congrArg nthHarshad he).trans (hi b))
  have hp : scale a = scale b := Nat.add_right_cancel eq
  have heq := (pow_right_strictMono₀ (by decide : 1 < (10 : ℕ))).injective hp
  omega

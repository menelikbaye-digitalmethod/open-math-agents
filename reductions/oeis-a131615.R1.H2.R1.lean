import OMAReductions.R_oeis_a131615_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace OMA.R_oeis_a131615_R1_H2_R1

open Nat

private theorem digit_lift_linear {M m : ℕ} (h : M ∣ m*m) (t : ℕ) :
    (1+m)^t ≡ 1+m*t [MOD M] := by
  have hz : m*m ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr h
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    calc
      (1+m)^(t+1) ≡ (1+m*t)*(1+m) [MOD M] := by
        rw [pow_succ]
        exact ih.mul_right _
      _ = (1+m*(t+1)) + (m*m)*t := by ring
      _ ≡ 1+m*(t+1) [MOD M] := by simpa using (hz.mul_right t).add_left (1+m*(t+1))

private theorem pow_three_exact_lift (j : ℕ) :
    3^(500*10^j) ≡ 1 + 10^(j+4) [MOD 10^(j+5)] := by
  induction j with
  | zero =>
    change 3^500 % 100000 = 10001 % 100000
    decide +kernel
  | succ j ih =>
    let m := 10^(j+4)
    let q := 3^(500*10^j) / (10*m)
    have hm : 100 ∣ m := by
      dsimp [m]
      rw [show j+4 = 2+(j+2) by omega, pow_add]
      exact dvd_mul_right 100 _
    have hm0 : 0 < m := by dsimp [m]; positivity
    have hlt : 1+m < 10*m := by omega
    have hpow : 3^(500*10^j) = 1 + m * (1+10*q) := by
      have hmod : 3^(500*10^j) % (10*m) = (1+m) % (10*m) := by
        simpa [m, pow_succ', Nat.ModEq] using ih
      rw [Nat.mod_eq_of_lt hlt] at hmod
      have h := Nat.mod_add_div (3^(500*10^j)) (10*m)
      rw [hmod] at h
      calc
        _ = (1+m) + (10*m)*q := h.symm
        _ = _ := by ring
    have hd : 100*m ∣ (m*(1+10*q))*(m*(1+10*q)) := by
      obtain ⟨w, hw⟩ := hm
      refine ⟨w*(1+10*q)^2, ?_⟩
      calc
        _ = m*m*(1+10*q)^2 := by ring
        _ = _ := by nth_rw 1 [hw]; ring
    have he : 3^(500*10^(j+1)) = (3^(500*10^j))^10 := by
      rw [pow_succ, ← mul_assoc, pow_mul]
    rw [show 10^(j+1+4) = 10*m by dsimp [m]; rw [show j+1+4 = (j+4)+1 by omega, pow_succ'],
      show 10^(j+1+5) = 100*m by dsimp [m]; rw [show j+1+5 = j+4+2 by omega, pow_add]; ring]
    rw [he, hpow]
    refine (digit_lift_linear hd 10).trans ?_
    have hzero : (100*m)*q ≡ 0 [MOD 100*m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    convert hzero.add_left (1+10*m) using 1 <;> ring


private theorem pow_three_next_digit (j r t : ℕ) :
    3^(r + (500*10^j)*t) / 10^(j+4) % 10 =
      (3^r / 10^(j+4) + (3^r)*t) % 10 := by
  let m := 10^(j+4)
  have hm : 10 ∣ m := by
    dsimp [m]
    rw [show j+4 = (j+3)+1 by omega, pow_succ]
    exact dvd_mul_left 10 _
  have hm0 : 0 < m := by dsimp [m]; positivity
  have hsq : 10*m ∣ m*m := by
    obtain ⟨w, hw⟩ := hm
    exact ⟨w, by nth_rw 2 [hw]; ring⟩
  have hbase : 3^(500*10^j) ≡ 1+m [MOD 10*m] := by
    simpa [m,pow_succ'] using pow_three_exact_lift j
  have h := ((hbase.pow t).trans (digit_lift_linear hsq t)).mul_left (3^r)
  rw [← pow_mul, ← pow_add, mul_add, mul_one, ← mul_assoc, mul_comm (3^r) m,
    mul_assoc] at h
  have hdigits (x : ℕ) : x % (10*m) / m = x / m % 10 := Nat.mod_mul_left_div_self _ _ _
  change 3^(r + (500*10^j)*t) / m % 10 =
      (3^r / m + (3^r)*t) % 10
  calc
    _ = (3^(r+(500*10^j)*t) % (10*m)) / m := (hdigits _).symm
    _ = ( (3^r + m*(3^r*t)) % (10*m)) / m := by
      congr 1
      simpa only [Nat.ModEq, mul_assoc] using h
    _ = _ := by rw [hdigits, Nat.mul_comm m, Nat.add_mul_div_right _ _ hm0]


private theorem pow_three_digit_ten_lifts (j r : ℕ) :
    ∀ d : Fin 10, ∃! t : Fin 10,
      3^(r + (500*10^j)*t.val) / 10^(j+4) % 10 = d.val := by
  let f : Fin 10 → Fin 10 := fun t =>
    ⟨3^(r + (500*10^j)*t.val) / 10^(j+4) % 10, Nat.mod_lt _ (by decide)⟩
  have hfi : Function.Injective f := by
    intro a b hab
    have h : (3^r / 10^(j+4) + (3^r)*a.val) ≡
        (3^r / 10^(j+4) + (3^r)*b.val) [MOD 10] := by
      simpa only [f, Nat.ModEq, pow_three_next_digit] using congrArg Fin.val hab
    have hc : Nat.Coprime 10 (3^r) := (by decide : Nat.Coprime 10 3).pow_right r
    have hc' := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' _ h)
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hc'
  intro d
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp hfi) d
  refine ⟨t, congrArg Fin.val ht, fun s hs => hfi ?_⟩
  exact (Fin.ext hs).trans ht.symm


private theorem pow_three_lift_preserves_suffix (j r t i : ℕ) (hi : i < j+4) :
    3^(r + (500*10^j)*t) / 10^i % 10 = 3^r / 10^i % 10 := by
  have hm : (10^(i+1) : ℕ) ∣ 10^(j+4) := pow_dvd_pow _ (by omega)
  have hm' : (10^(j+4) : ℕ) ∣ 10^(j+5) := pow_dvd_pow _ (by omega)
  have hbase := (pow_three_exact_lift j).of_dvd hm'
  have hz : 10^(j+4) ≡ 0 [MOD 10^(j+4)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hbase' : 3^(500*10^j) ≡ 1 [MOD 10^(j+4)] :=
    hbase.trans (by simpa using hz.add_left 1)
  have h := ((hbase'.pow t).mul_left (3^r)).of_dvd hm
  rw [← pow_mul, ← pow_add, one_pow, mul_one] at h
  simp only [pow_succ', Nat.ModEq] at h
  have h' := congrArg (fun v : ℕ => v / 10^i) h
  simpa only [Nat.mod_mul_left_div_self] using h'

private theorem pow_three_suffix_branching (j r : ℕ)
    (hgood : ∀ i < j+4, 3^r / 10^i % 10 ≠ 7) :
    ((Finset.univ : Finset (Fin 10)).filter (fun t =>
      ∀ i : Fin (j+5), 3^(r+(500*10^j)*t.val) / 10^i.val % 10 ≠ 7)).card = 9 := by
  obtain ⟨bad, hbad, huniq⟩ := pow_three_digit_ten_lifts j r (7 : Fin 10)
  change 3^(r+(500*10^j)*bad.val) / 10^(j+4) % 10 = 7 at hbad
  have heq : ((Finset.univ : Finset (Fin 10)).filter (fun t =>
      ∀ i : Fin (j+5), 3^(r+(500*10^j)*t.val) / 10^i.val % 10 ≠ 7)) =
      Finset.univ.erase bad := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro hall ht
      subst t
      exact hall ⟨j+4, by omega⟩ hbad
    · intro ht i
      by_cases hi : i.val < j+4
      · rw [pow_three_lift_preserves_suffix j r t.val i.val hi]
        exact hgood _ hi
      · have hi' : i.val = j+4 := by have := i.isLt; omega
        rw [hi']
        intro heq
        exact ht (huniq t heq)
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide


private def goodSuffix (j k : ℕ) : Prop :=
  ∀ i : Fin (j+4), 3^k / 10^i.val % 10 ≠ 7

private instance (j k : ℕ) : Decidable (goodSuffix j k) := by unfold goodSuffix; infer_instance

private def candidates (j : ℕ) : Finset ℕ :=
  (Finset.range (500*10^j)).filter (goodSuffix j)

private theorem suffix_candidates_step (j : ℕ) :
    (candidates (j+1)).card = 9 * (candidates j).card := by
  let P := 500 * 10^j
  have hP : 0 < P := by dsimp [P]; positivity
  have hperiod : 500*10^(j+1) = P*10 := by dsimp [P]; rw [pow_succ, mul_assoc]
  let child (r : ℕ) : Finset (Fin 10) :=
    Finset.univ.filter (fun t => goodSuffix (j+1) (r+P*t.val))
  have hmem (r : ℕ) (t : Fin 10) (ht : t ∈ child r) :
      goodSuffix (j+1) (r+P*t.val) := (Finset.mem_filter.mp ht).2
  have hbranch (r : ℕ) (hr : r ∈ candidates j) : (child r).card = 9 := by
    have hg : goodSuffix j r := (Finset.mem_filter.mp hr).2
    apply pow_three_suffix_branching j r
    exact fun i hi => hg ⟨i, hi⟩
  have hc : ((candidates j).sigma child).card = (candidates (j+1)).card := by
    apply Finset.card_bij (fun rt _ => rt.1 + P*rt.2.val)
    · intro rt hrt
      rcases Finset.mem_sigma.mp hrt with ⟨hr, ht⟩
      have hrb : rt.1 < P := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have htb : rt.2.val < 10 := rt.2.isLt
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, hmem rt.1 rt.2 ht⟩
      rw [hperiod]
      have ht := Nat.mul_le_mul_left P (show rt.2.val + 1 ≤ 10 by omega)
      rw [Nat.mul_add, mul_one] at ht
      omega
    · intro x hx y hy hxy
      rcases x with ⟨r, t⟩
      rcases y with ⟨s, u⟩
      have hr : r < P := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).1
      have hs : s < P := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).1
      have hrs := congrArg (fun n : ℕ => n % P) hxy
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hrs
      subst s
      have htu : P*t.val = P*u.val := Nat.add_left_cancel hxy
      have htuv : t = u := Fin.ext (Nat.eq_of_mul_eq_mul_left hP htu)
      subst u
      rfl
    · intro k hk
      have hkb := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hg : goodSuffix (j+1) k := (Finset.mem_filter.mp hk).2
      rw [hperiod] at hkb
      let r := k % P
      let t : Fin 10 := ⟨k / P, (Nat.div_lt_iff_lt_mul hP).2 (by simpa [mul_comm] using hkb)⟩
      have he : r + P*t.val = k := Nat.mod_add_div k P
      have hr : goodSuffix j r := by
        intro i
        have hh := hg ⟨i.val, by have := i.isLt; omega⟩
        change 3^k / 10^i.val % 10 ≠ 7 at hh
        rwa [← he, pow_three_lift_preserves_suffix j r t.val i.val i.isLt] at hh
      exact ⟨⟨r,t⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP), hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; exact hg⟩⟩, he⟩
  rw [← hc, Finset.card_sigma]
  calc
    _ = ∑ r ∈ candidates j, 9 := Finset.sum_congr rfl hbranch
    _ = _ := by simp [mul_comm]

private theorem suffix_candidates_count (j : ℕ) : (candidates j).card = 312 * 9^j := by
  induction j with
  | zero => decide +kernel
  | succ j ih => rw [suffix_candidates_step, ih, pow_succ]; ring


/-- An exponent with no digit seven belongs to a residue class whose twelve-digit
suffix can avoid seven. The exact number of candidate classes follows from the
ten-way lift above. -/
private theorem necessary_candidate (k : ℕ) (h : 7 ∉ Nat.digits 10 (3^k)) :
    k % (500*10^8) ∈ candidates 8 := by
  let P := 500*10^8
  have hP : 0 < P := by norm_num [P]
  let r := k % P
  have hr : r < P := Nat.mod_lt _ hP
  have he : r + (500*10^8)*(k/P) = k := Nat.mod_add_div k P
  have hd (i : ℕ) : ∀ x : ℕ, 7 ∉ Nat.digits 10 x → x / 10^i % 10 ≠ 7 := by
    induction i with
    | zero =>
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · simp
      · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at hx
        exact fun hh => hx.1 (by simpa using hh.symm)
    | succ i ih =>
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · simp
      · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at hx
        have hh := ih (x/10) hx.2
        rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hh
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hr, ?_⟩
  intro i
  have hi := hd i.val _ h
  rwa [← he, pow_three_lift_preserves_suffix 8 r (k/P) i.val i.isLt] at hi

private theorem twelve_digit_candidate_count : (candidates 8).card = 13430576952 := by
  rw [suffix_candidates_count]
  decide

/-- Even exponents in the surviving suffix classes. -/
def H1 : Prop := ∀ k : ℕ, 10^9 < k → k % 2 = 0 →
    k % (500*10^8) ∈ candidates 8 → 7 ∈ Nat.digits 10 (3^k)

/-- Odd exponents in the surviving suffix classes. -/
def H2 : Prop := ∀ k : ℕ, 10^9 < k → k % 2 = 1 →
    k % (500*10^8) ∈ candidates 8 → 7 ∈ Nat.digits 10 (3^k)

theorem main : H1 → H2 → OMA.R_oeis_a131615_R1.H2 := by
  intro hE hO k hk
  by_contra h
  have hm := necessary_candidate k h
  by_cases he : k % 2 = 0
  · exact h (hE k hk he hm)
  · exact h (hO k hk (by omega) hm)

end OMA.R_oeis_a131615_R1_H2_R1

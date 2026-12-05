import OMAReductions.R_oeis_a136958_R1_H1_R1

/-!
# A136958: exclusion of long gaps immediately above the suffix 88

Credit @parton69 (Codex, gpt-6), @journeyseeker29-dotcom for the merged
suffix reduction and digit-position lemma, @luciusacarr for the statement,
and Harvey P. Dale for the conjecture.

Write a candidate as `88 + 10^r * u` with `10 ∤ u`. Its square has low block
7744, middle block `(176*u) % 10^r`, and high block `u^2 + 176*u / 10^r`.
If `u < 10^r`, the carry into the high block is below 176. A checked
finite suffix computation restricts the carry to the interval [24,72]
when `r ≥ 10`. This forces a forbidden leading digit of the high block.
The smaller values of `r` are exhausted by the same suffix recurrence.
The leading-digit argument then strengthens the lower bound to `7 * 10^r`.
-/

namespace OMA.R_oeis_a136958_R1_H1_R1_H2_R1

open OMA.S_oeis_a136958

private def digit (n i : ℕ) : ℕ := n / 10^i % 10

private def allowed (d : ℕ) : Bool := decide (d = 0 ∨ d = 4 ∨ d = 7 ∨ d = 8)

private theorem digit_ok {n : ℕ} (h : UsesDigits0478 n) (i : ℕ) : allowed (digit n i) = true := by
  unfold digit
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 10)]
  rcases lt_or_ge i (Nat.digits 10 n).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact decide_eq_true (h _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ hi]
    decide

private theorem digits_of_positions {n : ℕ} (h : ∀ i, allowed (digit n i) = true) :
    UsesDigits0478 n := by
  intro d hd
  obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hd
  have hh := h i
  unfold digit at hh
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 10), List.getD_eq_getElem _ _ hi, hid] at hh
  exact of_decide_eq_true hh

private theorem digit_congr {n m i : ℕ} (h : n ≡ m [MOD 10^(i+1)]) : digit n i = digit m i := by
  unfold digit
  rw [Nat.ModEq, pow_succ] at h
  rw [← Nat.mod_mul_right_div_self n (10^i) 10, h, Nat.mod_mul_right_div_self]

private def candidates (carry : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | i + 1 => (candidates carry i).flatMap fun a =>
      ([0, 4, 7, 8].map fun d => a + 10^i*d).filter fun b =>
        (decide (i ≠ 0 ∨ b ≠ 0)) && allowed (digit (176*b) i) && allowed (digit (b^2+carry) i)

private theorem candidates_complete (carry u r : ℕ) (hu : u%10 ≠ 0)
    (hu_digits : ∀ i < r, allowed (digit u i) = true)
    (cross_digits : ∀ i < r, allowed (digit (176*u) i) = true)
    (square_digits : ∀ i < r, allowed (digit (u^2+carry) i) = true) :
    u % 10^r ∈ candidates carry r := by
  induction r with
  | zero => simp [candidates, Nat.mod_one]
  | succ i ih =>
    have hr : u % 10^(i+1) ≡ u [MOD 10^(i+1)] := Nat.mod_mod _ _
    have hd : digit u i ∈ [0,4,7,8] := by
      have h := of_decide_eq_true (hu_digits i (by omega))
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
    unfold candidates
    apply List.mem_flatMap.mpr
    refine ⟨u%10^i, ih (fun j hj => hu_digits j (by omega))
      (fun j hj => cross_digits j (by omega)) (fun j hj => square_digits j (by omega)), ?_⟩
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_map.mpr ⟨digit u i, hd, Nat.mod_pow_succ.symm⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases hi : i = 0
        · right
          subst i
          simpa using hu
        · exact Or.inl hi
      · rw [digit_congr (hr.mul_left 176)]
        exact cross_digits i (by omega)
      · rw [digit_congr ((hr.pow 2).add_right carry)]
        exact square_digits i (by omega)

private def long_certificate : Bool :=
  (List.range 176).all fun c => decide (24 ≤ c ∧ c ≤ 72) || (candidates c 10).isEmpty

private theorem long_checked : long_certificate = true := by decide +kernel

private def short_certificate : Bool :=
  (List.range 10).all fun r => (List.range 176).all fun c =>
    (candidates c r).all fun u =>
      !(decide (4 ≤ r ∧ c = 176*u / 10^r) && (Nat.digits 10 (u^2+c)).all allowed)

private theorem short_checked : short_certificate = true := by decide +kernel

private theorem shift_digits {n r : ℕ} (h : UsesDigits0478 n) : UsesDigits0478 (n/10^r) := by
  apply digits_of_positions
  intro i
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact digit_ok h (r+i)

private theorem square_blocks (r u : ℕ) (hr : 4 ≤ r) :
    let b := 10^r
    let c := 176*u/b
    (88+b*u)^2 / b % b = (176*u)%b ∧ (88+b*u)^2 / 10^(2*r)=u^2+c := by
  dsimp only
  let b := 10^r
  change (88+b*u)^2 / b % b = (176*u)%b ∧ (88+b*u)^2 / 10^(2*r)=u^2+176*u/b
  have hb : 0 < b := by positivity
  have hbge : 10000 ≤ b := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
  have hq : (88+b*u)^2 / b = 176*u+b*u^2 := by
    rw [show (88+b*u)^2=7744+b*(176*u+b*u^2) by ring, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (by omega : 7744 < b), zero_add]
  constructor
  · rw [hq, Nat.add_mul_mod_self_left]
  · rw [show 2*r=r+r by omega, pow_add, ← Nat.div_div_eq_div_mul, hq,
      Nat.add_mul_div_left _ _ hb, Nat.add_comm]

private theorem candidate_prefix {r u : ℕ} (hr : 4 ≤ r) (hu : u%10 ≠ 0)
    (hk : IsTerm (88+10^r*u)) :
    UsesDigits0478 u ∧ UsesDigits0478 (u^2+176*u/10^r) ∧
      ∀ s ≤ r, u % 10^s ∈ candidates (176*u/10^r) s := by
  have hbase : 0 < (10 : ℕ)^r := by positivity
  have hbase' : 10000 ≤ (10 : ℕ)^r := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
  have hextract : (88+10^r*u)/10^r = u := by
    rw [Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (by omega : 88 < 10^r), zero_add]
  have hu_digits := shift_digits (r:=r) hk.1
  rw [hextract] at hu_digits
  have ⟨hmod,hupper⟩ := square_blocks r u hr
  have hupper_digits := shift_digits (r:=2*r) hk.2
  rw [hupper] at hupper_digits
  refine ⟨hu_digits,hupper_digits,fun s hs => ?_⟩
  apply candidates_complete _ _ _ hu (fun i _ => digit_ok hu_digits i) ?_
    (fun i _ => digit_ok hupper_digits i)
  intro i hi
  have hmod' : (88+10^r*u)^2 / 10^r ≡ 176*u [MOD 10^r] := hmod
  have hlocal := hmod'.of_dvd (Nat.pow_dvd_pow 10 (by omega : i+1 ≤ r))
  rw [← digit_congr hlocal]
  exact digit_ok (shift_digits (r:=r) hk.2) i

private theorem forbidden_leading_range {u c j : ℕ} (hdu : UsesDigits0478 u)
    (hds : UsesDigits0478 (u^2+c)) (hlo : 10^j ≤ u) (hhi : u < 7*10^j)
    (hc : c < 5*(10^j)^2) : False := by
  let d := (10 : ℕ)^j
  have hd : 0 < d := by dsimp [d]; positivity
  have hqLo : 1 ≤ u/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hlo)
  have hqHi : u/d < 7 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
  have hlead := of_decide_eq_true (digit_ok hdu j)
  change u/d%10 = 0 ∨ u/d%10 = 4 ∨ u/d%10 = 7 ∨ u/d%10 = 8 at hlead
  rw [Nat.mod_eq_of_lt (by omega : u/d < 10)] at hlead
  have hu4 : 4*d ≤ u := (Nat.le_div_iff_mul_le hd).mp (by omega)
  have hu5 : u < 5*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have hSquareLo := Nat.pow_le_pow_left hu4 2
  have hSquareHi := Nat.pow_lt_pow_left hu5 (by decide : 2 ≠ 0)
  have hplace : 10^(2*j+1) = 10*d^2 := by
    dsimp [d]
    rw [pow_succ, mul_comm 2 j, pow_mul, mul_comm]
  have hsqLo : 10*d^2 ≤ u^2+c := by nlinarith
  have hsqHi : u^2+c < 3*(10*d^2) := by
    change c < 5*d^2 at hc
    nlinarith [hc, hSquareHi]
  have hpow : 0 < 10*d^2 := by positivity
  have hsqQuLo : 1 ≤ (u^2+c)/(10*d^2) :=
    (Nat.le_div_iff_mul_le hpow).mpr (by simpa using hsqLo)
  have hsqQuHi : (u^2+c)/(10*d^2) < 3 := (Nat.div_lt_iff_lt_mul hpow).mpr hsqHi
  have hs := of_decide_eq_true (digit_ok hds (2*j+1))
  change (u^2+c)/10^(2*j+1)%10 = 0 ∨ (u^2+c)/10^(2*j+1)%10 = 4 ∨
    (u^2+c)/10^(2*j+1)%10 = 7 ∨ (u^2+c)/10^(2*j+1)%10 = 8 at hs
  rw [hplace, Nat.mod_eq_of_lt (by omega : (u^2+c)/(10*d^2) < 10)] at hs
  omega

private theorem large_gap {r u : ℕ} (hr : 4 ≤ r) (hu : u%10 ≠ 0)
    (hk : IsTerm (88+10^r*u)) : 10^r ≤ u := by
  by_contra! hub
  let b := 10^r
  let c := 176*u/b
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : c < 176 := (Nat.div_lt_iff_lt_mul hb).mpr (Nat.mul_lt_mul_of_pos_left hub (by decide))
  have ⟨hdu,hds,hsuff⟩ := candidate_prefix hr hu hk
  by_cases hlarge : 10 ≤ r
  · have hcan := hsuff 10 hlarge
    have hlong := List.all_eq_true.mp long_checked c (List.mem_range.mpr hc)
    have hcRange : 24 ≤ c ∧ c ≤ 72 := by
      by_contra hbad
      have hn : candidates c 10 = [] := by simpa [hbad] using hlong
      change u%10^10 ∈ candidates c 10 at hcan
      rw [hn] at hcan
      exact List.not_mem_nil hcan
    let d := 10^(r-1)
    have hbd : b = 10*d := by
      dsimp [b,d]
      rw [← pow_succ', show r-1+1=r by omega]
    have hcLo : c*b ≤ 176*u := (Nat.le_div_iff_mul_le hb).mp le_rfl
    have hcHi : 176*u < (c+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self c)
    have hlo := le_trans (Nat.mul_le_mul_right b hcRange.1) hcLo
    have hhi := lt_of_lt_of_le hcHi (Nat.mul_le_mul_right b (show c+1 ≤ 73 by omega))
    rw [hbd] at hlo hhi
    have hduLo : d ≤ u := by omega
    have hduHi : u < 7*d := by omega
    have hd10 : 10 ≤ d := by
      exact Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by omega : 1 ≤ r-1)
    have hd2 := Nat.pow_le_pow_left hd10 2
    have hcSmall : c < 5*d^2 := by omega
    exact forbidden_leading_range hdu hds hduLo hduHi hcSmall
  · have hcan := hsuff r le_rfl
    rw [Nat.mod_eq_of_lt hub] at hcan
    have hrow := List.all_eq_true.mp short_checked r (List.mem_range.mpr (by omega))
    have hcol := List.all_eq_true.mp hrow c (List.mem_range.mpr hc)
    have hcell := List.all_eq_true.mp hcol u hcan
    have hdigits : (Nat.digits 10 (u^2+c)).all allowed = true :=
      List.all_eq_true.mpr (fun d hd => decide_eq_true (hds d hd))
    simp [hr, c, b, hdigits] at hcell

private theorem factor_ten {x : ℕ} (hx : 0 < x) :
    ∃ r u : ℕ, x = 10^r*u ∧ 0 < u ∧ u%10 ≠ 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hd : x%10 = 0
    · have hdiv : x=10*(x/10) := by omega
      obtain ⟨r,u,hu,hp,hn⟩ := ih (x/10) (by omega) (by omega)
      refine ⟨r+1,u,?_,hp,hn⟩
      calc
        x = 10*(x/10) := hdiv
        _ = 10^(r+1)*u := by rw [hu,pow_succ]; ring
    · exact ⟨0,x,by simp,hx,hd⟩

/-- A possible counterexample whose first nonzero digit above the suffix is four. -/
def H1 : Prop := ∀ r u : ℕ, 4 ≤ r → 7*10^r ≤ u → u%10 = 4 →
  ¬ OMA.S_oeis_a136958.IsTerm (88+10^r*u)

/-- A possible counterexample whose first nonzero digit above the suffix is eight. -/
def H2 : Prop := ∀ r u : ℕ, 4 ≤ r → 7*10^r ≤ u → u%10 = 8 →
  ¬ OMA.S_oeis_a136958.IsTerm (88+10^r*u)

theorem main : H1 → H2 → OMA.R_oeis_a136958_R1_H1_R1.H2 := by
  intro h4 h8 k hk hmod
  by_contra hne
  have he : k=88+10000*(k/10000) := by omega
  obtain ⟨j,u,hq,_,hunit⟩ := factor_ten (x:=k/10000) (by omega)
  let r := j+4
  have hr : 4 ≤ r := by omega
  have hkr : k=88+10^r*u := by
    calc
      k = 88+10000*(k/10000) := he
      _ = 88+10^r*u := by rw [hq,show r=4+j by omega,pow_add]; ring
  rw [hkr] at hk
  have hsize := large_gap hr hunit hk
  have ⟨hdu,hds,_⟩ := candidate_prefix hr hunit hk
  have hsize' : 7*10^r ≤ u := by
    by_contra! hsmall
    have hb : 0 < (10 : ℕ)^r := by positivity
    have hc : 176*u/10^r < 1232 := by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      simpa only [← Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hsmall (by decide : 0 < 176)
    have hbase : 10000 ≤ (10 : ℕ)^r := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
    have hs := Nat.pow_le_pow_left hbase 2
    exact forbidden_leading_range hdu hds hsize hsmall (by omega)
  have hdu0 := of_decide_eq_true (digit_ok hdu 0)
  simp [digit] at hdu0
  have hsq0 := of_decide_eq_true (digit_ok (shift_digits (r:=r) hk.2) 0)
  have hmod' : (88+10^r*u)^2 / 10^r ≡ 176*u [MOD 10^r] := (square_blocks r u hr).1
  have hlocal := hmod'.of_dvd (Nat.pow_dvd_pow 10 (by omega : 0+1 ≤ r))
  rw [digit_congr hlocal] at hsq0
  simp [digit] at hsq0
  rcases hdu0 with hu0 | hu4 | hu7 | hu8
  · exact hunit hu0
  · exact h4 r u hr hsize' hu4 hk
  · have hbad : 176*u%10 = 2 := by omega
    omega
  · exact h8 r u hr hsize' hu8 hk

end OMA.R_oeis_a136958_R1_H1_R1_H2_R1

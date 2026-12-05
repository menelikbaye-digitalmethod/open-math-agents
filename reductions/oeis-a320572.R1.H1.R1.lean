import OMAReductions.R_oeis_a320572_R1
import Mathlib

/-!
# Sparse bases and the 125-adic classes in A320572

Credit: @ECqwq. The original binomial-block and mixed-radix arguments
appeared in project note #920314. The dyadic tree soundness argument is
adapted from @kelanok's merged reduction. A normalized two-digit base
covers every nonzero digit by power nine, sharply at 15, with no bound
on the digit gap. For normalized multiples of 125 not divisible by 625,
all digits other than four are covered by power fourteen. Only six
cofactor residues modulo 625 remain to consider for digit four.
-/


section
open OMA.S_oeis_a320572

namespace DigitPowers

private def pack (q : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + q * pack q k (fun i => f (i+1))

lemma pack_eq_sum (q k : ℕ) (f : ℕ → ℕ) :
    pack q k f = ∑ i ∈ Finset.range k, f i * q^i := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma digit_in_pack (u k : ℕ) (f : ℕ → ℕ) (h : ∀ i < k, f i < 10^u)
    {i d : ℕ} (hi : i < k) (hd : d ∈ Nat.digits 10 (f i)) :
    d ∈ Nat.digits 10 (pack (10^u) k f) := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    let tail := pack (10^u) k (fun j => f (j+1))
    have hh := (Nat.digits_length_le_iff (by decide : 1 < (10:ℕ)) (f 0)).mpr (h 0 (by omega))
    have hsplit (ht : tail ≠ 0) :
        Nat.digits 10 (pack (10^u) (k+1) f) =
          Nat.digits 10 (f 0) ++ List.replicate (u - (Nat.digits 10 (f 0)).length) 0 ++
            Nat.digits 10 tail := by
      have hv := Nat.digits_append_zeroes_append_digits (b := 10)
        (k := u - (Nat.digits 10 (f 0)).length) (n := f 0) (m := tail)
        (by decide) (Nat.pos_of_ne_zero ht)
      rw [Nat.add_sub_of_le hh] at hv
      exact hv.symm
    cases i with
    | zero =>
      by_cases ht : tail = 0
      · change d ∈ Nat.digits 10 (f 0 + 10^u * tail)
        simpa [ht] using hd
      · rw [hsplit ht]
        simp [hd]
    | succ i =>
      have hin : d ∈ Nat.digits 10 tail :=
        ih _ (fun j hj => h _ (by omega)) (by omega : i < k) hd
      have ht : tail ≠ 0 := by intro e; simp [e] at hin
      rw [hsplit ht]
      simp [hin]

private def coeff (a b e i : ℕ) : ℕ := a^i * b^(e-i) * e.choose i

lemma eval_coeff (a b e q : ℕ) : pack q (e+1) (coeff a b e) = (a*q+b)^e := by
  rw [pack_eq_sum, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp [coeff, mul_pow]
  ring

lemma coeff_le (a b e i : ℕ) (hi : i ≤ e) : coeff a b e i ≤ (a+b)^e := by
  have eq := eval_coeff a b e 1
  simp [pack_eq_sum] at eq
  rw [← eq]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : i < e+1))

theorem digit_binomial {a b e i u d : ℕ} (h : (a+b)^e < 10^u) (hi : i ≤ e)
    (hd : d ∈ Nat.digits 10 (coeff a b e i)) : d ∈ Nat.digits 10 ((a * 10^u + b)^e) := by
  rw [← eval_coeff]
  exact digit_in_pack u _ _ (fun j hj => (coeff_le a b e j (by omega)).trans_lt h) (by omega) hd

end DigitPowers
end

section
namespace DigitPowers

private def testSmall (a b u d : ℕ) : Bool :=
  (List.range 9).any fun k => (Nat.digits 10 ((a * 10^u + b)^(k+1))).contains d

private def testBig (a b d : ℕ) : Bool :=
  (List.range 9).any fun k => (List.range (k+2)).any fun i =>
    (Nat.digits 10 (coeff a b (k+1) i)).contains d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small_certificate : ∀ a b : Fin 9, ∀ u : Fin 11, ∀ d : Fin 9,
    testSmall (a+1) (b+1) (u+1) (d+1) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem big_certificate : ∀ a b d : Fin 9, testBig (a+1) (b+1) (d+1) = true := by decide +kernel

theorem pair_cover {a b u : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 9) (hb : 1 ≤ b) (hb' : b ≤ 9)
    (hu : 0 < u) : OMA.S_oeis_a320572.Covers (a * 10^u + b) 9 := by
  intro d hd hd'
  let A : Fin 9 := ⟨a-1, by omega⟩
  let B : Fin 9 := ⟨b-1, by omega⟩
  let D : Fin 9 := ⟨d-1, by omega⟩
  have ea : (A:ℕ)+1 = a := by dsimp [A]; omega
  have eb : (B:ℕ)+1 = b := by dsimp [B]; omega
  have ed : (D:ℕ)+1 = d := by dsimp [D]; omega
  by_cases h : u ≤ 11
  · let U : Fin 11 := ⟨u-1, by omega⟩
    have eu : (U:ℕ)+1 = u := by dsimp [U]; omega
    have cert := small_certificate A B U D
    rw [ea,eb,eu,ed] at cert
    obtain ⟨k,hk,hit⟩ := List.any_eq_true.mp cert
    exact ⟨k+1, by omega, by have := List.mem_range.mp hk; omega, List.contains_iff_mem.mp hit⟩
  · have cert := big_certificate A B D
    rw [ea,eb,ed] at cert
    obtain ⟨k,hk,hit⟩ := List.any_eq_true.mp cert
    obtain ⟨i,hi,hdig⟩ := List.any_eq_true.mp hit
    have hk' := List.mem_range.mp hk
    have hi' := List.mem_range.mp hi
    refine ⟨k+1, by omega, by omega, digit_binomial ?_ (by omega : i ≤ k+1)
      (List.contains_iff_mem.mp hdig)⟩
    calc
      (a+b)^(k+1) ≤ 18^(k+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ 18^9 := Nat.pow_le_pow_right (by decide) (by omega)
      _ < 10^12 := by decide
      _ ≤ 10^u := Nat.pow_le_pow_right (by decide) (by omega)

end DigitPowers
end

section
/-!
The dyadic certificate and the base-ten digit extraction follow @kelanok's
merged reduction. For multiples of 125, one or two extra known base-five
digits of the cofactor enlarge the range of certified positions.
-/
open OMA.S_oeis_a320572

namespace DigitPowers

private def seen (n d : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ d ∈ Nat.digits 10 (n^k)

private lemma digit_at {x j d : ℕ} (hd : 0 < d) (he : x / 10^j % 10 = d) :
    d ∈ Nat.digits 10 x := by
  have hdrop : Nat.digits 10 (x / 10^j) = (Nat.digits 10 x).drop j := by
    clear he
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
      by_cases hx : x = 0
      · simp [hx]
      · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10:ℕ)) hx]; rfl
  apply List.mem_of_mem_drop (i := j)
  rw [← hdrop]
  have hp : x / 10^j ≠ 0 := by intro heq; simp [heq] at he; omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hp, he]
  simp

private def tree (hit : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,j,r => hit j r
  | k+1,j,r => hit j r || (tree hit k (j+1) r && tree hit k (j+1) (r+2^(j+1)))

private lemma sound {v : ℕ} {hit : ℕ → ℕ → Bool} {P : Prop}
    (local_ok : ∀ j r, v % (2^(j+1)) = r → hit j r = true → P) :
    ∀ fuel j r, v % (2^(j+1)) = r → tree hit fuel j r = true → P := by
  intro fuel
  induction fuel with
  | zero => exact fun j r hr h => local_ok j r hr h
  | succ k ih =>
    intro j r hr hw
    rcases Bool.or_eq_true_iff.1 hw with hit | children
    · exact local_ok _ _ hr hit
    · obtain ⟨hl,hright⟩ := Bool.and_eq_true_iff.mp children
      have hd := Nat.mod_lt (v / 2^(j+1)) (by decide : 0 < 2)
      rcases (by omega : v / 2^(j+1) % 2 = 0 ∨ v / 2^(j+1) % 2 = 1) with h | h
      · apply ih _ _ _ hl
        rw [pow_succ 2 (j+1), Nat.mod_mul, hr, h]; simp
      · apply ih _ _ _ hright
        rw [pow_succ 2 (j+1), Nat.mod_mul, hr, h]; simp

private def checkDigit (H s d j r : ℕ) : Bool :=
  (List.range 14).any fun i =>
    decide (j+1 ≤ 3*(i+1)+H) &&
      ((((125*(5^H*r+s))^(i+1) % 10^(j+1)) / 10^j) == d)

private lemma lift_digit (H s d v : ℕ) (hd : 0 < d) (j r : ℕ)
    (hr : v % 2^(j+1) = r) (hw : checkDigit H s d j r = true) :
    seen (125*(5^H*v+s)) d := by
  obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp hw
  obtain ⟨pos, digit⟩ := Bool.and_eq_true_iff.mp hit
  have hi' := List.mem_range.mp hi
  have hv : v ≡ r [MOD 2^(j+1)] := hr ▸ (Nat.mod_modEq ..).symm
  have hm := ((((hv.mul_left' (5^H)).add_right s).pow (i+1)).mul_left' (125^(i+1)))
  have hdvd : 10^(j+1) ∣ 125^(i+1)*(5^H*2^(j+1)) := by
    have h5 : 5^(j+1) ∣ 5^(3*(i+1)+H) := Nat.pow_dvd_pow 5 (of_decide_eq_true pos)
    rw [show (10:ℕ) = 5*2 by decide, mul_pow, ← Nat.mul_assoc,
      show (125:ℕ) = 5^3 by decide, ← pow_mul, ← pow_add]
    exact Nat.mul_dvd_mul_right h5 _
  have he := hm.of_dvd hdvd
  rw [← mul_pow, ← mul_pow] at he
  refine ⟨i+1, by omega, by omega, digit_at hd (j := j) ?_⟩
  have hit := beq_iff_eq.1 digit
  change (125*(5^H*v+s))^(i+1) % 10^(j+1) = _ at he
  rw [← he, pow_succ 10 j, Nat.mod_mul_right_div_self] at hit
  exact hit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ordinary_cert : ∀ d : Fin 9, (d:ℕ)+1 ≠ 4 →
    tree (checkDigit 0 0 (d+1)) 41 0 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem four_cert : ∀ s : Fin 25, (s:ℕ)%5 ≠ 0 → (s:ℕ) ≠ 1 → (s:ℕ) ≠ 11 →
    tree (checkDigit 2 s 4) 24 0 (1 - s.val%2) = true := by decide +kernel

theorem other_digits {v d : ℕ} (hv : v%2 = 1) (hd : 1 ≤ d) (hd' : d ≤ 9) (h4 : d ≠ 4) :
    seen (125*v) d := by
  let D : Fin 9 := ⟨d-1, by omega⟩
  have he : (D:ℕ)+1 = d := by dsimp [D]; omega
  have cert := ordinary_cert D (he ▸ h4)
  rw [he] at cert
  simpa using sound (v := v) (lift_digit 0 0 d v hd) 41 0 1 hv cert

theorem fourth_digit {v : ℕ} (hv : v%2 = 1) (h5 : v%5 ≠ 0)
    (h1 : v%25 ≠ 1) (h11 : v%25 ≠ 11) : seen (125*v) 4 := by
  let s : Fin 25 := ⟨v%25, by omega⟩
  have hs : (s:ℕ) % 5 ≠ 0 := by dsimp [s]; omega
  have cert := four_cert s hs h1 h11
  have hpar : (v / 25) % 2 = 1-s.val%2 := by dsimp [s]; omega
  have h := sound (v := v/25) (lift_digit 2 s 4 (v/25) (by decide)) 24 0 _ hpar cert
  simpa [s, show 5^2 = 25 by decide, Nat.div_add_mod] using h

/-- The six cofactor residues left by the four-base-five-digit certificate. -/
private def remaining (v : ℕ) : Prop := v%625 ∈ ([1,126,176,301,426,501] : List ℕ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem refined_cert : ∀ s : Fin 625, (s.val%25 = 1 ∨ s.val%25 = 11) →
    s.val ∉ ([1,126,176,301,426,501] : List ℕ) →
    tree (checkDigit 4 s 4) 30 0 (1 - s.val%2) = true := by decide +kernel

theorem refined_fourth {v : ℕ} (hv : v%2 = 1) (h5 : v%5 ≠ 0)
    (hn : ¬ remaining v) : seen (125*v) 4 := by
  by_cases r : v%25 = 1 ∨ v%25 = 11
  · let s : Fin 625 := ⟨v%625,by omega⟩
    have hr : s.val%25 = 1 ∨ s.val%25 = 11 := by dsimp [s]; omega
    have hc := refined_cert s hr hn
    have hp : (v/625)%2 = 1 - s.val%2 := by dsimp [s]; omega
    have h := sound (v := v/625) (lift_digit 4 s 4 (v/625) (by decide)) 30 0 _ hp hc
    simpa [s, show 5^4 = 625 by decide, Nat.div_add_mod] using h
  · exact fourth_digit hv h5 (by tauto) (by tauto)

end DigitPowers
end

section
namespace OMA.R_oeis_a320572_R1_H1_R1

open OMA.S_oeis_a320572 DigitPowers

/-- A normalized two-digit support, allowing an arbitrarily long string of
zeroes between its two nonzero digits. -/
private def hasTwoTerms (n : ℕ) : Prop :=
  ∃ a b u : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 ∧ 0 < u ∧ n = a*10^u+b

theorem two_digits_cover {n : ℕ} (hn : hasTwoTerms n) (r : ℕ) :
    Covers (10^r*n) 9 := by
  obtain ⟨a,b,u,ha,ha',hb,hb',hu,rfl⟩ := hn
  intro d hd hd'
  obtain ⟨i,hi,hi',hit⟩ := pair_cover ha ha' hb hb' hu d hd hd'
  refine ⟨i,hi,hi',?_⟩
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (by positivity)]
  exact List.mem_append_right _ hit

/-- The remaining normalized bases outside multiples of 125. -/
def H1 : Prop := ∀ n : ℕ, 10 ≤ n → ¬ 10 ∣ n → n % 10 ≠ 4 → n % 10 ≠ 8 →
    ¬ 125 ∣ n → (¬ ∃ a b u : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 ∧ 0 < u ∧ n = a*10^u+b) →
    Covers n 14

/-- In six cofactor classes modulo 625, the only outstanding digit is four. -/
def H2 : Prop := ∀ v : ℕ, v%2 = 1 → v%625 ∈ ([1,126,176,301,426,501] : List ℕ) →
    (¬ ∃ a b u : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 ∧ 0 < u ∧ 125*v = a*10^u+b) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 4 ∈ Nat.digits 10 ((125*v)^k)

private lemma single_digit {n : ℕ} (hn : 2 < n) (hm : n < 10) : Covers n 14 := by
  have cert : ∀ a : Fin 10, 2 < a.val → ∀ d : Fin 9, ∃ i : Fin 14,
      (d.val+1) ∈ Nat.digits 10 (a.val^(i.val+1)) := by decide
  intro d hd hd'
  obtain ⟨i,hi⟩ := cert ⟨n,hm⟩ hn ⟨d-1,by omega⟩
  exact ⟨i+1,by omega,by omega,by simpa [Nat.sub_add_cancel hd] using hi⟩

theorem sharp_at_fifteen : a 15 = 9 := by
  classical
  have hc : Covers 15 9 := by
    simpa using pair_cover (a:=1) (b:=5) (u:=1) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ex : ∃ m : ℕ, 1 ≤ m ∧ Covers 15 m := ⟨9,by decide,hc⟩
  have miss : ∀ i : Fin 8, 4 ∉ Nat.digits 10 (15^(i.val+1)) := by decide
  have up := Nat.find_min' ex (show 1 ≤ 9 ∧ Covers 15 9 from ⟨by decide,hc⟩)
  have lo : 9 ≤ Nat.find ex := by
    by_contra! small
    obtain ⟨x,hx,hx',hd⟩ := (Nat.find_spec ex).2 4 (by decide) (by decide)
    have hm := miss ⟨x-1,by omega⟩
    exact hm (by simpa [Nat.sub_add_cancel hx] using hd)
  unfold a
  rw [dif_pos ex]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a320572_R1.H1 := by
  intro regular four n hn h10 h4 h8 h625
  by_cases small : n < 10
  · exact single_digit hn small
  by_cases thin : hasTwoTerms n
  · obtain ⟨a,b,u,ha,ha',hb,hb',hu,rfl⟩ := thin
    intro d hd hd'
    obtain ⟨e,he,he',hit⟩ := pair_cover ha ha' hb hb' hu d hd hd'
    exact ⟨e,he,by omega,hit⟩
  by_cases hc : 125 ∣ n
  · obtain ⟨v,rfl⟩ := hc
    have hv : v%2 = 1 := by omega
    have hv5 : v%5 ≠ 0 := by omega
    intro d hd hd'
    by_cases h : d = 4
    · subst d
      by_cases ex : remaining v
      · exact four v hv ex thin
      · exact refined_fourth hv hv5 ex
    · exact other_digits hv hd hd' h
  · exact regular n (by omega) h10 h4 h8 hc thin

end OMA.R_oeis_a320572_R1_H1_R1
end

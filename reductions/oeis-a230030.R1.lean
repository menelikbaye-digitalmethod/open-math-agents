import OMAStatements.S_oeis_a230030

/-!
# Quinary squares with digits zero and one

The polynomial family comes from the OEIS entry A230030. David Radcliffe
conjectured that it accounts for every term after the five initial values.
We verify membership by expanding its square into blocks of base-five digits.
The remaining questions classify potential additional roots in the two possible
nonzero residue classes modulo five.
-/

namespace OMA.R_oeis_a230030_R1

open OMA.S_oeis_a230030

def H1 : Prop := ∀ n, T n → n % 5 = 1 →
  n = 1 ∨ n = 6132750376 ∨ ∃ j : ℕ, n = 25 * (5 ^ (j + 4)) ^ 4 + 15 * (5 ^ (j + 4)) ^ 3 + 3 * 5 ^ (j + 4) + 1 -
    4 * (5 ^ (j + 4)) ^ 2

def H2 : Prop := ∀ n, T n → n % 5 = 4 →
  n = 972799 ∨ n = 3051273374 ∨ n = 839228035909

section

private lemma good_append {c x e : ℕ} (hc : ∀ d ∈ Nat.digits 5 c, d ≤ 1)
    (he : (Nat.digits 5 c).length ≤ e) (hx : ∀ d ∈ Nat.digits 5 x, d ≤ 1) :
    ∀ d ∈ Nat.digits 5 (c + 5 ^ e * x), d ≤ 1 := by
  by_cases hzero : x = 0
  · simpa [hzero] using hc
  intro d hd
  have hexp : (Nat.digits 5 c).length + (e - (Nat.digits 5 c).length) = e :=
    Nat.add_sub_of_le he
  rw [← hexp, ← Nat.digits_append_zeroes_append_digits (by decide : 1 < 5)
    (Nat.pos_of_ne_zero hzero), List.mem_append, List.mem_append] at hd
  rcases hd with (hd | hd) | hd
  · exact hc d hd
  · have h := List.eq_of_mem_replicate hd
    omega
  · exact hx d hd

private lemma good_block {e x : ℕ} (c : ℕ) (hc : ∀ d ∈ Nat.digits 5 c, d ≤ 1)
    (hlen : (Nat.digits 5 c).length ≤ 5) (he : 5 ≤ e) (hx : ∀ d ∈ Nat.digits 5 x, d ≤ 1) :
    ∀ d ∈ Nat.digits 5 (c + 5 ^ e * x), d ≤ 1 :=
  good_append hc (hlen.trans he) hx

private lemma p_add (x : ℕ) (hx : 1 ≤ x) :
    (25 * x ^ 4 + 15 * x ^ 3 + 3 * x + 1 - 4 * x ^ 2) + 4 * x ^ 2 = 25 * x ^ 4 + 15 * x ^ 3 + 3 * x + 1 := by
  have hsq : 1 ≤ x ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hfour : x ^ 2 ≤ x ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    exact Nat.le_mul_of_pos_right _ hsq
  exact Nat.sub_add_cancel (by omega)

private lemma square_expand (x : ℕ) (hx : 1 ≤ x) : (25 * x ^ 4 + 15 * x ^ 3 + 3 * x + 1 - 4 * x ^ 2) ^ 2 =
    1 + 6*x + x^2 + 6*x^3 + 156*x^4 + 30*x^5 + 25*x^6 + 750*x^7 + 625*x^8 := by
  have hadd : (((25 * x ^ 4 + 15 * x ^ 3 + 3 * x + 1 - 4 * x ^ 2) : ℕ) : ℤ) + 4 * (x : ℤ) ^ 2 =
      25 * (x : ℤ) ^ 4 + 15 * (x : ℤ) ^ 3 + 3 * (x : ℤ) + 1 := by
    exact_mod_cast p_add x hx
  have hpol : (((25 * x ^ 4 + 15 * x ^ 3 + 3 * x + 1 - 4 * x ^ 2) : ℕ) : ℤ) =
      25 * (x : ℤ) ^ 4 + 15 * (x : ℤ) ^ 3 + 3 * (x : ℤ) + 1 - 4 * (x : ℤ) ^ 2 := by
    linarith
  exact_mod_cast show (((25 * x ^ 4 + 15 * x ^ 3 + 3 * x + 1 - 4 * x ^ 2) : ℕ) : ℤ) ^ 2 =
    1 + 6*(x:ℤ) + x^2 + 6*x^3 + 156*x^4 + 30*x^5 + 25*x^6 + 750*x^7 + 625*x^8 by
      rw [hpol]
      ring

private lemma five_not_dvd_P (x : ℕ) (hx : 1 ≤ x) (hxd : 5 ∣ x) : ¬ 5 ∣ (25 * x ^ 4 + 15 * x ^ 3 + 3 * x + 1 - 4 * x ^ 2) := by
  intro hp
  have h := p_add x hx
  have h2 : 5 ∣ 4 * x ^ 2 := by
    obtain ⟨b, hb⟩ := hxd
    refine ⟨20*b^2, ?_⟩
    rw [hb]
    ring
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma exponent_four : ∀ d ∈ Nat.digits 5 ((25 * ((5 : ℕ) ^ 4) ^ 4 + 15 * ((5 : ℕ) ^ 4) ^ 3 + 3 * ((5 : ℕ) ^ 4) + 1 - 4 * ((5 : ℕ) ^ 4) ^ 2) ^ 2), d ≤ 1 := by
  decide +kernel

private lemma good_power (e : ℕ) (he : 5 ≤ e) : ∀ d ∈ Nat.digits 5 ((25 * ((5 : ℕ) ^ e) ^ 4 + 15 * ((5 : ℕ) ^ e) ^ 3 + 3 * ((5 : ℕ) ^ e) + 1 - 4 * ((5 : ℕ) ^ e) ^ 2) ^ 2), d ≤ 1 := by
  rw [square_expand _ (Nat.succ_le_of_lt (by positivity))]
  let x := (5 : ℕ) ^ e
  change ∀ d ∈ Nat.digits 5 (1 + 6*x + x^2 + 6*x^3 + 156*x^4 + 30*x^5 + 25*x^6 + 750*x^7 + 625*x^8), d ≤ 1
  have expanded :
      1 + 6*x + x^2 + 6*x^3 + 156*x^4 + 30*x^5 + 25*x^6 + 750*x^7 + 625*x^8 =
        1 + x*(6 + x*(1 + x*(6 + x*(156 + x*(30 + x*(25 + x*(750 + x*625))))))) := by
    ring
  rw [expanded]
  exact good_block 1 (by decide) (by decide) he <|
    good_block 6 (by decide) (by decide) he <|
    good_block 1 (by decide) (by decide) he <|
    good_block 6 (by decide) (by decide) he <|
    good_block 156 (by decide) (by decide) he <|
    good_block 30 (by decide) (by decide) he <|
    good_block 25 (by decide) (by decide) he <|
    good_block 750 (by decide) (by decide) he (by decide)

theorem member (k : ℕ) : T (25 * ((5 : ℕ) ^ (k + 4)) ^ 4 + 15 * ((5 : ℕ) ^ (k + 4)) ^ 3 + 3 * ((5 : ℕ) ^ (k + 4)) + 1 - 4 * ((5 : ℕ) ^ (k + 4)) ^ 2) := by
  constructor
  · apply five_not_dvd_P _ (Nat.succ_le_of_lt (by positivity))
    rw [show k + 4 = (k + 3) + 1 by omega, pow_succ]
    exact dvd_mul_left _ _
  · cases k with
    | zero => exact exponent_four
    | succ k => exact good_power (k + 1 + 4) (by omega)

private lemma mod_cases {n : ℕ} (h : T n) : n % 5 = 1 ∨ n % 5 = 4 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun hn => h.1 (hn ▸ dvd_zero 5))
  have hne : Nat.digits 5 (n ^ 2) ≠ [] := by simp [Nat.digits_eq_nil_iff_eq_zero, hn.ne']
  have hd := h.2 _ (List.head!_mem_self hne)
  rw [Nat.head!_digits (by decide : (5 : ℕ) ≠ 1), Nat.pow_mod] at hd
  have hpos : n % 5 ≠ 0 := fun e => h.1 (Nat.dvd_of_mod_eq_zero e)
  have hlt : n % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize n % 5 = r at *
  interval_cases r <;> norm_num at *

private lemma rearrange (x : ℕ) (hx : 0 < x) :
    25*x^4 + 15*x^3 + 3*x + 1 - 4*x^2 = x^2 * (25*x^2 - 4) + 15*x^3 + 3*x + 1 := by
  have hb : 4 ≤ 25 * x^2 := by
    have : 0 < x^2 := by positivity
    omega
  have e : x^2 * (25*x^2 - 4) + 4*x^2 = 25*x^4 := by
    rw [mul_comm 4, ← Nat.mul_add, Nat.sub_add_cancel hb]
    ring
  omega

private lemma poly_strictMono : StrictMono (fun j : ℕ =>
  25 * (5 ^ (j + 4)) ^ 4 + 15 * (5 ^ (j + 4)) ^ 3 + 3 * 5 ^ (j + 4) + 1 -
    4 * (5 ^ (j + 4)) ^ 2) := by
  intro i j hij
  have hbase : 5^(i+4) < (5 : ℕ)^(j+4) := by
    exact pow_lt_pow_right₀ (by decide) (by omega)
  dsimp only
  rw [rearrange _ (by positivity), rearrange _ (by positivity)]
  have h₁ : (5^(i+4))^2 * (25*(5^(i+4))^2-4) ≤
      (5^(j+4))^2 * (25*(5^(j+4))^2-4) := by gcongr
  have h₂ : ((5 : ℕ)^(i+4))^3 ≤ (5^(j+4))^3 := by gcongr
  omega

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230030.main := by
  intro h1 h2 k hk
  have hpoly := member
  let poly (j : ℕ) : ℕ := 25 * (5 ^ (j + 4)) ^ 4 + 15 * (5 ^ (j + 4)) ^ 3 + 3 * 5 ^ (j + 4) + 1 -
    4 * (5 ^ (j + 4)) ^ 2
  let c : ℕ → ℕ
    | 0 => 1
    | 1 => 972799
    | 2 => 3051273374
    | 3 => 6132750376
    | 4 => 839228035909
    | j + 5 => poly j
  have c_strictMono : StrictMono c := by
    apply strictMono_nat_of_lt_succ
    intro n
    rcases n with _ | _ | _ | _ | _ | n
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact poly_strictMono (Nat.lt_succ_self n)
  have c_mem (j : ℕ) : T (c j) := by
    rcases j with _ | _ | _ | _ | _ | j
    · unfold c T
      decide
    · unfold c T
      decide
    · unfold c T
      decide
    · unfold c T
      decide
    · unfold c T
      decide
    · exact hpoly j
  have hclass : ∀ n, T n → n ∈ Set.range c := by
    intro n hn
    rcases mod_cases hn with hm | hm
    · rcases h1 n hn hm with rfl | rfl | ⟨j, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨j + 5, rfl⟩
    · rcases h2 n hn hm with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
  have hrange : Set.ofPred T = Set.range c := by
    ext n
    exact ⟨hclass n, fun ⟨j, hj⟩ => hj ▸ c_mem j⟩
  have hinf : (Set.ofPred T).Infinite := hrange ▸ Set.infinite_range_of_injective c_strictMono.injective
  have hnth : Nat.nth T (k - 1) = c (k - 1) := by
    have e := Nat.nth_comp_of_strictMono (p := T) (n := k - 1) c_strictMono hclass (fun hf =>
      (hinf hf).elim)
    have hpred : (fun i => T (c i)) = fun _ => True := by
      funext i
      exact propext ⟨fun _ => trivial, fun _ => c_mem i⟩
    rw [hpred, Nat.nth_true] at e
    exact e.symm
  rw [hnth, show k - 1 = k - 6 + 5 by omega]
  change poly (k - 6) = _
  unfold poly
  rw [show k - 6 + 4 = k - 2 by omega]

end

end OMA.R_oeis_a230030_R1

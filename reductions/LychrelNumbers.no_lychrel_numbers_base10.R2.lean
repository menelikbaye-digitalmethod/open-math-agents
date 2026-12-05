import FormalConjectures.Wikipedia.LychrelNumbers

/-! Finite orbit mergers and a descent for decimal reverse-and-add. -/

-- Reduction LychrelNumbers.no_lychrel_numbers_base10.R2 of Lychrel conjecture (base 10)
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2

open LychrelNumbers
open Function

private theorem no_carry (n : ℕ) (hn : 0 < n)
    (hc : ∀ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse,
      d < 10) : IsPalindrome10 (lychrelStep n) := by
  let l := Nat.digits 10 n
  let s := List.zipWith (· + ·) l l.reverse
  have hnot : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlen : l.length = l.reverse.length := by simp
  have hsum : lychrelStep n = Nat.ofDigits 10 s := by
    have he := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (b := 10) hlen
    change n + Nat.ofDigits 10 l.reverse = Nat.ofDigits 10 s
    rw [show n = Nat.ofDigits 10 l from (Nat.ofDigits_digits 10 n).symm]
    exact he
  have hsymm : s.reverse = s := by
    dsimp only [s]
    rw [List.reverse_zipWith (by simp), List.reverse_reverse]
    exact List.zipWith_comm_of_comm Nat.add_comm
  obtain ⟨a, t, ha⟩ := List.exists_cons_of_ne_nil hnot
  have hnot' : l.reverse ≠ [] := by simpa
  obtain ⟨b, u, hb⟩ := List.exists_cons_of_ne_nil hnot'
  have hlast := Nat.getLast_digit_ne_zero 10 hn.ne'
  have hbval : b = l.getLast hnot := by
    have hh : l.reverse.head? = some (l.getLast hnot) := by
      rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil hnot]
    simpa [hb] using hh
  have hbpos : 0 < b := Nat.pos_of_ne_zero (hbval ▸ hlast)
  have hFirst : s.head? = some (a + b) := by
    dsimp only [s]
    rw [hb, ha]
    rfl
  have hLast (hs : s ≠ []) : s.getLast hs ≠ 0 := by
    have he : s.getLast? = some (a + b) := by
      rw [← List.head?_reverse, hsymm, hFirst]
    rw [List.getLast?_eq_getLast_of_ne_nil hs, Option.some.injEq] at he
    omega
  have hdigit := Nat.digits_ofDigits 10 (by decide) s hc hLast
  change Nat.ofDigits 10 (Nat.digits 10 (lychrelStep n)).reverse = lychrelStep n
  rw [hsum, hdigit, hsymm]

private theorem rev_mod_eleven (n : ℕ) :
    (rev10 n : ℤ) ≡ (-1 : ℤ) ^ ((Nat.digits 10 n).length + 1) * (n : ℤ) [ZMOD 11] := by
  have hbase : (10 : ℤ) ≡ -1 [ZMOD 11] := by decide
  have h : (rev10 n : ℤ) ≡ Nat.ofDigits (-1 : ℤ) (Nat.digits 10 n).reverse [ZMOD 11] := by
    unfold rev10
    rw [Nat.coe_ofDigits]
    exact Nat.ofDigits_zmodeq' 10 (-1) 11 hbase _
  have hn := Nat.modEq_eleven_digits_sum n
  rw [Nat.ofDigits_neg_one, List.map_reverse] at h
  have hr := ((Nat.digits 10 n).map (fun x : ℕ => (x : ℤ))).alternatingSum_reverse
  rw [List.length_map, zsmul_eq_mul] at hr
  rw [hr] at h
  exact h.trans (hn.symm.mul_left _)

/-- Divisibility by eleven is preserved by reverse-and-add. -/
private theorem step_dvd_eleven {n : ℕ} (hn : 11 ∣ n) : 11 ∣ lychrelStep n := by
  have hn' : (n : ℤ) ≡ 0 [ZMOD 11] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hn)
  have hrev : (rev10 n : ℤ) ≡ 0 [ZMOD 11] := by
    simpa using (rev_mod_eleven n).trans (hn'.mul_left _)
  have hsum : (lychrelStep n : ℤ) ≡ 0 [ZMOD 11] := by
    simpa [lychrelStep] using hn'.add hrev
  exact_mod_cast Int.modEq_zero_iff_dvd.mp hsum

/-- The reverse-and-add result of an even-width input is divisible by eleven. -/
private theorem step_dvd_eleven_of_even_length (n : ℕ) (hn : Even (Nat.digits 10 n).length) :
    11 ∣ lychrelStep n := by
  have hrev := rev_mod_eleven n
  rw [pow_succ, hn.neg_one_pow, one_mul] at hrev
  have hsum : (lychrelStep n : ℤ) ≡ 0 [ZMOD 11] := by
    simpa [lychrelStep] using (Int.ModEq.refl (n : ℤ)).add hrev
  exact_mod_cast Int.modEq_zero_iff_dvd.mp hsum

private theorem step_increases {n : ℕ} (hn : 0 < n) : n < lychrelStep n := by
  have hne := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn.ne'
  have hmem := List.mem_reverse.mpr (List.getLast_mem hne)
  have hrev : 0 < rev10 n := by
    by_contra! h
    exact Nat.getLast_digit_ne_zero 10 hn.ne' <|
      Nat.digits_zero_of_eq_zero (by decide : (10 : ℕ) ≠ 0) (Nat.eq_zero_of_le_zero h) _ hmem
  unfold lychrelStep
  omega

private theorem step_width_bound {n d : ℕ} (hn : n < 10 ^ d) :
    lychrelStep n < 10 ^ (d + 1) := by
  have hlen : (Nat.digits 10 n).length ≤ d :=
    (Nat.digits_length_le_iff (by decide) n).mpr hn
  have hr : rev10 n < 10 ^ (Nat.digits 10 n).length := by
    unfold rev10
    rw [← List.length_reverse]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro x hx
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
  have hpow : 10 ^ (Nat.digits 10 n).length ≤ 10 ^ d := by
    gcongr
    decide
  have hr' := hr.trans_le hpow
  rw [lychrelStep, pow_succ]
  omega

private theorem iterate_growth (n : ℕ) (hn : 0 < n) (k : ℕ) :
    n + k ≤ lychrelStep^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hp : 0 < lychrelStep^[k] n := by omega
      have hstep := step_increases hp
      omega

/-- Every positive reverse-and-add orbit reaches a multiple of eleven. -/
private theorem eventually_dvd_eleven (n : ℕ) (hn : 0 < n) :
    ∃ j : ℕ, 11 ∣ lychrelStep^[j] n := by
  let d := (Nat.digits 10 n).length
  by_cases hd : Even d
  · exact ⟨1, by simpa using step_dvd_eleven_of_even_length n hd⟩
  · classical
    have hnlt : n < 10 ^ d := (Nat.digits_length_le_iff (by decide) n).mp le_rfl
    have hex : ∃ k : ℕ, 10 ^ d ≤ lychrelStep^[k] n :=
      ⟨10 ^ d, (Nat.le_add_left _ _).trans (iterate_growth n hn _)⟩
    have hkp := Nat.find_spec hex
    have hkne : Nat.find hex ≠ 0 := by
      intro hk0
      rw [hk0, Function.iterate_zero_apply] at hkp
      exact hnlt.not_ge hkp
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    have hlt : lychrelStep^[j] n < 10 ^ d :=
      Nat.lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
    have hlo : 10 ^ d ≤ lychrelStep^[j+1] n := by rwa [hj] at hkp
    have hhi : lychrelStep^[j+1] n < 10 ^ (d + 1) := by
      rw [Function.iterate_succ_apply']
      exact step_width_bound hlt
    have hlen : (Nat.digits 10 (lychrelStep^[j+1] n)).length = d + 1 :=
      le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr hhi)
        (Nat.succ_le_of_lt ((Nat.lt_digits_length_iff (by decide) _).mpr hlo))
    refine ⟨j + 2, ?_⟩
    rw [show j + 2 = (j+1).succ by omega, Function.iterate_succ_apply']
    apply step_dvd_eleven_of_even_length
    rw [hlen, Nat.even_add_one]
    exact hd

private theorem iterate_hit_of_check (f : ℕ → ℕ) (hit : ℕ → Bool) (k n : ℕ)
    (h : Nat.rec hit (fun _ rec x ↦ hit x || rec (f x)) k n = true) :
    ∃ j : ℕ, hit (f^[j] n) = true := by
  induction k generalizing n with
  | zero => exact ⟨0, h⟩
  | succ k ih =>
    change (hit n || Nat.rec hit (fun _ rec x ↦ hit x || rec (f x)) k (f n)) = true at h
    cases hh : hit n
    · rw [hh, Bool.false_or] at h
      obtain ⟨j, hj⟩ := ih (f n) h
      exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩
    · exact ⟨0, hh⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem verified_prefix_block (h : Fin 7) :
    let hit := fun n ↦ decide (rev10 n = n ∨ n = 13783 ∨ n = 17787)
    ∀ r : Fin 100, 100 * h.val + r.val ≤ 698 →
      Nat.rec hit (fun _ rec n ↦ hit n || rec (lychrelStep n)) 24
        (11 * (100 * h.val + r.val)) = true := by
  fin_cases h <;> decide +kernel

private theorem verified_prefix (n : ℕ) (hn : n ≤ 7688) (hd : 11 ∣ n) :
    ∃ k : ℕ,
      let x := lychrelStep^[k] n
      IsPalindrome10 x ∨ x = 13783 ∨ x = 17787 := by
  let m := n / 11
  have hm : 11 * m = n := Nat.mul_div_cancel' hd
  have hmle : m ≤ 698 := by omega
  let hit := fun x ↦ decide (rev10 x = x ∨ x = 13783 ∨ x = 17787)
  have hcheck : Nat.rec hit (fun _ rec x ↦ hit x || rec (lychrelStep x)) 24 n = true := by
    have hq : m / 100 < 7 := by omega
    have hr := Nat.mod_lt m (by decide : 0 < 100)
    have hmod : 100 * (m / 100) + m % 100 = m := Nat.div_add_mod m 100
    simpa only [hmod, hm] using
      (verified_prefix_block ⟨m / 100, hq⟩ ⟨m % 100, hr⟩) (by dsimp; omega)
  obtain ⟨k, hk⟩ := iterate_hit_of_check lychrelStep hit 24 n hcheck
  refine ⟨k, ?_⟩
  change rev10 (lychrelStep^[k] n) = lychrelStep^[k] n ∨
    lychrelStep^[k] n = 13783 ∨ lychrelStep^[k] n = 17787
  exact of_decide_eq_true hk

private theorem eventually_palindrome_of_iterate {n i : ℕ}
    (h : ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep^[i] n))) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + i, by simpa only [Function.iterate_add_apply] using hk⟩

/-- Positive-time return for palindromic multiples of eleven whose doubling has a carry. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 11 ∣ n → IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n))

/-- A palindrome on the remaining orbit from the fourth iterate of 196. -/
def H2 : Prop :=
  ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] 13783)

/-- A palindrome on the remaining orbit from the third iterate of 879. -/
def H3 : Prop :=
  ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] 17787)

/-- Larger multiples of eleven with a carry, outside the two identified orbit
tails and without a smaller predecessor or an equal-step start in this domain. -/
def H4 : Prop :=
  ∀ n : ℕ, 7688 < n → 11 ∣ n → ¬ IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    n ≠ 13783 → n ≠ 17787 → lychrelStep n ≠ 13783 → lychrelStep n ≠ 17787 →
    (∀ m : ℕ, 0 < m → m < n → 11 ∣ m →
      lychrelStep m ≠ n ∧ lychrelStep m ≠ lychrelStep n) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → H3 → H4 → type_of% @LychrelNumbers.no_lychrel_numbers_base10 := by
  intro hreturn h196 h879 hlarge
  unfold H2 at h196
  unfold H3 at h879
  classical
  have after_step (m : ℕ) (hm : 0 < m) (hm₁₁ : 11 ∣ m)
      (h : ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] m)) :
      ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep m)) := by
    by_cases hpal : IsPalindrome10 m
    · by_cases hcarry : ∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 m)
          (Nat.digits 10 m).reverse, 10 ≤ d
      · exact hreturn m hm hm₁₁ hpal hcarry
      · have hh := no_carry m hm (fun d hd => lt_of_not_ge (fun hg => hcarry ⟨d, hd, hg⟩))
        exact ⟨0, hh⟩
    · obtain ⟨k, hk⟩ := h
      cases k with
      | zero => exact (hpal hk).elim
      | succ k => exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩
  have hits_eleven : ∀ n : ℕ, 0 < n → 11 ∣ n →
      ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hn₁₁
      by_cases hsmall : n ≤ 7688
      · obtain ⟨j, hj | hj | hj⟩ := verified_prefix n hsmall hn₁₁
        · exact ⟨j, hj⟩
        · exact eventually_palindrome_of_iterate (hj.symm ▸ h196)
        · exact eventually_palindrome_of_iterate (hj.symm ▸ h879)
      by_cases hpal : IsPalindrome10 n
      · exact ⟨0, hpal⟩
      by_cases hcarry : ∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n)
          (Nat.digits 10 n).reverse, 10 ≤ d
      · by_cases hnA : n = 13783
        · simpa only [hnA] using h196
        by_cases hnB : n = 17787
        · simpa only [hnB] using h879
        by_cases hstepA : lychrelStep n = 13783
        · exact eventually_palindrome_of_iterate (i := 1)
            (by simpa only [Function.iterate_one, hstepA] using h196)
        by_cases hstepB : lychrelStep n = 17787
        · exact eventually_palindrome_of_iterate (i := 1)
            (by simpa only [Function.iterate_one, hstepB] using h879)
        by_cases hseed : ∀ m : ℕ, 0 < m → m < n → 11 ∣ m →
            lychrelStep m ≠ n ∧ lychrelStep m ≠ lychrelStep n
        · exact hlarge n (by omega) hn₁₁ hpal hcarry hnA hnB hstepA hstepB hseed
        · push Not at hseed
          obtain ⟨m, hm, hmn, hm₁₁, he⟩ := hseed
          have hafter := after_step m hm hm₁₁ (ih m hmn hm hm₁₁)
          by_cases hnext : lychrelStep m = n
          · simpa only [hnext] using hafter
          · apply eventually_palindrome_of_iterate (i := 1)
            simpa only [he hnext, Function.iterate_one] using hafter
      · have hh := no_carry n hn (fun d hd => lt_of_not_ge (fun hg => hcarry ⟨d, hd, hg⟩))
        exact ⟨1, by simpa only [Function.iterate_one] using hh⟩
  apply eventually_palindrome_base10.mp
  intro n hn
  obtain ⟨j, hj⟩ := eventually_dvd_eleven n hn
  have hg := iterate_growth n hn j
  exact eventually_palindrome_of_iterate (hits_eleven (lychrelStep^[j] n) (by omega) hj)

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2

import OMAStatements.S_oeis_a185104

-- Reduction oeis-a185104.R1 of A185104: Primes with property that each swapping any pair of digits also gives a prime.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1, H2: primality of the repunits R19 and R23 (certificate work).
-- H3: the core: every term in the range is a repunit. Every digit of a term must be 1, 3, 7 or 9
-- (swap it into the units place); an exhaustive search finds no non-repunit term with 5 to 13 digits.
-- main: from H1..H3, the remaining repunits with 5 to 23 digits are composite.

namespace OMA.R_oeis_a185104_R1

open OMA.S_oeis_a185104

def H1 : Prop := (repunit 19).Prime

def H2 : Prop := (repunit 23).Prime

def H3 : Prop := ∀ n : ℕ, 3911 < n → n ≤ repunit 23 → IsTerm n → ∃ k : ℕ, n = repunit k

lemma repunit_mono {a b : ℕ} (h : a ≤ b) : repunit a ≤ repunit b :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1)

lemma digits_repunit (k : ℕ) : Nat.digits 10 (repunit k) = List.replicate k 1 := by
  have h : repunit k = Nat.ofDigits 10 (List.replicate k 1) := by
    induction k with
    | zero => simp [repunit]
    | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ← ih]
      unfold repunit
      have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have h9 : 9 ∣ 10 ^ k - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow 10 1 k
      obtain ⟨c, hc⟩ := h9
      have e1 : 10 ^ (k + 1) - 1 = 9 * (10 * c + 1) := by
        rw [pow_succ]; omega
      rw [hc, e1, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
      ring
  rw [h, Nat.digits_ofDigits _ (by norm_num)]
  · intro l hl
    rw [List.eq_of_mem_replicate hl]; norm_num
  · intro hne
    rw [List.getLast_replicate]; norm_num

lemma isTerm_repunit {k : ℕ} (hk : 2 ≤ k) (hp : (repunit k).Prime) : IsTerm (repunit k) := by
  refine ⟨hp, by rw [digits_repunit]; simpa using hk, ?_⟩
  intro i j
  have : swapDigits (repunit k) i j = repunit k := by
    unfold swapDigits
    conv_rhs => rw [← Nat.ofDigits_digits 10 (repunit k)]
    congr 1
    apply List.ext_get
    · simp
    · intro m h1 h2
      have hmem : ∀ x ∈ Nat.digits 10 (repunit k), x = 1 := by
        rw [digits_repunit]; intro x hx; exact List.eq_of_mem_replicate hx
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _)]
  rw [this]; exact hp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a185104.main := by
  intro h1 h2 h3
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlo, hhi, hn⟩
    obtain ⟨k, rfl⟩ := h3 n hlo hhi hn
    have hp := hn.1
    have k5 : 5 ≤ k := by
      by_contra hk
      have := repunit_mono (show k ≤ 4 by omega)
      have h4 : repunit 4 = 1111 := by norm_num [repunit]
      omega
    have k23 : k ≤ 23 := by
      by_contra hk
      have := repunit_mono (show 24 ≤ k by omega)
      have h24 : repunit 24 = 111111111111111111111111 := by norm_num [repunit]
      have h23 : repunit 23 = 11111111111111111111111 := by norm_num [repunit]
      omega
    interval_cases k <;> first
      | (left; rfl)
      | (right; rfl)
      | (exfalso; revert hp; norm_num [repunit])
  · rintro (rfl | rfl)
    · refine ⟨by norm_num [repunit], repunit_mono (by norm_num), isTerm_repunit (by norm_num) h1⟩
    · refine ⟨by norm_num [repunit], le_refl _, isTerm_repunit (by norm_num) h2⟩

end OMA.R_oeis_a185104_R1

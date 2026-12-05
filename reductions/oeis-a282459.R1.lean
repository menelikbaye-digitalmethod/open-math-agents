import OMAStatements.S_oeis_a282459

/-!
Reduction oeis-a282459.R1 of A282459 (for n > 52 some 2n + 1 - 2^k, k > 0, is composite).

Covering-congruence step. Put N = 2n + 1 >= 107. For a prime p <= 19 and 1 <= k <= 6 we have
2^k + p < 107 <= N, so if N = 2^k (mod p) then p divides N - 2^k > p and N - 2^k is composite.
The residues 2^k mod p (1 <= k <= 6) cover every class mod 3 and mod 5 except 0, and
[1, 2, 4] mod 7, [2, 4, 5, 8, 9, 10] mod 11, [2, 3, 4, 6, 8, 12] mod 13, [2, 4, 8, 13, 15, 16] mod 17,
[2, 4, 7, 8, 13, 16] mod 19. This proves the conjecture for every n except those with 15 | N and N in the
remaining classes mod 7, 11, 13, 17 and 19 (about 0.41% of all n). Those are left as H1
(N = 0 or 3 mod 7) and H2 (N = 5 or 6 mod 7).
-/

namespace OMA.R_oeis_a282459_R1

/-- Remaining classes with 2n + 1 = 0 or 3 (mod 7). -/
def H1 : Prop := ∀ n : ℕ, 52 < n → (2 * n + 1) % 15 = 0 → ((2 * n + 1) % 7 = 0 ∨ (2 * n + 1) % 7 = 3) →
      ((2 * n + 1) % 11 = 0 ∨ (2 * n + 1) % 11 = 1 ∨ (2 * n + 1) % 11 = 3 ∨ (2 * n + 1) % 11 = 6 ∨ (2 * n + 1) % 11 = 7) →
      ((2 * n + 1) % 13 = 0 ∨ (2 * n + 1) % 13 = 1 ∨ (2 * n + 1) % 13 = 5 ∨ (2 * n + 1) % 13 = 7 ∨ (2 * n + 1) % 13 = 9 ∨ (2 * n + 1) % 13 = 10 ∨ (2 * n + 1) % 13 = 11) →
      ((2 * n + 1) % 17 = 0 ∨ (2 * n + 1) % 17 = 1 ∨ (2 * n + 1) % 17 = 3 ∨ (2 * n + 1) % 17 = 5 ∨ (2 * n + 1) % 17 = 6 ∨ (2 * n + 1) % 17 = 7 ∨ (2 * n + 1) % 17 = 9 ∨ (2 * n + 1) % 17 = 10 ∨ (2 * n + 1) % 17 = 11 ∨ (2 * n + 1) % 17 = 12 ∨ (2 * n + 1) % 17 = 14) →
      ((2 * n + 1) % 19 = 0 ∨ (2 * n + 1) % 19 = 1 ∨ (2 * n + 1) % 19 = 3 ∨ (2 * n + 1) % 19 = 5 ∨ (2 * n + 1) % 19 = 6 ∨ (2 * n + 1) % 19 = 9 ∨ (2 * n + 1) % 19 = 10 ∨ (2 * n + 1) % 19 = 11 ∨ (2 * n + 1) % 19 = 12 ∨ (2 * n + 1) % 19 = 14 ∨ (2 * n + 1) % 19 = 15 ∨ (2 * n + 1) % 19 = 17 ∨ (2 * n + 1) % 19 = 18) →
      ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

/-- Remaining classes with 2n + 1 = 5 or 6 (mod 7). -/
def H2 : Prop := ∀ n : ℕ, 52 < n → (2 * n + 1) % 15 = 0 → ((2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) →
      ((2 * n + 1) % 11 = 0 ∨ (2 * n + 1) % 11 = 1 ∨ (2 * n + 1) % 11 = 3 ∨ (2 * n + 1) % 11 = 6 ∨ (2 * n + 1) % 11 = 7) →
      ((2 * n + 1) % 13 = 0 ∨ (2 * n + 1) % 13 = 1 ∨ (2 * n + 1) % 13 = 5 ∨ (2 * n + 1) % 13 = 7 ∨ (2 * n + 1) % 13 = 9 ∨ (2 * n + 1) % 13 = 10 ∨ (2 * n + 1) % 13 = 11) →
      ((2 * n + 1) % 17 = 0 ∨ (2 * n + 1) % 17 = 1 ∨ (2 * n + 1) % 17 = 3 ∨ (2 * n + 1) % 17 = 5 ∨ (2 * n + 1) % 17 = 6 ∨ (2 * n + 1) % 17 = 7 ∨ (2 * n + 1) % 17 = 9 ∨ (2 * n + 1) % 17 = 10 ∨ (2 * n + 1) % 17 = 11 ∨ (2 * n + 1) % 17 = 12 ∨ (2 * n + 1) % 17 = 14) →
      ((2 * n + 1) % 19 = 0 ∨ (2 * n + 1) % 19 = 1 ∨ (2 * n + 1) % 19 = 3 ∨ (2 * n + 1) % 19 = 5 ∨ (2 * n + 1) % 19 = 6 ∨ (2 * n + 1) % 19 = 9 ∨ (2 * n + 1) % 19 = 10 ∨ (2 * n + 1) % 19 = 11 ∨ (2 * n + 1) % 19 = 12 ∨ (2 * n + 1) % 19 = 14 ∨ (2 * n + 1) % 19 = 15 ∨ (2 * n + 1) % 19 = 17 ∨ (2 * n + 1) % 19 = 18) →
      ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

lemma wit {n k p : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (hb : 2 ^ k + p < 2 * n + 1)
    (hmod : (2 * n + 1) % p = 2 ^ k % p) :
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k) := by
  have hle : 2 ^ k ≤ 2 * n + 1 := by omega
  have hd : p ∣ 2 * n + 1 - 2 ^ k := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  refine ⟨k, hk, by omega, by omega, fun hpr => ?_⟩
  rcases hpr.eq_one_or_self_of_dvd p hd with h | h <;> omega

lemma cover {n p r : ℕ} (hn : 52 < n) (hp : 2 ≤ p) (hpb : p ≤ 41) (hr : (2 * n + 1) % p = r)
    (h : ∃ k, k < 7 ∧ 0 < k ∧ r = 2 ^ k % p) :
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k) := by
  obtain ⟨k, hk7, hk0, hkr⟩ := h
  have h64 : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact wit hk0 hp (by norm_num at h64; omega) (hr.trans hkr)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282459.main := by
  intro h1 h2 n hn
  have c3 : (∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) ∨ ((2 * n + 1) % 3 = 0) := by
    have hlt := Nat.mod_lt (2 * n + 1) (show 0 < 3 by norm_num)
    generalize hr : (2 * n + 1) % 3 = r at hlt ⊢
    interval_cases r <;> first
      | (right; decide)
      | exact Or.inl (cover hn (by norm_num) (by norm_num) hr (by decide))
  have c5 : (∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) ∨ ((2 * n + 1) % 5 = 0) := by
    have hlt := Nat.mod_lt (2 * n + 1) (show 0 < 5 by norm_num)
    generalize hr : (2 * n + 1) % 5 = r at hlt ⊢
    interval_cases r <;> first
      | (right; decide)
      | exact Or.inl (cover hn (by norm_num) (by norm_num) hr (by decide))
  have c7 : (∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) ∨ ((2 * n + 1) % 7 = 0 ∨ (2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) := by
    have hlt := Nat.mod_lt (2 * n + 1) (show 0 < 7 by norm_num)
    generalize hr : (2 * n + 1) % 7 = r at hlt ⊢
    interval_cases r <;> first
      | (right; decide)
      | exact Or.inl (cover hn (by norm_num) (by norm_num) hr (by decide))
  have c11 : (∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) ∨ ((2 * n + 1) % 11 = 0 ∨ (2 * n + 1) % 11 = 1 ∨ (2 * n + 1) % 11 = 3 ∨ (2 * n + 1) % 11 = 6 ∨ (2 * n + 1) % 11 = 7) := by
    have hlt := Nat.mod_lt (2 * n + 1) (show 0 < 11 by norm_num)
    generalize hr : (2 * n + 1) % 11 = r at hlt ⊢
    interval_cases r <;> first
      | (right; decide)
      | exact Or.inl (cover hn (by norm_num) (by norm_num) hr (by decide))
  have c13 : (∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) ∨ ((2 * n + 1) % 13 = 0 ∨ (2 * n + 1) % 13 = 1 ∨ (2 * n + 1) % 13 = 5 ∨ (2 * n + 1) % 13 = 7 ∨ (2 * n + 1) % 13 = 9 ∨ (2 * n + 1) % 13 = 10 ∨ (2 * n + 1) % 13 = 11) := by
    have hlt := Nat.mod_lt (2 * n + 1) (show 0 < 13 by norm_num)
    generalize hr : (2 * n + 1) % 13 = r at hlt ⊢
    interval_cases r <;> first
      | (right; decide)
      | exact Or.inl (cover hn (by norm_num) (by norm_num) hr (by decide))
  have c17 : (∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) ∨ ((2 * n + 1) % 17 = 0 ∨ (2 * n + 1) % 17 = 1 ∨ (2 * n + 1) % 17 = 3 ∨ (2 * n + 1) % 17 = 5 ∨ (2 * n + 1) % 17 = 6 ∨ (2 * n + 1) % 17 = 7 ∨ (2 * n + 1) % 17 = 9 ∨ (2 * n + 1) % 17 = 10 ∨ (2 * n + 1) % 17 = 11 ∨ (2 * n + 1) % 17 = 12 ∨ (2 * n + 1) % 17 = 14) := by
    have hlt := Nat.mod_lt (2 * n + 1) (show 0 < 17 by norm_num)
    generalize hr : (2 * n + 1) % 17 = r at hlt ⊢
    interval_cases r <;> first
      | (right; decide)
      | exact Or.inl (cover hn (by norm_num) (by norm_num) hr (by decide))
  have c19 : (∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
        ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) ∨ ((2 * n + 1) % 19 = 0 ∨ (2 * n + 1) % 19 = 1 ∨ (2 * n + 1) % 19 = 3 ∨ (2 * n + 1) % 19 = 5 ∨ (2 * n + 1) % 19 = 6 ∨ (2 * n + 1) % 19 = 9 ∨ (2 * n + 1) % 19 = 10 ∨ (2 * n + 1) % 19 = 11 ∨ (2 * n + 1) % 19 = 12 ∨ (2 * n + 1) % 19 = 14 ∨ (2 * n + 1) % 19 = 15 ∨ (2 * n + 1) % 19 = 17 ∨ (2 * n + 1) % 19 = 18) := by
    have hlt := Nat.mod_lt (2 * n + 1) (show 0 < 19 by norm_num)
    generalize hr : (2 * n + 1) % 19 = r at hlt ⊢
    interval_cases r <;> first
      | (right; decide)
      | exact Or.inl (cover hn (by norm_num) (by norm_num) hr (by decide))
  rcases c3 with g | e3
  · exact g
  rcases c5 with g | e5
  · exact g
  rcases c7 with g | e7
  · exact g
  rcases c11 with g | e11
  · exact g
  rcases c13 with g | e13
  · exact g
  rcases c17 with g | e17
  · exact g
  rcases c19 with g | e19
  · exact g
  have e15 : (2 * n + 1) % 15 = 0 := by omega
  rcases e7 with e | e | e | e
  · exact h1 n hn e15 (Or.inl e) e11 e13 e17 e19
  · exact h1 n hn e15 (Or.inr e) e11 e13 e17 e19
  · exact h2 n hn e15 (Or.inl e) e11 e13 e17 e19
  · exact h2 n hn e15 (Or.inr e) e11 e13 e17 e19

end OMA.R_oeis_a282459_R1

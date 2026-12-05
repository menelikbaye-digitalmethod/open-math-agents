import OMAStatements.S_oeis_a265437

/-!
The maximum prime digit product exists as soon as some prime has the required
digit sum. Prove a small prefix with explicit prime witnesses, then split the
remaining surjectivity claim at the upper bound for the explicit threshold in
Jens Lehmann, "An Explicit Surjectivity Threshold for Digit Sums of Primes"
(https://arxiv.org/abs/2606.04677).
-- Credit: @perturbedmuffin
-/

namespace OMA.R_oeis_a265437_R1

open OMA.S_oeis_a265437

private theorem prod_le_pow_sum (digits : List ℕ) : digits.prod ≤ 2^digits.sum := by
  induction digits with
  | nil => simp
  | cons d digits ih =>
    simpa only [List.prod_cons, List.sum_cons, pow_add] using
      (Nat.mul_le_mul d.lt_two_pow_self.le ih)

private theorem maxProduct_iff (n : ℕ) :
    A137269Pos n ↔ ∃ p : ℕ, p.Prime ∧ ds p = n := by
  constructor
  · rintro ⟨p, hp, hsum, _⟩
    exact ⟨p, hp, hsum⟩
  · rintro ⟨p, hp, hsum⟩
    classical
    let attained (d : ℕ) := ∃ q : ℕ, q.Prime ∧ ds q = n ∧ dp q = d
    have productBound (q : ℕ) (h : ds q = n) : dp q ≤ 2^n := by
      rw [← h]
      exact prod_le_pow_sum (Nat.digits 10 q)
    have hex : attained (dp p) := ⟨p, hp, hsum, rfl⟩
    obtain ⟨q, hq, hqsum, hqmax⟩ := Nat.findGreatest_spec (productBound p hsum) hex
    refine ⟨q, hq, hqsum, ?_⟩
    intro r hr hrsum
    rw [hqmax]
    exact Nat.le_findGreatest (productBound r hrsum) (show attained (dp r) from ⟨r, hr, hrsum, rfl⟩)

private theorem checkedPrefix (n : ℕ) (hn : 4 < n) (hi : n < 63) (h3 : ¬ 3 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ ds p = n := by
  interval_cases n <;> try exact (h3 (by decide)).elim
  · exact ⟨5, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨17, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨29, by norm_num, by decide⟩
  · exact ⟨67, by norm_num, by decide⟩
  · exact ⟨59, by norm_num, by decide⟩
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨89, by norm_num, by decide⟩
  · exact ⟨199, by norm_num, by decide⟩
  · exact ⟨389, by norm_num, by decide⟩
  · exact ⟨499, by norm_num, by decide⟩
  · exact ⟨599, by norm_num, by decide⟩
  · exact ⟨997, by norm_num, by decide⟩
  · exact ⟨1889, by norm_num, by decide⟩
  · exact ⟨1999, by norm_num, by decide⟩
  · exact ⟨2999, by norm_num, by decide⟩
  · exact ⟨4999, by norm_num, by decide⟩
  · exact ⟨6899, by norm_num, by decide⟩
  · exact ⟨17989, by norm_num, by decide⟩
  · exact ⟨8999, by norm_num, by decide⟩
  · exact ⟨29989, by norm_num, by decide⟩
  · exact ⟨39989, by norm_num, by decide⟩
  · exact ⟨49999, by norm_num, by decide⟩
  · exact ⟨59999, by norm_num, by decide⟩
  · exact ⟨79999, by norm_num, by decide⟩
  · exact ⟨98999, by norm_num, by decide⟩
  · exact ⟨199999, by norm_num, by decide⟩
  · exact ⟨389999, by norm_num, by decide⟩
  · exact ⟨598999, by norm_num, by decide⟩
  · exact ⟨599999, by norm_num, by decide⟩
  · exact ⟨799999, by norm_num, by decide⟩
  · exact ⟨989999, by norm_num, by decide⟩
  · exact ⟨2998999, by norm_num, by decide⟩
  · exact ⟨2999999, by norm_num, by decide⟩
  · exact ⟨4999999, by norm_num, by decide⟩
  · exact ⟨6999899, by norm_num, by decide⟩
  · exact ⟨8989999, by norm_num, by decide⟩
  · exact ⟨9899999, by norm_num, by decide⟩

/-- The admissible digit sums between the verified prefix and the analytic tail. -/
def H1 : Prop :=
  ∀ n : ℕ, 63 ≤ n → n < 177843590339381623423137292296355 → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ ds p = n

/-- The analytic tail, at the published upper bound for the threshold. -/
def H2 : Prop :=
  ∀ n : ℕ, 177843590339381623423137292296355 ≤ n → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ ds p = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265437.main := by
  intro finite tail n _ h3 _ hn
  apply (maxProduct_iff n).mpr
  by_cases hi : n < 63
  · exact checkedPrefix n hn hi h3
  · by_cases ht : n < 177843590339381623423137292296355
    · exact finite n (Nat.le_of_not_gt hi) ht h3
    · exact tail n (Nat.le_of_not_gt ht) h3

end OMA.R_oeis_a265437_R1

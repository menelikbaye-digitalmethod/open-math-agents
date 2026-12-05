import OMAStatements.S_oeis_a163511

/-!
The binary construction follows Karttunen's A365801 and A365802, and the modular
approach in PRs #148109/#148119. The odd-base normalization was discussed by ordinarybob.
The last two set bits and the leading gap give the proven base families in H2.
-/
namespace OMA.R_oeis_a163511_R2
open OMA.S_oeis_a163511

/-- The residual odd prime exponent and odd base, with all solved families removed. -/
def H1 : Prop := ∀ p u j y : ℕ, p.Prime → 5 ≤ p → 3 ≤ u → Odd u →
    (∀ s w : ℕ, 2 ≤ s → u+1 ≠ 2^s*(2^(p-1)*w+1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2^s+1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2^s*v+1 → p ∣ s-1) →
    a ((2^j*u)^p) ≠ y^p

/-- The square, cube, concrete base families, and the bottom set-bit gap obstruction. -/
def H2 : Prop := ∀ p u j y : ℕ, p.Prime → Odd u → 0 < u →
    (p = 2 ∨ p = 3 ∨ u = 1 ∨
    (∃ s w : ℕ, 2 ≤ s ∧ u+1 = 2^s*(2^(p-1)*w+1)) ∨
    (∃ s : ℕ, 2 ≤ s ∧ u = 2^s+1) ∨
    (∃ s v : ℕ, 1 ≤ s ∧ Odd v ∧ u = 2^s*v+1 ∧ ¬p ∣ s-1)) → a ((2^j*u)^p) ≠ y^p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a163511.main := by
  classical
  intro residual families n k x hn hk hx he
  obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have ep (t : ℕ) : t^k = (t^v)^p := by rw [←pow_mul,Nat.mul_comm v p,←hv]
  rw [ep n,ep x] at he
  obtain ⟨j,u,hu,eu⟩ := Nat.exists_eq_two_pow_mul_odd (by positivity : n^v ≠ 0)
  rw [eu] at he
  have hu1 : 0 < u := by obtain ⟨a,ha⟩ := hu; omega
  by_cases solved : p = 2 ∨ p = 3 ∨ u = 1 ∨
    (∃ s w : ℕ, 2 ≤ s ∧ u+1 = 2^s*(2^(p-1)*w+1)) ∨
    (∃ s : ℕ, 2 ≤ s ∧ u = 2^s+1) ∨
    (∃ s v : ℕ, 1 ≤ s ∧ Odd v ∧ u = 2^s*v+1 ∧ ¬p ∣ s-1)
  · exact families p u j (x^v) hp hu hu1 solved he
  · push Not at solved
    obtain ⟨h2,h3,hu0,hm,hf,hg⟩ := solved
    have h5 : 5 ≤ p := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two h2; have := hp.two_le; omega
    have ge : 3 ≤ u := by obtain ⟨t,ht⟩ := hu; omega
    exact residual p u j (x^v) hp h5 ge hu hm hf hg he
end OMA.R_oeis_a163511_R2

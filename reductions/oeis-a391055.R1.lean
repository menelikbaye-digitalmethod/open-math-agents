import OMAStatements.S_oeis_a391055

/-!
Reduction oeis-a391055.R1 of A391055 (iterating x -> gpf(3x+1) reaches 2).

Write 3x+1 = q * c with q = gpf(3x+1). The cofactor c is never 3, since 3 does not divide
3x+1. If c is at least 4 then q is at most (3x+1)/4, which is below x for x at least 2, so
the orbit drops and strong induction applies. Only two density-zero families are left:
H1, where 3x+1 is itself prime (c = 1, x even), and H2, where 3x+1 is twice a prime
(c = 2, x = 3 mod 4).

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a391055_R1

open OMA.S_oeis_a391055

/-- Starts x for which 3x+1 is prime. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x → (3 * x + 1).Prime → ∃ k : ℕ, f^[k] x = 2

/-- Starts x for which 3x+1 is twice a prime. -/
def H2 : Prop := ∀ x : ℕ, 1 ≤ x → x % 2 = 1 → ((3 * x + 1) / 2).Prime →
  ∃ k : ℕ, f^[k] x = 2

lemma gpf_spec (m : ℕ) (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image m.primeFactors id hne
  have hsup : gpf m = a := by
    unfold gpf
    exact le_antisymm (Finset.sup_le fun b hb => hmax b hb) (Finset.le_sup (f := id) ha)
  rw [hsup]
  have := Nat.mem_primeFactors.mp ha
  exact ⟨this.1, this.2.1⟩

lemma f_one : f 1 = 2 := by
  unfold f gpf
  have h4 : (3 * 1 + 1 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  simp

lemma f_cases (x : ℕ) (hx : 2 ≤ x) :
    (3 * x + 1).Prime ∨ (x % 2 = 1 ∧ ((3 * x + 1) / 2).Prime) ∨ (1 ≤ f x ∧ f x < x) := by
  obtain ⟨hq, hdvd⟩ := gpf_spec (3 * x + 1) (by omega)
  have hf : f x = gpf (3 * x + 1) := rfl
  rw [hf]
  obtain ⟨c, hc⟩ := hdvd
  set q := gpf (3 * x + 1)
  have q2 := hq.two_le
  have hc3 : c ≠ 3 := by
    rintro rfl
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  rcases (show c = 1 ∨ c = 2 ∨ 4 ≤ c by omega) with h | h | h
  · left
    subst h
    rw [hc, mul_one]
    exact hq
  · right; left
    subst h
    have hq' : (3 * x + 1) / 2 = q := by omega
    refine ⟨by omega, ?_⟩
    rw [hq']
    exact hq
  · right; right
    refine ⟨by omega, ?_⟩
    have : q * 4 ≤ q * c := Nat.mul_le_mul_left q h
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391055.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases (show x = 1 ∨ 2 ≤ x by omega) with rfl | hx2
    · exact ⟨1, by simp [f_one]⟩
    rcases f_cases x hx2 with hp | ⟨hodd, hp⟩ | ⟨hlo, hlt⟩
    · exact h1 x hx hp
    · exact h2 x hx hodd hp
    · obtain ⟨k, hk⟩ := ih (f x) hlt hlo
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

end OMA.R_oeis_a391055_R1

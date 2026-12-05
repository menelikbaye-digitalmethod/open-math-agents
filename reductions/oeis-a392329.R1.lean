import OMAStatements.S_oeis_a392329

/-!
Reduction oeis-a392329.R1 of A392329 (iterating x -> gpf(6x+1) reaches 13 or 47).

Write 6x+1 = q * c with q = gpf(6x+1). The cofactor c divides 6x+1, so it is prime to 6:
either c = 1, c = 5, or c is at least 7. In the last case q is at most (6x+1)/7, which is
below x, so the orbit drops and strong induction applies. Only two density-zero families of
starts are left: H1, where 6x+1 is prime, and H2, where 6x+1 is five times a prime.

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a392329_R1

open OMA.S_oeis_a392329

/-- Starts x for which 6x+1 is prime. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → (6 * x + 1).Prime → ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47

/-- Starts x for which 6x+1 is five times a prime. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → (6 * x + 1) % 5 = 0 → ((6 * x + 1) / 5).Prime →
  ∃ k : ℕ, g^[k] x = 13 ∨ g^[k] x = 47

lemma gpf_spec (m : ℕ) (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image m.primeFactors id hne
  have hsup : gpf m = a := by
    unfold gpf
    exact le_antisymm (Finset.sup_le fun b hb => hmax b hb) (Finset.le_sup (f := id) ha)
  rw [hsup]
  have := Nat.mem_primeFactors.mp ha
  exact ⟨this.1, this.2.1⟩

lemma g_cases (x : ℕ) (hx : 1 ≤ x) :
    (6 * x + 1).Prime ∨ ((6 * x + 1) % 5 = 0 ∧ ((6 * x + 1) / 5).Prime) ∨
      (1 ≤ g x ∧ g x < x) := by
  obtain ⟨hq, hdvd⟩ := gpf_spec (6 * x + 1) (by omega)
  have hg : g x = gpf (6 * x + 1) := rfl
  rw [hg]
  obtain ⟨c, hc⟩ := hdvd
  set q := gpf (6 * x + 1)
  have q2 := hq.two_le
  have hc2 : c % 2 = 1 := by
    rcases Nat.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      exfalso
      have : 6 * x + 1 = 2 * (q * t) := by rw [hc]; ring
      omega
    · omega
  have hc3 : c % 3 ≠ 0 := by
    intro h3
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h3
    subst ht
    have : 6 * x + 1 = 3 * (q * t) := by rw [hc]; ring
    omega
  rcases (show c = 1 ∨ c = 5 ∨ 7 ≤ c by omega) with h | h | h
  · left
    subst h
    rw [hc, mul_one]
    exact hq
  · right; left
    subst h
    have hq' : (6 * x + 1) / 5 = q := by omega
    refine ⟨by omega, ?_⟩
    rw [hq']
    exact hq
  · right; right
    refine ⟨by omega, ?_⟩
    have : q * 7 ≤ q * c := Nat.mul_le_mul_left q h
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392329.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases g_cases x hx with hp | ⟨h5, hp⟩ | ⟨hlo, hlt⟩
    · exact h1 x hx hp
    · exact h2 x hx h5 hp
    · obtain ⟨k, hk⟩ := ih (g x) hlt hlo
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

end OMA.R_oeis_a392329_R1

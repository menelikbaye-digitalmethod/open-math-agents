import OMAStatements.S_mo_322271

-- Reduction mo-322271.R1 of the ordered three-square conjecture.
-- Credit: @xyzzyy

namespace OMA.R_mo_322271_R1

open OMA.S_mo_322271

private theorem scale_rep (i : Fin 3) {p m : ℕ} (hp : p % 2 = 1)
    (h : Rep m (fun x y z => (![x, y, z] : Fin 3 → ℕ) i % 2 = m % 2)) :
    Rep (p ^ 2 * m)
      (fun x y z => (![x, y, z] : Fin 3 → ℕ) i % 2 = (p ^ 2 * m) % 2) := by
  obtain ⟨x, y, z, hxy, hyz, hsum, hpar⟩ := h
  have hmul (a : ℕ) : (p * a) % 2 = a % 2 := by
    rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod]
  have hm : (p ^ 2 * m) % 2 = m % 2 := by
    rw [pow_two, mul_assoc, hmul, hmul]
  refine ⟨p * x, p * y, p * z, Nat.mul_le_mul_left _ hxy, Nat.mul_le_mul_left _ hyz, ?_, ?_⟩
  · rw [← hsum]
    ring
  · have happ : (![p * x, p * y, p * z] : Fin 3 → ℕ) i =
        p * (![x, y, z] : Fin 3 → ℕ) i := by
      fin_cases i <;> rfl
    change (![p * x, p * y, p * z] : Fin 3 → ℕ) i % 2 = (p ^ 2 * m) % 2
    rw [happ, hmul, hm]
    exact hpar

private theorem odd_square_mod_four {p : ℕ} (hp : p % 2 = 1) : p ^ 2 % 4 = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases hmod with h | h <;> rw [h]

private theorem residual_form {n cutoff : ℕ} (hn : cutoff ^ 2 < n)
    (hs : ¬ Squarefree n)
    (hsmall : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → n / p ^ 2 ≤ cutoff) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ m ≤ cutoff ∧ Squarefree m ∧ n = p ^ 2 * m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, hd⟩ := hs
  have hd' : p ^ 2 ∣ n := by simpa only [pow_two] using hd
  let m := n / p ^ 2
  have hfac : n = p ^ 2 * m := by
    rw [mul_comm]
    exact (Nat.div_mul_cancel hd').symm
  have hmpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm
    simp [hm] at hfac
    omega
  have hmle : m ≤ cutoff := hsmall p hp hd'
  have hlp : cutoff < p ^ 2 := by
    by_contra! hp'
    have hle : n ≤ cutoff ^ 2 := by
      rw [hfac, pow_two cutoff]
      exact Nat.mul_le_mul hp' hmle
    omega
  refine ⟨p, m, hp, hmpos, hmle, ?_, hfac⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdq
  obtain ⟨v, hm⟩ := hdq
  have hv : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro he
    simp [he] at hm
    omega
  have heq : n = q ^ 2 * (p ^ 2 * v) := by
    rw [hfac, hm]
    ring
  have hquot : n / q ^ 2 = p ^ 2 * v :=
    Nat.div_eq_of_eq_mul_right (pow_pos hq.pos 2) heq
  have hb := hsmall q hq ⟨p ^ 2 * v, heq⟩
  have hpv : p ^ 2 ≤ p ^ 2 * v := by
    simpa using Nat.mul_le_mul_left (p ^ 2) (show 1 ≤ v by omega)
  exact (not_le_of_gt hlp) (hpv.trans (hquot ▸ hb))

/-- The three coordinate conditions for squarefree inputs above their original cutoffs. -/
def H1 : Prop :=
  ∀ (i : Fin 3) (n : ℕ), (![14617, 15618, 25582] : Fin 3 → ℕ) i < n →
    (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    Rep n (fun x y z => (![x, y, z] : Fin 3 → ℕ) i % 2 = n % 2)

/-- The finite nonsquarefree range left after removing large square-factor quotients. -/
def H2 : Prop :=
  ∀ (i : Fin 3) (n : ℕ), (![14617, 15618, 25582] : Fin 3 → ℕ) i < n →
    n ≤ ((![14617, 15618, 25582] : Fin 3 → ℕ) i) ^ 2 →
    (n % 4 = 1 ∨ n % 4 = 2) → ¬ Squarefree n →
    (∀ p : ℕ, p.Prime → p ^ 2 ∣ n → n / p ^ 2 ≤ (![14617, 15618, 25582] : Fin 3 → ℕ) i) →
    Rep n (fun x y z => (![x, y, z] : Fin 3 → ℕ) i % 2 = n % 2)

/-- Beyond the square of the cutoff, only families with a bounded squarefree cofactor remain. -/
def H3 : Prop :=
  ∀ (i : Fin 3) (p m : ℕ), p.Prime → 0 < m →
    m ≤ (![14617, 15618, 25582] : Fin 3 → ℕ) i → Squarefree m →
    ((![14617, 15618, 25582] : Fin 3 → ℕ) i) ^ 2 < p ^ 2 * m →
    ((p ^ 2 * m) % 4 = 1 ∨ (p ^ 2 * m) % 4 = 2) →
    Rep (p ^ 2 * m)
      (fun x y z => (![x, y, z] : Fin 3 → ℕ) i % 2 = (p ^ 2 * m) % 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_322271.main := by
  intro h1 h2 h3
  have all (i : Fin 3) (n : ℕ) (hn : (![14617, 15618, 25582] : Fin 3 → ℕ) i < n)
      (hmod : n % 4 = 1 ∨ n % 4 = 2) :
      Rep n (fun x y z => (![x, y, z] : Fin 3 → ℕ) i % 2 = n % 2) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hs : Squarefree n
      · exact h1 i n hn hmod hs
      by_cases hsmall : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n →
          n / p ^ 2 ≤ (![14617, 15618, 25582] : Fin 3 → ℕ) i
      · by_cases hfinite : n ≤ ((![14617, 15618, 25582] : Fin 3 → ℕ) i) ^ 2
        · exact h2 i n hn hfinite hmod hs hsmall
        · obtain ⟨p, m, hp, hm, hmle, hms, rfl⟩ :=
            residual_form (Nat.lt_of_not_ge hfinite) hs hsmall
          exact h3 i p m hp hm hmle hms (Nat.lt_of_not_ge hfinite) hmod
      push Not at hsmall
      obtain ⟨p, hp, hd, hlarge⟩ := hsmall
      have hp2 : p ≠ 2 := by
        intro he
        subst p
        have hzero : n % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
        omega
      have hpodd := hp.eq_two_or_odd.resolve_left hp2
      let m := n / p ^ 2
      have hmgt : (![14617, 15618, 25582] : Fin 3 → ℕ) i < m := hlarge
      have hmpos : 0 < m := by omega
      have hnfac : p ^ 2 * m = n := by
        rw [mul_comm]
        exact Nat.div_mul_cancel hd
      have hmlt : m < n := by
        calc
          m = 1 * m := by simp
          _ < p ^ 2 * m := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow (by decide) hp.one_lt) hmpos
          _ = n := hnfac
      have hm4 : m % 4 = n % 4 := by
        calc
          m % 4 = (p ^ 2 * m) % 4 := by
            rw [Nat.mul_mod, odd_square_mod_four hpodd, one_mul, Nat.mod_mod]
          _ = n % 4 := congrArg (· % 4) hnfac
      have hmres : m % 4 = 1 ∨ m % 4 = 2 := by rw [hm4]; exact hmod
      have hrep := scale_rep i hpodd (ih m hmlt hmgt hmres)
      rwa [hnfac] at hrep
  refine ⟨?_, ?_, ?_⟩
  · exact all 0
  · exact all 1
  · exact all 2

end OMA.R_mo_322271_R1

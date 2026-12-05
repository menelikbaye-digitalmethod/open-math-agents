import OMAStatements.S_mo_383495

/-!
# The Selmer trinomial in prime-power degree

For prime degree, use the prime itself, as in Geoff Robinson's argument
(https://mathoverflow.net/questions/383495#comment975858_383495).
More generally, in characteristic p each irreducible factor of
X^(p^k)-X-1 has degree dividing kp but not dividing k. This classifies
exactly when the prime underlying the degree is itself a witness.
-/

namespace OMA.R_mo_383495_R1

open Polynomial

theorem factor_degree {p k : ℕ} (hp : p.Prime) {g : (ZMod p)[X]}
    (hg : Irreducible g) (hd : g ∣ X^(p^k) - X - 1) :
    g.natDegree ∣ k*p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Irreducible g) := ⟨hg⟩
  let F := AdjoinRoot g
  let a : F := AdjoinRoot.root g
  let : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp inferInstance
  have hroot : a^(p^k) = a+1 := by
    have hh : aeval a (X^(p^k)-X-1 : (ZMod p)[X]) = 0 :=
      (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr hd)
    simpa [sub_sub, sub_eq_zero] using hh
  have step (j : ℕ) : a^((p^k)^j) = a+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, ← iterateFrobenius_def, map_add, map_natCast]
      simp [iterateFrobenius_def, hroot, Nat.cast_succ, add_comm, add_left_comm]
  apply hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
  rw [Nat.card_zmod, pow_mul]
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  simpa [a, sub_eq_zero] using (show a^((p^k)^p)=a by simpa using step p)

theorem factor_degree_not_dvd {p k : ℕ} (hp : p.Prime) {g : (ZMod p)[X]}
    (hg : Irreducible g) (hd : g ∣ X^(p^k) - X - 1) :
    ¬ g.natDegree ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro he
  have hx := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp he
  rw [Nat.card_zmod] at hx
  have h₁ : g ∣ 1 := by simpa using dvd_sub hx hd
  exact hg.not_isUnit (isUnit_of_dvd_one h₁)

theorem trinomial_degree {F : Type*} [Field F] {m : ℕ} (hm : 1 < m) :
    (X^m-X-1 : F[X]).natDegree = m := by
  have h₁ : (X^m-X : F[X]).natDegree = m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hm]
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact h₁
  · simp [h₁, Nat.zero_lt_of_lt hm]

theorem irreducible_of_factor_degrees {p k : ℕ} (hp : p.Prime) (hn : 1 < p^k)
    (h : ∀ d : ℕ, d ∣ k*p → ¬ d ∣ k → p^k ≤ d) :
    Irreducible (X^(p^k)-X-1 : (ZMod p)[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := X^(p^k)-X-1
  have hm : f.natDegree = p^k := trinomial_degree hn
  have hf : f ≠ 0 := by intro e; simp [e] at hm; omega
  obtain ⟨g,hg,hd⟩ := exists_irreducible_of_natDegree_pos (show 0 < f.natDegree by omega)
  have bound := h _ (factor_degree hp hg hd) (factor_degree_not_dvd hp hg hd)
  exact (associated_of_dvd_of_natDegree_le hd hf (by rwa [hm])).irreducible_iff.mp hg

theorem prime_degree {p : ℕ} (hp : p.Prime) : Irreducible (X^p-X-1 : (ZMod p)[X]) := by
  simpa using irreducible_of_factor_degrees (k := 1) hp (by simpa using hp.one_lt) (by
    intro d hd h1
    rw [one_mul, Nat.dvd_prime hp] at hd
    rcases hd with rfl | rfl
    · exact (h1 dvd_rfl).elim
    · simp)

theorem degree_four : Irreducible (X^4-X-1 : (ZMod 2)[X]) := by
  apply irreducible_of_factor_degrees (p := 2) (k := 2) Nat.prime_two (by decide)
  intro d hd h2
  by_contra! h
  exact (by decide : ∀ d < 4, d ∣ 4 → ¬ d ∣ 2 → False) d h hd h2

theorem mul_lt_pow {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k) : k*p < p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : 4 ≤ p^2 := by nlinarith
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  | succ k hk ih =>
    rw [pow_succ]
    calc
      (k+1)*p ≤ (k*p)*2 := by rw [Nat.add_mul, one_mul]; nlinarith
      _ < (p^k)*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (p^k)*p := Nat.mul_le_mul_left _ hp

theorem same_characteristic_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Irreducible (X^(p^k)-X-1 : (ZMod p)[X]) ↔ k = 1 ∨ (p = 2 ∧ k = 2) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hi
    have hdiv := factor_degree (k := k) hp hi dvd_rfl
    rw [trinomial_degree (one_lt_pow₀ hp.one_lt hk.ne')] at hdiv
    have hle := Nat.le_of_dvd (Nat.mul_pos hk hp.pos) hdiv
    by_cases h : 3 ≤ k
    · exact ((mul_lt_pow hp.two_le h).not_ge hle).elim
    · by_cases one : k = 1
      · exact Or.inl one
      · have two : k = 2 := by omega
        subst k
        exact Or.inr ⟨by nlinarith [hp.two_le], rfl⟩
  · rintro (rfl | ⟨rfl,rfl⟩)
    · simpa using prime_degree hp
    · exact degree_four

/-- For the remaining proper prime powers, a witness must use a different prime. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → 2 ≤ k → ¬ (p = 2 ∧ k = 2) →
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ 2*q < p^k*(p^k+3) ∧
      Irreducible (X^(p^k)-X-1 : (ZMod q)[X])

/-- Degrees with at least two distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ IsPrimePow n →
    ∃ q : ℕ, q.Prime ∧ 2*q < n*(n+3) ∧ Irreducible (X^n-X-1 : (ZMod q)[X])

theorem main : H1 → H2 → type_of% @OMA.S_mo_383495.main := by
  intro powers mixed n hn
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
    by_cases small : k = 1 ∨ (p = 2 ∧ k = 2)
    · refine ⟨p,hp,?_,(same_characteristic_iff hp hk).mpr small⟩
      rcases small with rfl | ⟨rfl,rfl⟩
      · simp only [pow_one]; nlinarith [hp.two_le]
      · decide
    · obtain ⟨q,hq,_,hb,hi⟩ := powers p k hp
        (by have hk1 : k ≠ 1 := fun e => small (Or.inl e); omega)
        (fun e => small (Or.inr e))
      exact ⟨q,hq,hb,hi⟩
  · exact mixed n hn h

end OMA.R_mo_383495_R1

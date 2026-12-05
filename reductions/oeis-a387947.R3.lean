import OMAStatements.S_oeis_a387947

/-!
Write two odd primes as 2b+1 and 2(b+a)+1. Their shifted squares differ
by 4a(2b+a), so a single pair works at m, 2m and 4m if m divides a(2b+a).
Only the smallest of these moduli at which an odd pair is needed sets the
size bound. A pair using 2 can serve at an odd modulus only.

At a multiple of 8 the half-gap must itself be even: if a is odd then
a(2b+a) is odd. Writing the half-gap as 2c gives difference 16c(b+c).
Consequently 8t and 16t for odd t have precisely the same divisibility
test, and the bound at 8t suffices for both.
-/

namespace OMA.R_oeis_a387947_R3

/-- At odd m with no collision using 2, find two odd primes by m. -/
def H1 : Prop :=
  ∀ m : ℕ, 25 < m → Odd m →
    (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) →
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+a)+1).Prime ∧
      2*(b+a)+1 ≤ m ∧ m ∣ a*(2*b+a)

/-- When 2 already provides a collision at m, an odd pair is first needed at 2m. -/
def H2 : Prop :=
  ∀ m : ℕ, 25 < m → Odd m →
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) →
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+a)+1).Prime ∧
      2*(b+a)+1 ≤ 2*m ∧ m ∣ a*(2*b+a)

/-- For multiples of eight use a gap of 4a. The first relevant modulus
is 8t for odd t and 16t for even t. -/
def H3 : Prop :=
  ∀ t : ℕ, 0 < t →
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧
      2*(b+2*a)+1 ≤ (if Odd t then 8 else 16)*t ∧ t ∣ a*(b+a)

lemma collision {n r s : ℕ} (hs : 2 ≤ s) (hlt : s < r)
    (hd : n ∣ (r-s) * (r+s-2)) : (r-1)^2 ≡ (s-1)^2 [MOD n] := by
  have hle : (s-1)^2 ≤ (r-1)^2 := Nat.pow_le_pow_left (by omega) _
  apply ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
  have factor : (r-1)^2 - (s-1)^2 = (r-s)*(r+s-2) := by
    rw [pow_two, pow_two, Nat.mul_self_sub_mul_self_eq, Nat.mul_comm]
    congr 1 <;> omega
  rwa [factor]

private theorem small_yes (n : ℕ) (hn : n ≤ 100) (hn₀ : 0 < n)
    (good : n ∉ ({1,2,4,9,25} : Finset ℕ)) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ n ∧ (r-1)^2 ≡ (s-1)^2 [MOD n] := by
  let witnesses : List (ℕ × ℕ) := [
    (0,0), (0,0), (0,0), (3,2), (0,0), (5,2), (5,3), (7,2),
    (7,3), (0,0), (7,5), (11,2), (5,3), (13,2), (11,5), (5,2),
    (7,3), (17,2), (13,7), (19,2), (7,5), (11,5), (13,11), (23,2),
    (11,3), (0,0), (17,11), (13,7), (11,5), (29,2), (17,5), (31,2),
    (7,3), (11,2), (19,17), (7,2), (13,7), (37,2), (23,17), (17,11),
    (17,5), (41,2), (11,5), (43,2), (13,11), (19,13), (29,19), (47,2),
    (11,3), (43,29), (29,23), (17,2), (17,11), (53,2), (13,7), (17,7),
    (17,13), (23,17), (31,29), (59,2), (17,5), (61,2), (41,23), (17,3),
    (11,7), (29,3), (29,17), (67,2), (19,17), (23,2), (13,3), (71,2),
    (19,7), (73,2), (47,29), (29,23), (23,17), (19,5), (17,11), (79,2),
    (17,5), (37,19), (43,41), (83,2), (11,5), (17,2), (47,41), (29,2),
    (29,17), (89,2), (19,13), (41,13), (29,19), (41,23), (53,43), (59,19),
    (11,3), (97,2), (43,29), (11,2), (29,23)]
  have verified : ∀ i : Fin 101, 0 < i.val → i.val ∉ ({1,2,4,9,25} : Finset ℕ) →
      let w := witnesses[i.val]!
      w.1.Prime ∧ w.2.Prime ∧ w.2 < w.1 ∧ w.1 ≤ i.val ∧ (w.1-1)^2 ≡ (w.2-1)^2 [MOD i.val] := by
    dsimp only [witnesses]
    decide +kernel
  exact ⟨_, _, verified ⟨n, by omega⟩ hn₀ good⟩

private theorem exceptions {n r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hlt : s < r) (hle : r ≤ n) (hm : (r-1)^2 ≡ (s-1)^2 [MOD n]) :
    n ∉ ({1,2,4,9,25} : Finset ℕ) := by
  intro bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at bad
  have check : ∀ r s : Fin 26, r.val.Prime → s.val.Prime → s < r →
      ∀ j : Fin 5, let n := ([1,2,4,9,25] : List ℕ)[j.val]!
        r.val ≤ n → ¬ (r.val-1)^2 ≡ (s.val-1)^2 [MOD n] := by
    decide +kernel
  have ht := check ⟨r, by omega⟩ ⟨s, by omega⟩ hr hs hlt
  rcases bad with rfl | rfl | rfl | rfl | rfl
  · exact ht 0 hle hm
  · exact ht 1 hle hm
  · exact ht 2 hle hm
  · exact ht 3 hle hm
  · exact ht 4 hle hm

private theorem from_gap {n a b : ℕ} (ha : 0 < a)
    (hs : (2*b+1).Prime) (hr : (2*(b+a)+1).Prime) (hle : 2*(b+a)+1 ≤ n)
    (hd : n ∣ 4 * (a*(2*b+a))) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ n ∧ (r-1)^2 ≡ (s-1)^2 [MOD n] := by
  refine ⟨_, _, hr, hs, by omega, hle, collision hs.two_le (by omega) ?_⟩
  rwa [show 2*(b+a)+1-(2*b+1) = 2*a by omega,
    show 2*(b+a)+1+(2*b+1)-2 = 2*(2*b+a) by omega,
    show 2*a*(2*(2*b+a)) = 4*(a*(2*b+a)) by ring]

private theorem odd_part (h₁ : H1) (h₂ : H2) {m n : ℕ} (hm : 25 < m) (ho : Odd m)
    (hsize : n = m ∨ n = 2*m ∨ n = 4*m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ n ∧ (r-1)^2 ≡ (s-1)^2 [MOD n] := by
  have lift_pair (a b : ℕ) (ha : 0 < a) (hs : (2*b+1).Prime)
      (hr : (2*(b+a)+1).Prime) (hle : 2*(b+a)+1 ≤ n) (hd : m ∣ a*(2*b+a)) := by
    have hdiv : n ∣ 4*m := by
      rcases hsize with rfl | rfl | rfl
      · exact dvd_mul_left _ _
      · exact ⟨2, by ring⟩
      · exact dvd_refl _
    exact from_gap ha hs hr hle (hdiv.trans (Nat.mul_dvd_mul_left 4 hd))
  by_cases two : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)
  · by_cases heq : n = m
    · obtain ⟨p,hp,hgt,hle,hd⟩ := two
      subst n
      refine ⟨p,2,hp,Nat.prime_two,hgt,hle,collision (by decide) hgt ?_⟩
      simpa [Nat.mul_comm] using hd
    · obtain ⟨a,b,ha,hs,hr,hle,hd⟩ := h₂ m hm ho two
      exact lift_pair a b ha hs hr (by omega) hd
  · obtain ⟨a,b,ha,hs,hr,hle,hd⟩ := h₁ m hm ho two
    exact lift_pair a b ha hs hr (by omega) hd

private theorem eight_part (h₃ : H3) {t n : ℕ} (ht : 0 < t)
    (hsize : (Odd t ∧ n = 8*t) ∨ n = 16*t) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ n ∧ (r-1)^2 ≡ (s-1)^2 [MOD n] := by
  obtain ⟨a,b,ha,hs,hr,hle,hd⟩ := h₃ t ht
  have hbound : (if Odd t then 8 else 16)*t ≤ n := by
    rcases hsize with ⟨ho,rfl⟩ | rfl
    · simp [ho]
    · split <;> omega
  have hdiv : n ∣ 16*t := by
    rcases hsize with ⟨_,rfl⟩ | rfl
    · exact ⟨2, by ring⟩
    · exact dvd_refl _
  apply from_gap (a := 2*a) (by omega) hs hr (hle.trans hbound)
  rw [show 4*(2*a*(2*b+2*a)) = 16*(a*(b+a)) by ring]
  exact hdiv.trans (Nat.mul_dvd_mul_left 16 hd)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387947.main := by
  intro h₁ h₂ h₃ n hn
  constructor
  · rintro ⟨r,s,hr,hs,hlt,hle,heq⟩
    exact exceptions hr hs hlt hle heq
  intro outside
  by_cases small : n ≤ 100
  · exact small_yes n small hn outside
  by_cases h16 : 16 ∣ n
  · exact eight_part h₃ (t := n/16) (by omega) (Or.inr (by omega))
  by_cases h8 : 8 ∣ n
  · apply eight_part h₃ (t := n/8) (by omega)
    exact Or.inl ⟨⟨n/16, by omega⟩, by omega⟩
  by_cases h4 : 4 ∣ n
  · exact odd_part h₁ h₂ (m := n/4) (by omega) ⟨n/8, by omega⟩ (Or.inr (Or.inr (by omega)))
  by_cases h2 : 2 ∣ n
  · exact odd_part h₁ h₂ (m := n/2) (by omega) ⟨n/4, by omega⟩ (Or.inr (Or.inl (by omega)))
  exact odd_part h₁ h₂ (m := n) (by omega) ⟨n/2, by omega⟩ (Or.inl rfl)

end OMA.R_oeis_a387947_R3

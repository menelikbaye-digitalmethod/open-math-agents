import OMAStatements.S_oeis_a230596
import Mathlib

/-! Reduction of A230596 (conjecture (i): a(n) > 0 for all n > 0 except n = 1, 2, 4, 7).

Proved here:
* the four exceptions are genuine: n = 1, 2, 4, 7 admit no representation
  n = x + y + z with 0 < x ≤ y ≤ z, x*y*z triangular and 8x + 1 = p^2 for an odd prime p;
* every other n is represented, except possibly n ≡ 4, 7, 13 (mod 15). This uses the
  parametric families (with x = 1, p = 3)
    1 * (s+1) * (2s+1) = T(2s+1)  for n = 3s + 3,
    1 * s * (2s+1)     = T(2s)    for n = 3s + 2,
  and (with x = 3, p = 5)
    3 * (2s+1) * (3s+1) = T(6s+2)  for n = 5s + 5,
    3 * (2s+1) * (3s+2) = T(6s+3)  for n = 5s + 6,
  which together cover n ≡ 0, 2 (mod 3) and n ≡ 1 (mod 3) with n ≡ 0, 1 (mod 5).

Left open: the three residue classes n ≡ 4, 7, 13 (mod 15) (hypotheses H1, H2, H3),
which make up one fifth of all n.
-/

namespace OMA.R_oeis_a230596_R1

/-- The class n ≡ 4 (mod 15), beyond the exception 4. -/
def H1 : Prop := ∀ n : ℕ, n % 15 = 4 → 4 < n →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

/-- The class n ≡ 7 (mod 15), beyond the exception 7. -/
def H2 : Prop := ∀ n : ℕ, n % 15 = 7 → 7 < n →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

/-- The class n ≡ 13 (mod 15). -/
def H3 : Prop := ∀ n : ℕ, n % 15 = 13 →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

lemma tri_eq (t v : ℕ) (h : t * (t + 1) = 2 * v) : v = t * (t + 1) / 2 := by
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

lemma not_tri_of (v t : ℕ) (hv : v < 15)
    (hnot : v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6 ∧ v ≠ 10) (h : v = t * (t + 1) / 2) : False := by
  have ht : t < 5 := by
    by_contra hc
    push_neg at hc
    have h1 : 5 * 6 ≤ t * (t + 1) := Nat.mul_le_mul hc (by omega)
    have h2 : 5 * 6 / 2 ≤ t * (t + 1) / 2 := Nat.div_le_div_right h1
    omega
  interval_cases t <;> omega

lemma excl (n x y z p t : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 7) (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hs : x + y + z = n) (ht : x * y * z = t * (t + 1) / 2) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpx : 8 * x + 1 = p ^ 2) : False := by
  have hn7 : n ≤ 7 := by omega
  have hp7 : p ≤ 7 := by nlinarith
  have hx1 : x = 1 := by
    interval_cases p <;>
      first
      | (revert hp; norm_num; done)
      | (revert hp2; norm_num; done)
      | (norm_num at hpx; omega)
  subst hx1
  obtain rfl : z = n - 1 - y := by omega
  have hy : y ≤ 7 := by omega
  rcases hn with rfl | rfl | rfl | rfl <;> interval_cases y <;>
    first
    | omega
    | exact not_tri_of _ t (by norm_num) (by decide) ht

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230596.main := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hno⟩
    by_contra hne
    push_neg at hne
    obtain ⟨hne1, hne2, hne4, hne7⟩ := hne
    apply hno
    have h3cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h3cases with h0 | h1' | h2'
    · obtain ⟨s, rfl⟩ : ∃ s, n = 3 * s + 3 := ⟨n / 3 - 1, by omega⟩
      exact ⟨1, s + 1, 2 * s + 1, 3, 2 * s + 1, by omega, by omega, by omega, by omega,
        tri_eq _ _ (by ring), Nat.prime_three, by norm_num, by norm_num⟩
    · have h5cases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases h5cases with g | g | g | g | g
      · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 5 := ⟨n / 5 - 1, by omega⟩
        have hs1 : 1 ≤ s := by omega
        exact ⟨3, 2 * s + 1, 3 * s + 1, 5, 6 * s + 2, by omega, by omega, by omega, by omega,
          tri_eq _ _ (by ring), Nat.prime_five, by norm_num, by norm_num⟩
      · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 6 := ⟨n / 5 - 1, by omega⟩
        have hs1 : 1 ≤ s := by omega
        exact ⟨3, 2 * s + 1, 3 * s + 2, 5, 6 * s + 3, by omega, by omega, by omega, by omega,
          tri_eq _ _ (by ring), Nat.prime_five, by norm_num, by norm_num⟩
      · exact h2 n (by omega) (by omega)
      · exact h3 n (by omega)
      · exact h1 n (by omega) (by omega)
    · obtain ⟨s, rfl⟩ : ∃ s, n = 3 * s + 2 := ⟨n / 3, by omega⟩
      have hs1 : 1 ≤ s := by omega
      exact ⟨1, s, 2 * s + 1, 3, 2 * s, by omega, by omega, by omega, by omega,
        tri_eq _ _ (by ring), Nat.prime_three, by norm_num, by norm_num⟩
  · intro hn
    refine ⟨by omega, ?_⟩
    rintro ⟨x, y, z, p, t, hx, hxy, hyz, hs, ht, hp, hp2, hpx⟩
    exact excl n x y z p t hn hx hxy hyz hs ht hp hp2 hpx

end OMA.R_oeis_a230596_R1

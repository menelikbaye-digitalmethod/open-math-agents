import OMAStatements.S_oeis_a230121
import Mathlib

/-! Reduction of A230121 (the n > 0 with no n = x + y + z, 0 < x ≤ y ≤ z, and
T(x) + T(y) + T(z) triangular, are exactly 1, 2, 4, 5, 7, 12; T(m) = m(m+1)/2).

Proved here:
* the six exceptions are genuine: for n = 1, 2, 4, 5, 7, 12 no such x, y, z exist;
* every n ≡ 1, 3, 4 (mod 5) other than 1 and 4 is represented, by the parametric identities
    T(s+1) + T(2s+1) + T(2s+1) = T(3s+2)   (n = 5s + 3),
    T(s+1) + T(2s+2) + T(2s+3) = T(3s+4)   (n = 5s + 6),
    T(s)   + T(2s+2) + T(2s+2) = T(3s+3)   (n = 5s + 4, s ≥ 1).

Left open: the residue classes n ≡ 0 (mod 5) with n > 5 (H1) and n ≡ 2 (mod 5)
with n > 12 (H2). (A computer search finds no linear families with modulus a multiple
of 5 hitting these two classes.)
-/

namespace OMA.R_oeis_a230121_R1

/-- The class n ≡ 0 (mod 5), beyond the exception 5. -/
def H1 : Prop := ∀ n : ℕ, n % 5 = 0 → 5 < n →
  ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

/-- The class n ≡ 2 (mod 5), beyond the exceptions 2, 7, 12. -/
def H2 : Prop := ∀ n : ℕ, n % 5 = 2 → 12 < n →
  ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

lemma half_eq (a : ℕ) : a * (a + 1) / 2 * 2 = a * (a + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self a).two_dvd

lemma tri_sum (x y z t : ℕ) (h : x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1)) :
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  have hx := half_eq x
  have hy := half_eq y
  have hz := half_eq z
  have ht := half_eq t
  generalize x * (x + 1) = A at *
  generalize y * (y + 1) = B at *
  generalize z * (z + 1) = C at *
  generalize t * (t + 1) = D at *
  omega

lemma tri_sum_rev (x y z t : ℕ)
    (h : x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2) :
    x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1) := by
  have hx := half_eq x
  have hy := half_eq y
  have hz := half_eq z
  have ht := half_eq t
  generalize x * (x + 1) = A at *
  generalize y * (y + 1) = B at *
  generalize z * (z + 1) = C at *
  generalize t * (t + 1) = D at *
  omega

lemma excl (n x y z t : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 12)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z = n)
    (ht : x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2) : False := by
  have key := tri_sum_rev x y z t ht
  have htn : t ≤ n := by
    by_contra hc
    push_neg at hc
    subst hs
    have hc' : x + y + z + 1 ≤ t := hc
    nlinarith [Nat.zero_le (x * y), Nat.zero_le (y * z), Nat.zero_le (x * z),
      Nat.mul_le_mul hc' hc']
  obtain rfl : z = n - x - y := by omega
  have hxn : x ≤ n := by omega
  have hyn : y ≤ n := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases x <;> interval_cases y <;>
    first
    | omega
    | (interval_cases t <;> omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230121.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hno⟩
    by_contra hne
    push_neg at hne
    obtain ⟨hne1, hne2, hne4, hne5, hne7, hne12⟩ := hne
    apply hno
    have h5cases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h5cases with g | g | g | g | g
    · exact h1 n g (by omega)
    · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 6 := ⟨n / 5 - 1, by omega⟩
      exact ⟨s + 1, 2 * s + 2, 2 * s + 3, 3 * s + 4, by omega, by omega, by omega, by omega,
        tri_sum _ _ _ _ (by ring)⟩
    · exact h2 n g (by omega)
    · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 3 := ⟨n / 5, by omega⟩
      exact ⟨s + 1, 2 * s + 1, 2 * s + 1, 3 * s + 2, by omega, by omega, by omega, by omega,
        tri_sum _ _ _ _ (by ring)⟩
    · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 4 := ⟨n / 5, by omega⟩
      have hs1 : 1 ≤ s := by omega
      exact ⟨s, 2 * s + 2, 2 * s + 2, 3 * s + 3, by omega, by omega, by omega, by omega,
        tri_sum _ _ _ _ (by ring)⟩
  · intro hn
    refine ⟨by omega, ?_⟩
    rintro ⟨x, y, z, t, hx, hxy, hyz, hs, ht⟩
    exact excl n x y z t hn hx hxy hyz hs ht

end OMA.R_oeis_a230121_R1

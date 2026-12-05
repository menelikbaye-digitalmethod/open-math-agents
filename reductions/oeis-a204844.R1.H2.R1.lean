import OMAReductions.R_oeis_a204844_R1

namespace OMA.R_oeis_a204844_R1_H2_R1

open OMA.S_oeis_a204844

/-- Every prime in the remaining six-digit interval has a rotation with a small proper divisor. -/
def H1 : Prop :=
  ∀ p : ℕ, 999331 < p → p < 1000000 → p.Prime →
    ∃ i : ℕ, i < (Nat.digits 10 p).length ∧
      let r := Nat.ofDigits 10 ((Nat.digits 10 p).rotate i)
      ∃ d : ℕ, 1 < d ∧ d ≤ 100 ∧ d < r ∧ d ∣ r

/-- Circular primes with at least seven digits have at most one exceptional digit. -/
def H2 : Prop :=
  ∀ p : ℕ, 1000000 ≤ p → IsCircularPrime p →
    ∃ a b n : ℕ, (Nat.digits 10 p).Perm (b :: List.replicate n a)

private theorem rotated_of_perm_replicate {l : List ℕ} {a b n : ℕ}
    (h : l.Perm (b :: List.replicate n a)) :
    l.IsRotated (b :: List.replicate n a) := by
  have hb : b ∈ l := h.mem_iff.mpr (by simp)
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hb
  have hr : (u ++ b :: v).IsRotated (b :: (v ++ u)) :=
    List.isRotated_append
  have ht : (v ++ u).Perm (List.replicate n a) :=
    (hr.perm.symm.trans h).cons_inv
  simpa only [List.perm_replicate.mp ht] using hr

theorem main : H1 → H2 → OMA.R_oeis_a204844_R1.H2 := by
  intro hfinite hlarge
  show ∀ p ∈ S, p ≤ 999331
  intro p hp
  change p.Prime ∧ IsCircularPrime p ∧ ¬ IsAbsolutePrime p at hp
  obtain ⟨hp, hc, ha⟩ := hp
  by_contra! hbound
  by_cases hsmall : p < 1000000
  · obtain ⟨i, hi, d, hd, _, hdr, hdvd⟩ := hfinite p hbound hsmall hp
    rcases (Nat.dvd_prime (hc i hi)).mp hdvd with heq | heq
    · exact (Nat.ne_of_gt hd) heq
    · exact (Nat.ne_of_lt hdr) heq
  · obtain ⟨a, b, n, hpattern⟩ := hlarge p (Nat.le_of_not_gt hsmall) hc
    have hlen : 0 < (Nat.digits 10 p).length := by
      rw [hpattern.length_eq]
      simp
    apply ha
    intro l hl
    have hr := (rotated_of_perm_replicate hpattern).trans
      (rotated_of_perm_replicate (hl.trans hpattern)).symm
    obtain ⟨i, hi⟩ := hr
    have hprime := hc (i % (Nat.digits 10 p).length) (Nat.mod_lt _ hlen)
    rwa [List.rotate_mod, hi] at hprime

end OMA.R_oeis_a204844_R1_H2_R1

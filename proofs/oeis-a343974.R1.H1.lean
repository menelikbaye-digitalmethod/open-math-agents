import OMAReductions.R_oeis_a343974_R1

/-!
# A343974, step H1 of R1

If `k - 3` is prime then `k - 3` lies in both Goldbach sets (`k - (k-3) = 3`,
`k + 2 - (k-3) = 5`). If `k ≡ 2 (mod 6)` and `p` is common, then `q = k - p` and `q + 2` are prime;
`q + 2 = 3` is impossible, `q = 3` gives `p = k - 3`, and otherwise `q ≡ 2 (mod 3)` so `3 ∣ p`,
`p = 3`, `q = k - 3`: in every case `k - 3` is prime.
-/
namespace OMA.P_oeis_a343974_R1_H1
open OMA.S_oeis_a343974

theorem prime_mod3 {x : ℕ} (hx : x.Prime) (h : x % 3 = 0) : x = 3 := by
  have hd : 3 ∣ x := Nat.dvd_of_mod_eq_zero h
  rcases hx.eq_one_or_self_of_dvd 3 hd with h1 | h1
  · omega
  · exact h1.symm

theorem mem_gp {k p : ℕ} : p ∈ goldbachPrimes k ↔
    p < k ∧ p.Prime ∧ Odd p ∧ (k - p).Prime ∧ Odd (k - p) := by
  unfold goldbachPrimes
  simp [Finset.mem_filter, Finset.mem_range]

end OMA.P_oeis_a343974_R1_H1

open OMA.S_oeis_a343974 OMA.P_oeis_a343974_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a343974_R1.H1 := by
  intro k hk6 hke
  have hk2 : k % 2 = 0 := Nat.even_iff.mp hke
  constructor
  · intro hp hd
    have hodd : Odd (k - 3) := Nat.odd_iff.mpr (by omega)
    have a1 : k - 3 ∈ goldbachPrimes k := by
      rw [mem_gp]
      refine ⟨by omega, hp, hodd, ?_, ?_⟩
      · have : k - (k - 3) = 3 := by omega
        rw [this]; exact Nat.prime_three
      · have : k - (k - 3) = 3 := by omega
        rw [this]; exact Nat.odd_iff.mpr rfl
    have a2 : k - 3 ∈ goldbachPrimes (k + 2) := by
      rw [mem_gp]
      refine ⟨by omega, hp, hodd, ?_, ?_⟩
      · have : k + 2 - (k - 3) = 5 := by omega
        rw [this]; exact Nat.prime_five
      · have : k + 2 - (k - 3) = 5 := by omega
        rw [this]; exact Nat.odd_iff.mpr rfl
    exact Finset.disjoint_left.mp hd a1 a2
  · intro h62 hnp
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_gp] at hp1 hp2
    obtain ⟨hpk, pp, _, qp, _⟩ := hp1
    obtain ⟨_, _, _, q2p, _⟩ := hp2
    have e2 : k + 2 - p = (k - p) + 2 := by omega
    rw [e2] at q2p
    -- q = k - p, q + 2 both prime
    have hq2 : 2 ≤ k - p := qp.two_le
    rcases Nat.lt_or_ge (k - p) 4 with hlt | hge
    · -- q ∈ {2, 3}
      rcases (show k - p = 2 ∨ k - p = 3 by omega) with h | h
      · rw [h] at q2p; exact absurd q2p (by decide)
      · have : p = k - 3 := by omega
        exact hnp (this ▸ pp)
    · -- q ≥ 4: q % 3 = 2
      have hq3 : (k - p) % 3 = 2 := by
        rcases (show (k - p) % 3 = 0 ∨ (k - p) % 3 = 1 ∨ (k - p) % 3 = 2 by omega) with h | h | h
        · have := prime_mod3 qp h; omega
        · have := prime_mod3 q2p (by omega); omega
        · exact h
      have hp3 : p = 3 := prime_mod3 pp (by omega)
      have : k - 3 = k - p := by omega
      exact hnp (this ▸ qp)


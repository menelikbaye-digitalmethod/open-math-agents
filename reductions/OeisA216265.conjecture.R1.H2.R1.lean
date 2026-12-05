import OMAReductions.R_OeisA216265_conjecture_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Prime gaps crossing cubes in OEIS A216265

Credit: @SaveEnergy. The lower endpoint increases with the cube index,
so only the last cube before the next prime can give the worst interval. -/
namespace OMA.R_OeisA216265_conjecture_R1_H2_R1

/-- Prime certificates for the first 48 cube intervals of the assigned tail. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n → n ≤ 2048 →
  ∃ p : ℕ, p.Prime ∧ n^3 - n < p ∧ p ≤ n^3

/-- In a long consecutive-prime gap, test only its last cube.
For a gap containing no such cube the inequality is automatic. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
  let k := Nat.nthRoot 3 (q - 1)
  2048 < k → k < q - p → k^3 - k < p

theorem enclosing (x : ℕ) (hx : 2 ≤ x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ x ∧ x < q ∧
      ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by
  let s := (Finset.range (x+1)).filter Nat.Prime
  have hs : s.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  let p := s.max' hs
  obtain ⟨hpx, hp⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  have ex := Nat.exists_infinite_primes (x+1)
  let q := Nat.find ex
  obtain ⟨hxq,hq⟩ := Nat.find_spec ex
  refine ⟨p,q,hp,hq,Nat.le_of_lt_succ (Finset.mem_range.mp hpx),hxq,?_⟩
  intro r hpr hrq hr
  by_cases small : r ≤ x
  · have := s.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩)
    exact (not_lt_of_ge this) hpr
  · exact Nat.find_min ex hrq ⟨by omega, hr⟩

theorem cube_lower_mono {n k : ℕ} (h : n ≤ k) :
    n^3 - n ≤ k^3 - k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : d ≤ d^3 := Nat.le_self_pow (by decide) d
  have bound : n^3 + d ≤ (n+d)^3 := by
    calc n^3+d ≤ n^3+d^3 := Nat.add_le_add_left hd _
         _ ≤ (n+d)^3 := by ring_nf; omega
  omega

theorem main : H1 → H2 → OMA.R_OeisA216265_conjecture_R1.H2 := by
  intro finite gaps n hn
  suffices w : ∃ p : ℕ, p.Prime ∧ n^3 - n < p ∧ p ≤ n^3 by
    obtain ⟨p,hp,lo,hi⟩ := w
    have le := Nat.count_monotone Nat.Prime (show n^3-n+1 ≤ p by omega)
    have lt := Nat.count_strict_mono hp (show p < n^3+1 by omega)
    change 0 < Nat.count Nat.Prime (n^3+1) - Nat.count Nat.Prime (n^3-n+1)
    omega
  by_cases small : n ≤ 2048
  · exact finite n hn small
  obtain ⟨p,q,hp,hq,hpc,hcq,consec⟩ := enclosing (n^3) ((by omega : 2 ≤ n).trans (Nat.le_self_pow (by decide) n))
  let k := Nat.nthRoot 3 (q-1)
  have hnk : n ≤ k := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by omega)
  have hkq : k^3 ≤ q-1 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hk : k^3-k < p := by
    by_cases long : k < q-p
    · exact gaps p q hp hq (by omega) consec (by omega) long
    · have := hp.pos
      omega
  exact ⟨p,hp,lt_of_le_of_lt (cube_lower_mono hnk) hk,hpc⟩

/-- Necessity of the long-gap test for the unbounded block. -/
theorem gap_test_necessary (positive : ∀ n : ℕ, 2048 < n → 0 < OeisA216265.a n) : H2 := by
  intro p q hp hq hpq consec k large long
  have pos := positive k large
  change 0 < Nat.count Nat.Prime (k^3+1) - Nat.count Nat.Prime (k^3-k+1) at pos
  obtain ⟨r, mem, prime⟩ := Nat.exists_of_count_lt_count
    (show Nat.count Nat.Prime (k^3-k+1) < Nat.count Nat.Prime (k^3+1) by omega)
  obtain ⟨lo, hi⟩ := mem
  have cube_le : k^3 ≤ q-1 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  by_contra! h
  exact consec r (by omega) (by omega) prime

end OMA.R_OeisA216265_conjecture_R1_H2_R1

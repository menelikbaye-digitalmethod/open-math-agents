import OMAReductions.R_oeis_a280153_R1

/-!
# A cube, twice a cube, a square and a power of four

A set bit at index n records witnesses that sum to n. Shifting by a
summand adds its value to all represented indices. The union of these
shifts records all choices for the current term. The certificate checks
the full interval; the lifting lemma also applies above that interval.
-/
namespace OMA.R_oeis_a280153_R1_H2_R1

private def Rep (n : ℕ) : Prop := ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k

private def sums (term : ℕ → ℕ) (base : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i acc => acc ||| (base <<< term i))

private lemma unpack {term : ℕ → ℕ} {base count n : ℕ}
    (h : (sums term base count).testBit n = true) :
    ∃ i < count, ∃ r, base.testBit r = true ∧ term i + r = n := by
  induction count with
  | zero => simp [sums] at h
  | succ count ih =>
    change (sums term base count ||| (base <<< term count)).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with prev | last
    · obtain ⟨i, hi, r, hr, eq⟩ := ih prev
      exact ⟨i, by omega, r, hr, eq⟩
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at last
      exact ⟨count, Nat.lt_succ_self _, n-term count, last.2, by omega⟩

private def cubes := sums (fun x => (x+1)^3) 1 100
private def cubePairs := sums (fun y => 2*y^3) cubes 80
private def withSquare := sums (fun z => z^2) cubePairs 1001
private def totals := sums (fun k => 4^k) withSquare 10

set_option maxRecDepth 16000 in
/-- Every bit from the lower bound through one million is set. -/
private lemma certificate :
    ((totals ||| 3) &&& (2^1000001-1)) = 2^1000001-1 := by decide +kernel

theorem throughMillion (n : ℕ) (lo : 1 < n) (hi : n ≤ 1000000) : Rep n := by
  have mask : (2^1000001-1 : ℕ).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have low : (3 : ℕ).testBit n = false := by
    simpa only [show (2:ℕ)^2-1=3 by decide, show ¬n<2 by omega, decide_false]
      using Nat.testBit_two_pow_sub_one 2 n
  have cert := congrArg (fun b : ℕ => b.testBit n) certificate
  change ((totals ||| 3) &&& (2^1000001-1)).testBit n = _ at cert
  simp only [Nat.testBit_and, Nat.testBit_or, mask, low, Bool.or_false, Bool.and_true] at cert
  obtain ⟨k, _, r3, h3, eq3⟩ := unpack (base := withSquare) cert
  obtain ⟨z, _, r2, h2, eq2⟩ := unpack (base := cubePairs) h3
  obtain ⟨y, _, r1, h1, eq1⟩ := unpack (base := cubes) h2
  obtain ⟨x, _, r0, h0, eq0⟩ := unpack (base := 1) h1
  have lastZero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
  change 4^k + r3 = n at eq3
  change z^2 + r2 = r3 at eq2
  change 2*y^3 + r1 = r2 at eq1
  change (x+1)^3 + r0 = r1 at eq0
  exact ⟨x+1,y,z,k,by omega,by omega⟩

/-- A representation of n supplies explicit witnesses at the larger index. -/
theorem liftRepresentation {n : ℕ} (h : Rep n) : Rep (64*n) := by
  obtain ⟨x,y,z,k,hx,rfl⟩ := h
  exact ⟨4*x,4*y,8*z,k+3,by positivity,by rw [pow_add]; ring⟩

/-- Remaining finite interval after eliminating indices reached by lifting. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n ≤ 1000000000 → n%64 ≠ 0 →
  ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k

/-- Remaining unbounded interval. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → n%64 ≠ 0 →
  ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k

theorem main : H1 → H2 → OMA.R_oeis_a280153_R1.H2 := by
  intro finite tail n _ lo
  suffices all : ∀ m, 1 < m → Rep m from all n lo
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases small : m ≤ 1000000
    · exact throughMillion m hm small
    by_cases residue : m%64 = 0
    · have h := liftRepresentation (ih (m/64) (by omega) (by omega))
      simpa only [show 64*(m/64) = m by omega] using h
    · by_cases middle : m ≤ 1000000000
      · exact finite m (by omega) middle residue
      · exact tail m (by omega) residue

end OMA.R_oeis_a280153_R1_H2_R1

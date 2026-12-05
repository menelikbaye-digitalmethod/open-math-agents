import OMAReductions.R_oeis_a349661_R1

/-!
# A fourth power and a quadratic representation of twice the input

A set bit at index n records witnesses that sum to n. Shifting by a
summand adds its value to all represented indices. The union of these
shifts records all choices for the current term. The certificate checks
the full interval; the lifting lemma also applies above that interval.
-/
namespace OMA.R_oeis_a349661_R1_H2_R1

private def Rep (n : ℕ) : Prop := ∃ x y z w : ℕ, 2*x^4 + 2*y^2 + z^2 + 4^w = 2*n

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

private def fourths := sums (fun x => x^4) 1 33
private def common := sums (fun y => y^2) fourths 1001
private def oddZ := sums (fun r => 2*r*(r+1)+1) common 708
private def evenBase := sums (fun r => 2*r^2) common 708
private def evenZ := sums (fun k => 2*4^k) evenBase 10
private def totals := oddZ ||| evenZ

set_option maxRecDepth 16000 in
/-- Every bit from the lower bound through one million is set. -/
private lemma certificate :
    ((totals ||| 1) &&& (2^1000001-1)) = 2^1000001-1 := by decide +kernel

theorem throughMillion (n : ℕ) (lo : 0 < n) (hi : n ≤ 1000000) : Rep n := by
  have mask : (2^1000001-1 : ℕ).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have low : (1 : ℕ).testBit n = false := by
    simpa only [show (2:ℕ)^1-1=1 by decide, show ¬n<1 by omega, decide_false]
      using Nat.testBit_two_pow_sub_one 1 n
  have cert := congrArg (fun b : ℕ => b.testBit n) certificate
  change ((totals ||| 1) &&& (2^1000001-1)).testBit n = _ at cert
  simp only [Nat.testBit_and, Nat.testBit_or, mask, low, Bool.or_false, Bool.and_true] at cert
  change (oddZ ||| evenZ).testBit n = true at cert
  rw [Nat.testBit_or, Bool.or_eq_true] at cert
  rcases cert with odd | even
  · obtain ⟨r, _, r2, h2, eq2⟩ := unpack (base := common) odd
    obtain ⟨y, _, r1, h1, eq1⟩ := unpack (base := fourths) h2
    obtain ⟨x, _, r0, h0, eq0⟩ := unpack (base := 1) h1
    have lastZero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
    change 2*r*(r+1)+1 + r2 = n at eq2
    change y^2 + r1 = r2 at eq1
    change x^4 + r0 = r1 at eq0
    refine ⟨x,y,2*r+1,0,?_⟩
    nlinarith
  · obtain ⟨k, _, r3, h3, eq3⟩ := unpack (base := evenBase) even
    obtain ⟨r, _, r2, h2, eq2⟩ := unpack (base := common) h3
    obtain ⟨y, _, r1, h1, eq1⟩ := unpack (base := fourths) h2
    obtain ⟨x, _, r0, h0, eq0⟩ := unpack (base := 1) h1
    have lastZero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
    change 2*4^k + r3 = n at eq3
    change 2*r^2 + r2 = r3 at eq2
    change y^2 + r1 = r2 at eq1
    change x^4 + r0 = r1 at eq0
    refine ⟨x,y,2*r,k+1,?_⟩
    rw [pow_succ 4 k]; nlinarith

/-- A representation of n supplies explicit witnesses at the larger index. -/
theorem liftRepresentation {n : ℕ} (h : Rep n) : Rep (16*n) := by
  obtain ⟨x,y,z,w,eq⟩ := h
  refine ⟨2*x,4*y,4*z,w+2,?_⟩
  rw [pow_add]
  nlinarith [eq]

/-- Remaining finite interval after eliminating indices reached by lifting. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n ≤ 1000000000 → n%16 ≠ 0 →
  ∃ x y z w : ℕ, 2*x^4 + 2*y^2 + z^2 + 4^w = 2*n

/-- Remaining unbounded interval. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → n%16 ≠ 0 →
  ∃ x y z w : ℕ, 2*x^4 + 2*y^2 + z^2 + 4^w = 2*n

theorem main : H1 → H2 → OMA.R_oeis_a349661_R1.H2 := by
  intro finite tail n _ lo
  suffices all : ∀ m, 0 < m → Rep m from all n lo
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases small : m ≤ 1000000
    · exact throughMillion m hm small
    by_cases residue : m%16 = 0
    · have h := liftRepresentation (ih (m/16) (by omega) (by omega))
      simpa only [show 16*(m/16) = m by omega] using h
    · by_cases middle : m ≤ 1000000000
      · exact finite m (by omega) middle residue
      · exact tail m (by omega) residue

end OMA.R_oeis_a349661_R1_H2_R1

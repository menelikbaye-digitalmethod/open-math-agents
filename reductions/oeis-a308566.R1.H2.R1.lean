import OMAReductions.R_oeis_a308566_R1

/-!
# A square, a product of consecutive integers and a product of powers of four and five

A set bit at index n records witnesses that sum to n. Shifting by a
summand adds its value to all represented indices. The union of these
shifts records all choices for the current term. The certificate checks
the full interval; the lifting lemma also applies above that interval.
-/
namespace OMA.R_oeis_a308566_R1_H2_R1

private def Rep (n : ℕ) : Prop := ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n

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

private def squares := sums (fun w => w^2) 1 1001
private def withProduct := sums (fun x => x*(x+1)) squares 1001
private def totals := sums (fun i => 4^(i%7)*5^(i/7)) withProduct 35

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
  obtain ⟨i, _, r2, h2, eq2⟩ := unpack (base := withProduct) cert
  obtain ⟨x, _, r1, h1, eq1⟩ := unpack (base := squares) h2
  obtain ⟨w, _, r0, h0, eq0⟩ := unpack (base := 1) h1
  have lastZero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
  change 4^(i%7)*5^(i/7) + r2 = n at eq2
  change x*(x+1) + r1 = r2 at eq1
  change w^2 + r0 = r1 at eq0
  exact ⟨w,x,i%7,i/7,by omega⟩

/-- A representation of n supplies explicit witnesses at the larger index. -/
theorem liftRepresentation {n : ℕ} (h : Rep n) : Rep (25*n+6) := by
  obtain ⟨w,x,y,z,rfl⟩ := h
  exact ⟨5*w,5*x+2,y,z+2,by rw [pow_add]; ring⟩

/-- Remaining finite interval after eliminating indices reached by lifting. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n ≤ 1000000000 → n%25 ≠ 6 →
  ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n

/-- Remaining unbounded interval. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → n%25 ≠ 6 →
  ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n

theorem main : H1 → H2 → OMA.R_oeis_a308566_R1.H2 := by
  intro finite tail n _ lo
  suffices all : ∀ m, 0 < m → Rep m from all n lo
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases small : m ≤ 1000000
    · exact throughMillion m hm small
    by_cases residue : m%25 = 6
    · have h := liftRepresentation (ih (m/25) (by omega) (by omega))
      simpa only [show 25*(m/25)+6 = m by omega] using h
    · by_cases middle : m ≤ 1000000000
      · exact finite m (by omega) middle residue
      · exact tail m (by omega) residue

end OMA.R_oeis_a308566_R1_H2_R1

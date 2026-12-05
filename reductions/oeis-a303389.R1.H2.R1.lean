import OMAReductions.R_oeis_a303389_R1

/-!
# Two triangular numbers and two powers of five

A set bit at index n records witnesses that sum to n. Shifting by a
summand adds its value to all represented indices. The union of these
shifts records all choices for the current term. The certificate checks
the full interval; the lifting lemma also applies above that interval.
-/
namespace OMA.R_oeis_a303389_R1_H2_R1

private def Rep (n : ℕ) : Prop := ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = n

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

private def firstTriangle := sums (fun a => a*(a+1)/2) 1 1415
private def triangles := sums (fun b => b*(b+1)/2) firstTriangle 1415
private def onePower := sums (fun c => 5^c) triangles 9
private def totals := sums (fun d => 5^d) onePower 9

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
  obtain ⟨d, _, r3, h3, eq3⟩ := unpack (base := onePower) cert
  obtain ⟨c, _, r2, h2, eq2⟩ := unpack (base := triangles) h3
  obtain ⟨b, _, r1, h1, eq1⟩ := unpack (base := firstTriangle) h2
  obtain ⟨a, _, r0, h0, eq0⟩ := unpack (base := 1) h1
  have lastZero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
  change 5^d + r3 = n at eq3
  change 5^c + r2 = r3 at eq2
  change b*(b+1)/2 + r1 = r2 at eq1
  change a*(a+1)/2 + r0 = r1 at eq0
  exact ⟨a,b,c,d,by omega⟩

/-- A representation of n supplies explicit witnesses at the larger index. -/
theorem liftRepresentation {n : ℕ} (h : Rep n) : Rep (25*n+6) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  have tri (i : ℕ) : (5*i+2)*(5*i+2+1)/2 = 25*(i*(i+1)/2)+3 := by
    have even := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one i)
    change i*(i+1)/2*2 = i*(i+1) at even
    have eq : (5*i+2)*(5*i+2+1) = (25*(i*(i+1)/2)+3)*2 := by nlinarith [even]
    rw [eq, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact ⟨5*a+2,5*b+2,c+2,d+2,by rw [tri,tri,pow_add,pow_add]; ring⟩

/-- Remaining finite interval after eliminating indices reached by lifting. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n ≤ 1000000000 → n%25 ≠ 6 →
  ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = n

/-- Remaining unbounded interval. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → n%25 ≠ 6 →
  ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = n

theorem main : H1 → H2 → OMA.R_oeis_a303389_R1.H2 := by
  intro finite tail n _ lo
  suffices all : ∀ m, 1 < m → Rep m from all n lo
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

end OMA.R_oeis_a303389_R1_H2_R1

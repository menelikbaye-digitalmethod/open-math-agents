import OMAStatements.S_oeis_a210681

-- Reduction oeis-a210681.R1 of A210681: Number of ways to write 2n = p+q+r (p<=q) with p, q, r-1, r+1 all prime and p-1, p+1, q-1, q+1, r all practical.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a210681_R1

open OMA.S_oeis_a210681 (IsPractical)

-- A small-prime-power extension from the Stewart–Sierpiński criterion.
-- B. M. Stewart, Sums of distinct divisors, Amer. J. Math. 76 (1954), 779–785.
def H1 : Prop :=
  ∀ m p e : ℕ, IsPractical m → p.Prime → m.Coprime p →
    p ≤ 2 * m → IsPractical (m * p ^ e)

-- Every even translate of this finite pattern meets the binary sandwich-prime sumset.
def H2 : Prop :=
  ∀ m : ℕ, 10 ≤ m → Even m →
    ∃ s ∈ ({4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270,
      312, 420, 432, 462} : Finset ℕ).image (fun a => m - a),
      ∃ p q : ℕ, s = p + q ∧ p.Prime ∧ q.Prime ∧
        IsPractical (p - 1) ∧ IsPractical (p + 1) ∧
        IsPractical (q - 1) ∧ IsPractical (q + 1)

section CenterCertificates

private theorem practical_one : IsPractical 1 := by
  refine ⟨by norm_num, fun x hx => ?_⟩
  have : x = 0 := by omega
  subst x
  exact ⟨∅, Finset.empty_subset _, by simp⟩

private theorem practical_two_pow (extend : H1) (e : ℕ) : IsPractical (2 ^ e) := by
  simpa only [one_mul] using
    extend 1 2 e practical_one Nat.prime_two (by simp) (by norm_num)

private theorem practical_two_three (extend : H1) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    IsPractical (2 ^ a * 3 ^ b) := by
  have htwo : 2 ≤ (2 : ℕ) ^ a := Nat.le_self_pow ha.ne' _
  exact extend _ 3 b (practical_two_pow extend a) Nat.prime_three
    ((by norm_num : Nat.Coprime 2 3).pow_left a) (by omega)

private theorem certify_multiple (extend : H1) {r m : ℕ} (p e : ℕ)
    (heq : m * p ^ e = r) (hm : IsPractical m) (hp : p.Prime) (hc : m.Coprime p)
    (hbound : p ≤ 2 * m) : IsPractical r :=
  heq ▸ extend m p e hm hp hc hbound

private theorem center_certificate (extend : H1) {r : ℕ}
    (hr : r ∈ ({4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270,
      312, 420, 432, 462} : Finset ℕ)) :
    (r - 1).Prime ∧ (r + 1).Prime ∧ IsPractical r := by
  have small (a b r : ℕ) (ha : 0 < a) (heq : 2 ^ a * 3 ^ b = r) : IsPractical r :=
    heq ▸ practical_two_three extend ha b
  have h6 := small 1 1 6 (by norm_num) (by norm_num)
  have h12 := small 2 1 12 (by norm_num) (by norm_num)
  have h42 : IsPractical 42 := by
    apply certify_multiple extend 7 1 _ h6 <;> norm_num
  have h60 : IsPractical 60 := by
    apply certify_multiple extend 5 1 _ h12 <;> norm_num
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨by norm_num, by norm_num, ?_⟩
  · exact small 2 0 4 (by norm_num) (by norm_num)
  · exact h6
  · exact h12
  · exact small 1 2 18 (by norm_num) (by norm_num)
  · apply certify_multiple extend 5 1 _ h6 <;> norm_num
  · exact h42
  · exact h60
  · exact small 3 2 72 (by norm_num) (by norm_num)
  · exact small 2 3 108 (by norm_num) (by norm_num)
  · apply certify_multiple extend 5 2 _ h6 <;> norm_num
  · apply certify_multiple extend 5 1 _ (small 2 2 36 (by norm_num) (by norm_num)) <;> norm_num
  · exact small 6 1 192 (by norm_num) (by norm_num)
  · apply certify_multiple extend 11 1 _ (small 1 2 18 (by norm_num) (by norm_num)) <;> norm_num
  · apply certify_multiple extend 19 1 _ h12 <;> norm_num
  · apply certify_multiple extend 5 1 _ (small 4 1 48 (by norm_num) (by norm_num)) <;> norm_num
  · apply certify_multiple extend 5 1 _ (small 1 3 54 (by norm_num) (by norm_num)) <;> norm_num
  · apply certify_multiple extend 13 1 _ (small 3 1 24 (by norm_num) (by norm_num)) <;> norm_num
  · apply certify_multiple extend 7 1 _ h60 <;> norm_num
  · exact small 4 3 432 (by norm_num) (by norm_num)
  · apply certify_multiple extend 11 1 _ h42 <;> norm_num

end CenterCertificates

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210681.main := by
  intro extend covers n hn
  obtain ⟨s, hs, p, q, hsum, hp, hq, hpPred, hpSucc, hqPred, hqSucc⟩ :=
    covers (2 * n) (by omega) ⟨n, by omega⟩
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hs
  obtain ⟨hrPred, hrSucc, hrPrac⟩ := center_certificate extend hr
  have hpTwo := hp.two_le
  have hqTwo := hq.two_le
  rcases le_total p q with hle | hle
  · exact ⟨p, q, r, hle, by omega, hp, hq, hrPred, hrSucc,
      hpPred, hpSucc, hqPred, hqSucc, hrPrac⟩
  · exact ⟨q, p, r, hle, by omega, hq, hp, hrPred, hrSucc,
      hqPred, hqSucc, hpPred, hpSucc, hrPrac⟩

end OMA.R_oeis_a210681_R1

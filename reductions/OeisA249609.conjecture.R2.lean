import FormalConjectures.OEIS.«249609»

-- Reduction OeisA249609.conjecture.R2 of Smallest $m \in [1, n]$ such that $\binom{n}{m}$ is evil
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The first two columns admit binary digit tests in the offset above a power
of two. The remaining hypothesis asks for a witness after column eight and
uses the symmetry of binomial coefficients to stop at the midpoint.
-/

namespace OMA.R_OeisA249609_conjecture_R2

-- Padded digit concatenation, as used in OeisA249609.conjecture.R1.H2.R1.H1.R1.
private lemma count_ones_append (high k low : ℕ) (hlow : low < 2 ^ k) :
    (Nat.digits 2 (high * 2 ^ k + low)).count 1 =
      (Nat.digits 2 high).count 1 + (Nat.digits 2 low).count 1 := by
  by_cases hhigh : high = 0
  · simp [hhigh]
  have hlen := (Nat.digits_length_le_iff (by norm_num : 1 < (2 : ℕ)) low).mpr hlow
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := high) (n := low)
    (k := k - (Nat.digits 2 low).length) (by norm_num) (Nat.pos_of_ne_zero hhigh)
  rw [Nat.add_sub_of_le hlen] at h
  rw [show high * 2 ^ k + low = low + 2 ^ k * high by ac_rfl, ← h]
  simp [List.count_replicate, Nat.add_comm]

private lemma zero_has_no_evil {n k : ℕ} (hz : OeisA249609.a n = 0)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : OeisA249609.isEvil (n.choose k) = false := by
  have hk : k ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨hk1, by omega⟩
  cases hf : (List.range' 1 n).find? (fun m => OeisA249609.isEvil (n.choose m)) with
  | none => simpa using List.find?_eq_none.mp hf k hk
  | some j =>
    have hj := (List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)).1
    have hjzero : j = 0 := by simpa [OeisA249609.a, hf] using hz
    omega

private lemma small_rows {n : ℕ} (hn : n < 18) (hz : OeisA249609.a n = 0) :
    n ∈ ({0, 1, 2, 7, 8} : Finset ℕ) := by
  by_contra hex
  have impossible {r : ℕ} (hz' : OeisA249609.a r = 0) (k : ℕ)
      (hk1 : 1 ≤ k) (hkr : k ≤ r) (he : OeisA249609.isEvil (r.choose k) = true) :
      False := by
    simp [zero_has_no_evil hz' hk1 hkr] at he
  interval_cases n
  · exact hex (by simp)
  · exact hex (by simp)
  · exact hex (by simp)
  · simp [OeisA249609.a_3] at hz
  · simp [OeisA249609.a_4] at hz
  · exact impossible hz 1 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 1 (by norm_num) (by norm_num) (by rfl)
  · exact hex (by simp)
  · exact hex (by simp)
  · exact impossible hz 1 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 1 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 3 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 1 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 2 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 7 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 1 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 2 (by norm_num) (by norm_num) (by rfl)
  · exact impossible hz 1 (by norm_num) (by norm_num) (by rfl)

private lemma exceptional_rows {n : ℕ} (hn : n ∈ ({0, 1, 2, 7, 8} : Finset ℕ)) :
    OeisA249609.a n = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact OeisA249609.a_0
  · exact OeisA249609.a_1
  · exact OeisA249609.a_2
  · rfl
  · rfl

private lemma odd_weight_of_not_evil {x : ℕ} (h : OeisA249609.isEvil x = false) :
    (Nat.digits 2 x).count 1 % 2 = 1 := by
  by_contra hodd
  have heven : (Nat.digits 2 x).count 1 % 2 = 0 := by omega
  rw [OeisA249609.isEvil, heven] at h
  contradiction

/-- Binary weight of the second coefficient when the three product blocks fit. -/
def H1 : Prop :=
  ∀ e d : ℕ, 0 < d → 2 * d - 1 < 2 ^ e → d * (d - 1) < 2 ^ e →
    (Nat.digits 2 ((2 ^ e + d).choose 2)).count 1 =
      2 + (Nat.digits 2 (d - 1)).count 1 + (Nat.digits 2 (d.choose 2)).count 1

/-- The witness problem for rows passing the first eight column tests. -/
def H2 : Prop :=
  ∀ e d : ℕ, d < 2 ^ e → 18 ≤ 2 ^ e + d →
    OeisA249609.isEvil d = true →
    (if 0 < d ∧ 2 * d - 1 < 2 ^ e ∧ d * (d - 1) < 2 ^ e then
      (Nat.digits 2 (d - 1)).count 1 % 2 ≠ (Nat.digits 2 (d.choose 2)).count 1 % 2
    else OeisA249609.isEvil ((2 ^ e + d).choose 2) = false) →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e + d).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ (2 ^ e + d) / 2 ∧
      OeisA249609.isEvil ((2 ^ e + d).choose k) = true

theorem main : H1 → H2 → type_of% @OeisA249609.conjecture := by
  intro h1 h2 n
  refine ⟨?_, exceptional_rows⟩
  intro hz
  by_cases hn : n < 18
  · exact small_rows hn hz
  exfalso
  let e := Nat.log 2 n
  let d := n - 2 ^ e
  have hlo : 2 ^ e ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hhi : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [pow_succ] at hhi
  have hrow : 2 ^ e + d = n := by dsimp [d]; omega
  have hd : d < 2 ^ e := by dsimp [d]; omega
  have hno (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 ^ e + d) :
      OeisA249609.isEvil ((2 ^ e + d).choose k) = false := by
    rw [hrow] at hkn ⊢
    exact zero_has_no_evil hz hk1 hkn
  have hoffset : OeisA249609.isEvil d = true := by
    have hfirst : OeisA249609.isEvil (2 ^ e + d) = false := by
      simpa only [Nat.choose_one_right] using hno 1 (by omega) (by omega)
    have hw := count_ones_append 1 e d hd
    simp only [Nat.one_mul, show (Nat.digits 2 1).count 1 = 1 by rfl] at hw
    have hodd := odd_weight_of_not_evil hfirst
    have heven : (Nat.digits 2 d).count 1 % 2 = 0 := by omega
    rw [OeisA249609.isEvil, heven]
    rfl
  obtain ⟨k, hk, hkhalf, hkevil⟩ := h2 e d hd (by omega) hoffset
    (by
      split
      · rename_i hf
        have hcount := h1 e d hf.1 hf.2.1 hf.2.2
        have hodd := odd_weight_of_not_evil (hno 2 (by norm_num) (by omega))
        omega
      · exact hno 2 (by norm_num) (by omega))
    (fun k hk h8 => hno k (by omega) (by omega))
  have hkbad := hno k (by omega) (by omega)
  simp [hkbad] at hkevil

end OMA.R_OeisA249609_conjecture_R2

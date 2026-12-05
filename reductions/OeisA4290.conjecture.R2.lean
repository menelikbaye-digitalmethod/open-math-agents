import FormalConjectures.OEIS.«4290»

-- Reduction OeisA4290.conjecture.R2 of Least positive multiple of $n$ in base 10 with digits 0 and 1
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The repunit benchmark and a restricted subset-sum problem imply Radcliffe's comparison.
Removing a factor of 16 or 625 saves a full decimal place in the modulus and costs four
trailing zeros in the witness.
-/

namespace OMA.R_OeisA4290_conjecture_R2

/-- The repunit benchmark recorded in OEIS A004290 and proved in OeisA4290.conjecture.R1. -/
def H1 : Prop :=
  ∀ k : ℕ, OeisA4290.a (10 ^ k - 1) = (10 ^ (9 * k) - 1) / 9

/-- The coprime core needs at most three reserved trailing positions.
Exclude cases already settled by an appropriately short repunit. -/
def H2 : Prop :=
  ∀ k c e : ℕ, 0 < k → 0 < c → Nat.Coprime c 10 → e ≤ 3 →
    2 ^ e * c < 10 ^ k - 1 →
    (∀ t : ℕ, 0 < t → t + e ≤ 9 * k → (e = 0 → t < 9 * k) →
      ¬ 9 * c ∣ 10 ^ t - 1) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.range (9 * k - e) ∧
      (e = 0 → S ⊂ Finset.range (9 * k - e)) ∧ c ∣ ∑ i ∈ S, 10 ^ i

open Finset

private theorem sum_powers (l : ℕ) :
    ∑ i ∈ range l, (10 : ℕ) ^ i = (10 ^ l - 1) / 9 := by
  simpa using Nat.geomSum_eq (m := 10) (by norm_num) l

private theorem repunit_pos {l : ℕ} (hl : 0 < l) : 0 < (10 ^ l - 1) / 9 := by
  have hpow : 10 ≤ (10 : ℕ) ^ l := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 10) (show 1 ≤ l by omega)
  omega

private theorem split_repunit (e l : ℕ) :
    (10 ^ (e + l) - 1) / 9 = (10 ^ e - 1) / 9 + 10 ^ e * ((10 ^ l - 1) / 9) := by
  rw [← sum_powers, ← sum_powers, ← sum_powers, sum_range_add]
  simp only [pow_add, mul_sum]

private theorem sum_powers_strict {S T : Finset ℕ} (h : S ⊂ T) :
    (∑ i ∈ S, (10 : ℕ) ^ i) < ∑ i ∈ T, 10 ^ i := by
  obtain ⟨i, hi, hnot⟩ := exists_of_ssubset h
  exact sum_lt_sum_of_subset h.subset hi hnot (by positivity) (fun _ _ _ => Nat.zero_le _)

private theorem shift_lt_repunit {e l L m : ℕ} (hlen : e + l ≤ L)
    (hm : m ≤ (10 ^ l - 1) / 9) (hstrict : e = 0 → m < (10 ^ l - 1) / 9) :
    10 ^ e * m < (10 ^ L - 1) / 9 := by
  have hmono : (10 ^ (e + l) - 1) / 9 ≤ (10 ^ L - 1) / 9 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hlen) 1)
  apply lt_of_lt_of_le _ hmono
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using hstrict rfl
  · rw [split_repunit]
    have hle := Nat.mul_le_mul_left (10 ^ e) hm
    have hpos := repunit_pos he
    omega

private theorem digits_append {m b : ℕ} (hb : b = 0 ∨ b = 1)
    (hm : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) :
    ∀ d ∈ Nat.digits 10 (b + 10 * m), d = 0 ∨ d = 1 := by
  by_cases hz : b = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp
  · rw [Nat.digits_add 10 (by norm_num) b m (by omega) (by tauto)]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | ht
    · exact hb
    · exact hm d ht

private theorem digits_binary_sum (l : ℕ) (b : ℕ → ℕ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∀ d ∈ Nat.digits 10 (∑ i ∈ range l, b i * 10 ^ i), d = 0 ∨ d = 1 := by
  induction l generalizing b with
  | zero => simp
  | succ l ih =>
    have hsplit : ∑ i ∈ range (l + 1), b i * 10 ^ i
        = b 0 + 10 * ∑ i ∈ range l, b (i + 1) * 10 ^ i := by
      rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hsplit]
    exact digits_append (hb 0) (ih (fun i => b (i + 1)) fun i => hb (i + 1))

private theorem digits_sum_powers {l : ℕ} {S : Finset ℕ} (hS : S ⊆ range l) :
    ∀ d ∈ Nat.digits 10 (∑ i ∈ S, 10 ^ i), d = 0 ∨ d = 1 := by
  have heq : (range l).filter (· ∈ S) = S := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨hS hi, hi⟩⟩
  have h := digits_binary_sum l (fun i => if i ∈ S then 1 else 0)
    (fun i => by split <;> simp)
  simpa only [ite_mul, one_mul, zero_mul, ← sum_filter, heq] using h

private theorem digits_shift {m e : ℕ} (hm : 0 < m)
    (hd : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) :
    ∀ d ∈ Nat.digits 10 (10 ^ e * m), d = 0 ∨ d = 1 := by
  rw [Nat.digits_base_pow_mul (by norm_num) hm]
  simp only [List.mem_append, List.mem_replicate]
  rintro d (⟨_, rfl⟩ | h)
  · exact Or.inl rfl
  · exact hd d h

private theorem coprime_core (n : ℕ) (hn : 0 < n) :
    ∃ c a b : ℕ, 0 < c ∧ Nat.Coprime c 10 ∧ n = 2 ^ a * 5 ^ b * c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      obtain ⟨c, a, b, hc, hcop, heq⟩ := ih m (by omega) (by omega)
      refine ⟨c, a + 1, b, hc, hcop, ?_⟩
      rw [heq, pow_succ]
      ring
    by_cases h5 : 5 ∣ n
    · obtain ⟨m, rfl⟩ := h5
      obtain ⟨c, a, b, hc, hcop, heq⟩ := ih m (by omega) (by omega)
      refine ⟨c, a, b + 1, hc, hcop, ?_⟩
      rw [heq, pow_succ]
      ring
    have hcop2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hcop5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
    exact ⟨n, 0, 0, hn, hcop2.mul_right hcop5, by simp⟩

private theorem small_core_witness (h : H2) {k c e : ℕ} (hk : 0 < k)
    (hc : 0 < c) (hcop : Nat.Coprime c 10) (he : e ≤ 3)
    (hsize : 2 ^ e * c < 10 ^ k - 1) :
    ∃ m : ℕ, 0 < m ∧ c ∣ m ∧ (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
      10 ^ e * m < (10 ^ (9 * k) - 1) / 9 := by
  by_cases hrep : ∃ t : ℕ, 0 < t ∧ t + e ≤ 9 * k ∧ (e = 0 → t < 9 * k) ∧
      9 * c ∣ 10 ^ t - 1
  · obtain ⟨t, ht, hlen, hstrict, hd⟩ := hrep
    have hr : 9 * ((10 ^ t - 1) / 9) = 10 ^ t - 1 :=
      Nat.mul_div_cancel' (by simpa using Nat.sub_one_dvd_pow_sub_one 10 t)
    have hd' : c ∣ (10 ^ t - 1) / 9 := by
      rw [← hr] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9) hd
    have hdigit : ∀ d ∈ Nat.digits 10 ((10 ^ t - 1) / 9), d = 0 ∨ d = 1 := by
      rw [← sum_powers]
      exact digits_sum_powers Subset.rfl
    refine ⟨_, repunit_pos ht, hd', hdigit, ?_⟩
    by_cases he0 : e = 0
    · have ht' := hstrict he0
      have hsub : range t ⊂ range (9 * k) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨range_mono ht'.le, ?_⟩
        intro heq
        have hmem : t ∈ range t := heq ▸ mem_range.mpr ht'
        exact (Nat.lt_irrefl t) (mem_range.mp hmem)
      rw [he0, pow_zero, one_mul, ← sum_powers, ← sum_powers]
      exact sum_powers_strict hsub
    · exact shift_lt_repunit (by omega) le_rfl (fun he' => (he0 he').elim)
  · obtain ⟨S, hne, hsub, hproper, hd⟩ := h k c e hk hc hcop he hsize
      (fun t ht hl hs hd => hrep ⟨t, ht, hl, hs, hd⟩)
    refine ⟨_, sum_pos (fun _ _ => by positivity) hne,
      hd, digits_sum_powers hsub, ?_⟩
    apply shift_lt_repunit (l := 9 * k - e) (by omega)
    · rw [← sum_powers]
      exact sum_le_sum_of_subset hsub
    · intro he0
      rw [← sum_powers]
      exact sum_powers_strict (hproper he0)

private theorem below_repunit (h : H2) (k n : ℕ) (hn : 0 < n) (hlt : n < 10 ^ k - 1) :
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
      m < (10 ^ (9 * k) - 1) / 9 := by
  induction k generalizing n with
  | zero => simp at hlt
  | succ k ih =>
    -- These factors divide 10^4 and reduce the modulus to below the preceding cutoff.
    have peel (f : ℕ) (hf : 16 ≤ f) (hfd : f ∣ 10 ^ (4 : ℕ)) (hfn : f ∣ n) :
        ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
          m < (10 ^ (9 * (k + 1)) - 1) / 9 := by
      obtain ⟨v, rfl⟩ := hfn
      have hv : 0 < v := Nat.pos_of_mul_pos_left hn
      have hlarge : 16 * v ≤ f * v := Nat.mul_le_mul_right v hf
      have hk : 0 < k := by
        by_contra! hk
        have heq : k = 0 := by omega
        simp [heq] at hlt
        omega
      have hB : 10 ≤ (10 : ℕ) ^ k := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 10) (show 1 ≤ k by omega)
      have hsmaller : v < 10 ^ k - 1 := by
        rw [pow_succ'] at hlt
        omega
      obtain ⟨m, hm, hdiv, hdig, hbound⟩ := ih v hv hsmaller
      exact ⟨10 ^ 4 * m, by positivity, Nat.mul_dvd_mul hfd hdiv, digits_shift hm hdig,
        shift_lt_repunit (l := 9 * k) (by omega) hbound.le (by omega)⟩
    by_cases h16 : 16 ∣ n
    · exact peel 16 (by norm_num) (by norm_num) h16
    by_cases h625 : 625 ∣ n
    · exact peel 625 (by norm_num) (by norm_num) h625
    obtain ⟨c, a, b, hc, hcop, heq⟩ := coprime_core n hn
    have ha : a ≤ 3 := by
      by_contra! ha
      apply h16
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow 2 (show 4 ≤ a by omega)) _) _
    have hb : b ≤ 3 := by
      by_contra! hb
      apply h625
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow 5 (show 4 ≤ b by omega)) _) _
    let e := max a b
    have he : e ≤ 3 := max_le ha hb
    -- At fixed e, the pure power of 2 is the smallest factor requiring e zeros.
    have h2e : 2 ^ e ≤ (2 : ℕ) ^ a * 5 ^ b := by
      dsimp [e]
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact (Nat.pow_le_pow_left (by norm_num : 2 ≤ 5) b).trans
          (Nat.le_mul_of_pos_left _ (by positivity))
      · rw [max_eq_left h]
        exact Nat.le_mul_of_pos_right _ (by positivity)
    have hdiv : 2 ^ a * 5 ^ b ∣ 10 ^ e := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      exact Nat.mul_dvd_mul (pow_dvd_pow 2 (le_max_left a b)) (pow_dvd_pow 5 (le_max_right a b))
    obtain ⟨m, hm, hcm, hd, hbound⟩ := small_core_witness h (by omega) hc hcop he
      ((Nat.mul_le_mul_right c h2e).trans_lt (heq ▸ hlt))
    exact ⟨10 ^ e * m, by positivity, heq ▸ Nat.mul_dvd_mul hdiv hcm, digits_shift hm hd, hbound⟩

theorem main : H1 → H2 → type_of% @OeisA4290.conjecture := by
  intro h1 h2 k n hn
  rw [h1 k]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [OeisA4290.a_0]
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    exact repunit_pos (by omega)
  · obtain ⟨m, hm, hd, hbits, hlt⟩ := below_repunit h2 k n hpos hn
    have hle : OeisA4290.a n ≤ m := Nat.sInf_le ⟨hm, hd, hbits⟩
    exact hle.trans_lt hlt

end OMA.R_OeisA4290_conjecture_R2

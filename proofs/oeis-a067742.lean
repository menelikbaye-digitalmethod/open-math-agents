import OMAStatements.S_oeis_a067742
import Mathlib

-- Problem: A067742: Number of middle divisors of n, i.e., divisors in the half-open interval [sqrt(n/2), sqrt(n*2)).
-- Upstream: formal-conjectures statements/oeis-a067742.lean:0 (declaration OMA.S_oeis_a067742.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write n = 2^e*m with m odd, and let A be the odd divisors o of n with o^2 ≤ 2n. Split A by whether
(m/o)^2 < 2n. The odd divisors o with (m/o)^2 < 2n correspond to the middle divisors: such an o has
exactly one multiple 2^j*o (j ≤ e) in the middle range, and every middle divisor arises so from its
odd part. The others correspond, by o ↦ m/o, to the odd divisors d with d^2 > 2n. -/

namespace OMA.P_oeis_a067742

open OMA.S_oeis_a067742

private lemma sq_two_pow (j : ℕ) : (2 ^ j) ^ 2 = 4 ^ j := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma odd_dvd_of_dvd {e m o : ℕ} (ho : Odd o) (h : o ∣ 2 ^ e * m) : o ∣ m :=
  Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_two_left.mpr ho).symm.pow_right e) h

private lemma exp_le {e m a o : ℕ} (hm : Odd m) (h : 2 ^ a * o ∣ 2 ^ e * m) : a ≤ e := by
  have h1 : 2 ^ a ∣ 2 ^ e * m := Dvd.dvd.trans (Dvd.intro o rfl) h
  have h2 : 2 ^ a ∣ 2 ^ e :=
    Nat.Coprime.dvd_of_dvd_mul_right ((Nat.coprime_two_left.mpr hm).pow_left a) h1
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2

private lemma two_pow_mul_odd_inj {a b o1 o2 : ℕ} (h1 : Odd o1) (h2 : Odd o2)
    (h : 2 ^ a * o1 = 2 ^ b * o2) : o1 = o2 := by
  rcases le_total a b with hab | hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases c with
    | zero => simpa using h'
    | succ c =>
      exfalso
      have he : Even o1 := ⟨2 ^ c * o2, by rw [h', pow_succ]; ring⟩
      exact (Nat.not_even_iff_odd.mpr h1) he
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases c with
    | zero => simpa using h'
    | succ c =>
      exfalso
      have he : Even o2 := ⟨2 ^ c * o1, by rw [← h', pow_succ]; ring⟩
      exact (Nat.not_even_iff_odd.mpr h2) he

private lemma key (e m : ℕ) (hm : Odd m) :
    ((Nat.divisors (2 ^ e * m)).filter
        (fun d => 2 ^ e * m ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * (2 ^ e * m))).card +
      ((Nat.divisors (2 ^ e * m)).filter (fun d => Odd d ∧ 2 * (2 ^ e * m) < d ^ 2)).card =
      ((Nat.divisors (2 ^ e * m)).filter (fun d => Odd d ∧ d ^ 2 ≤ 2 * (2 ^ e * m))).card := by
  set N := 2 ^ e * m with hN
  have hmpos : 0 < m := hm.pos
  have hN0 : N ≠ 0 := by rw [hN]; exact (Nat.mul_pos (by positivity) hmpos).ne'
  have hpar : ∀ x : ℕ, Odd x → x ^ 2 ≠ 2 * N := by
    intro x hx h
    have := hx.pow (n := 2)
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr this) (even_two_mul N)
  have ex : ∀ o : ℕ, ∃ j : ℕ, o = 0 ∨ 2 * N ≤ 4 ^ (j + 1) * o ^ 2 := by
    intro o
    rcases Nat.eq_zero_or_pos o with h0 | hpos
    · exact ⟨0, Or.inl h0⟩
    · refine ⟨N, Or.inr ?_⟩
      have h1 : N < 4 ^ N := Nat.lt_pow_self (by norm_num)
      have h2 : 0 < o ^ 2 := pow_pos hpos 2
      calc 2 * N ≤ 4 ^ (N + 1) := by rw [pow_succ]; linarith
        _ ≤ 4 ^ (N + 1) * o ^ 2 := Nat.le_mul_of_pos_right _ h2
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Nat.divisors N).filter (fun d => Odd d ∧ d ^ 2 ≤ 2 * N)) (p := fun o => (m / o) ^ 2 < 2 * N)]
  congr 1
  · -- middle divisors ↔ odd divisors o with o^2 ≤ 2N and (m/o)^2 < 2N
    symm
    refine Finset.card_bij (fun o _ => 2 ^ Nat.find (ex o) * o) ?_ ?_ ?_
    · intro o ho
      simp only [Finset.mem_filter, Nat.mem_divisors] at ho ⊢
      obtain ⟨⟨⟨hoN, -⟩, hodd, hsq⟩, hQ⟩ := ho
      have hpos : 0 < o := hodd.pos
      have hspec : 2 * N ≤ 4 ^ (Nat.find (ex o) + 1) * o ^ 2 :=
        (Nat.find_spec (ex o)).resolve_left (by omega)
      have hmin : ∀ k < Nat.find (ex o), ¬(o = 0 ∨ 2 * N ≤ 4 ^ (k + 1) * o ^ 2) :=
        fun k hk => Nat.find_min (ex o) hk
      have hom : o ∣ m := odd_dvd_of_dvd hodd hoN
      obtain ⟨o', hm'⟩ := hom
      have hdiv : m / o = o' := by rw [hm', Nat.mul_div_cancel_left o' hpos]
      rw [hdiv] at hQ
      have ho'pos : 0 < o' := by
        rcases Nat.eq_zero_or_pos o' with h | h
        · rw [h, mul_zero] at hm'; omega
        · exact h
      have hlt : o' < 2 * 2 ^ e * o := by
        have : o' * o' < (2 * 2 ^ e * o) * o' := by
          calc o' * o' = o' ^ 2 := (sq o').symm
            _ < 2 * N := hQ
            _ = (2 * 2 ^ e * o) * o' := by rw [hN, hm']; ring
        exact Nat.lt_of_mul_lt_mul_right this
      have hPe : 2 * N ≤ 4 ^ (e + 1) * o ^ 2 := by
        have h4 : (4 : ℕ) ^ (e + 1) = (2 * 2 ^ e) * (2 * 2 ^ e) := by
          rw [pow_succ, ← sq_two_pow]; ring
        rw [h4, hN, hm']
        calc 2 * (2 ^ e * (o * o')) = (2 * 2 ^ e * o) * o' := by ring
          _ ≤ (2 * 2 ^ e * o) * (2 * 2 ^ e * o) := Nat.mul_le_mul_left _ hlt.le
          _ = (2 * 2 ^ e) * (2 * 2 ^ e) * o ^ 2 := by ring
      have hjle : Nat.find (ex o) ≤ e := Nat.find_min' (ex o) (Or.inr hPe)
      generalize Nat.find (ex o) = j at hspec hmin hjle ⊢
      refine ⟨⟨?_, hN0⟩, ?_, ?_⟩
      · rw [hN, hm']
        exact Nat.mul_dvd_mul (pow_dvd_pow 2 hjle) (Dvd.intro o' rfl)
      · rw [mul_pow, sq_two_pow]
        rw [pow_succ] at hspec
        nlinarith
      · rw [mul_pow, sq_two_pow]
        cases j with
        | zero =>
          simp only [pow_zero, one_mul]
          exact lt_of_le_of_ne hsq (hpar o hodd)
        | succ k =>
          have := hmin k (by omega)
          push_neg at this
          exact this.2
    · intro o1 ho1 o2 ho2 h
      simp only [Finset.mem_filter, Nat.mem_divisors] at ho1 ho2
      exact two_pow_mul_odd_inj ho1.1.2.1 ho2.1.2.1 h
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdN, -⟩, hmid1, hmid2⟩ := hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [zero_dvd_iff] at hdN
        exact hN0 hdN
      obtain ⟨a, o, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd0
      have hpos : 0 < o := hodd.pos
      have hoN : o ∣ N := Dvd.dvd.trans (Dvd.intro_left _ rfl) hdN
      have ha : a ≤ e := exp_le hm (hN ▸ hdN)
      have hsqd : (2 ^ a * o) ^ 2 = 4 ^ a * o ^ 2 := by rw [mul_pow, sq_two_pow]
      have hole : o ^ 2 ≤ (2 ^ a * o) ^ 2 := by
        rw [hsqd]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      refine ⟨o, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨hoN, hN0⟩, hodd, le_of_lt (lt_of_le_of_lt hole hmid2)⟩, ?_⟩
        have hom : o ∣ m := odd_dvd_of_dvd hodd (hN ▸ hoN)
        obtain ⟨o', hm'⟩ := hom
        have hdiv : m / o = o' := by rw [hm', Nat.mul_div_cancel_left o' hpos]
        rw [hdiv]
        have hodd' : Odd o' := Nat.Odd.of_mul_right (hm' ▸ hm)
        have ho'pos : 0 < o' := hodd'.pos
        have h1 : 2 ^ e * (o * o') ≤ 2 * (4 ^ a * o ^ 2) := by
          rw [← hsqd, ← hm']
          exact hmid1
        have h2 : 2 ^ e * o' ≤ 2 * 4 ^ a * o := by
          have : o * (2 ^ e * o') ≤ o * (2 * 4 ^ a * o) := by
            calc o * (2 ^ e * o') = 2 ^ e * (o * o') := by ring
              _ ≤ 2 * (4 ^ a * o ^ 2) := h1
              _ = o * (2 * 4 ^ a * o) := by ring
          exact Nat.le_of_mul_le_mul_left this hpos
        have h3 : 4 ^ a ≤ 2 ^ e * 2 ^ e := by
          rw [← sq_two_pow, sq]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
            (Nat.pow_le_pow_right (by norm_num) ha)
        have h4 : o' ≤ 2 * 2 ^ e * o := by
          have : 2 ^ e * o' ≤ 2 ^ e * (2 * 2 ^ e * o) := by
            calc 2 ^ e * o' ≤ 2 * 4 ^ a * o := h2
              _ ≤ 2 * (2 ^ e * 2 ^ e) * o := by gcongr
              _ = 2 ^ e * (2 * 2 ^ e * o) := by ring
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        have h5 : o' < 2 * 2 ^ e * o := by
          rcases h4.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [h] at hodd'
            exact (Nat.not_even_iff_odd.mpr hodd') ⟨2 ^ e * o, by ring⟩
        calc o' ^ 2 = o' * o' := sq o'
          _ < (2 * 2 ^ e * o) * o' := Nat.mul_lt_mul_of_pos_right h5 ho'pos
          _ = 2 * N := by rw [hN, hm']; ring
      · show 2 ^ Nat.find (ex o) * o = 2 ^ a * o
        have hfind : Nat.find (ex o) = a := by
          rw [Nat.find_eq_iff]
          refine ⟨Or.inr ?_, ?_⟩
          · rw [pow_succ]
            rw [hsqd] at hmid1
            nlinarith
          · intro k hk
            rintro (h | h)
            · omega
            · have hk4 : 4 ^ (k + 1) ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) hk
              have : 4 ^ (k + 1) * o ^ 2 ≤ 4 ^ a * o ^ 2 := Nat.mul_le_mul_right _ hk4
              rw [hsqd] at hmid2
              linarith
        rw [hfind]
  · -- odd divisors d with d^2 > 2N ↔ odd divisors o with o^2 ≤ 2N and (m/o)^2 ≥ 2N, via o = m/d
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdN, -⟩, hodd, hd2⟩ := hd
      have hpos : 0 < d := hodd.pos
      have hdm : d ∣ m := odd_dvd_of_dvd hodd hdN
      obtain ⟨o, hm'⟩ := hdm
      have hdiv : m / d = o := by rw [hm', Nat.mul_div_cancel_left o hpos]
      rw [hdiv]
      have hoddo : Odd o := Nat.Odd.of_mul_right (hm' ▸ hm)
      have hopos : 0 < o := hoddo.pos
      have hdiv' : m / o = d := by rw [hm', Nat.mul_div_cancel d hopos]
      refine ⟨⟨⟨?_, hN0⟩, hoddo, ?_⟩, ?_⟩
      · rw [hN, hm']
        exact Dvd.dvd.mul_left (Dvd.intro_left d rfl) _
      · by_contra hc
        push_neg at hc
        have hmN : m ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left m (by positivity)
        have e1 : o ^ 2 * d ^ 2 = m * m := by rw [hm']; ring
        have e2 : m * m ≤ N * N := Nat.mul_le_mul hmN hmN
        have e3 : (2 * N) * (2 * N) < o ^ 2 * d ^ 2 := Nat.mul_lt_mul'' hc hd2
        nlinarith
      · rw [hdiv']
        exact not_lt.mpr hd2.le
    · intro d1 hd1 d2 hd2 h
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h1 : d1 ∣ m := odd_dvd_of_dvd hd1.2.1 hd1.1.1
      have h2 : d2 ∣ m := odd_dvd_of_dvd hd2.2.1 hd2.1.1
      rw [← Nat.div_div_self h1 hmpos.ne', ← Nat.div_div_self h2 hmpos.ne']
      exact congrArg (fun x => m / x) h
    · intro o ho
      simp only [Finset.mem_filter, Nat.mem_divisors] at ho
      obtain ⟨⟨⟨hoN, -⟩, hodd, hsq⟩, hQ⟩ := ho
      have hpos : 0 < o := hodd.pos
      have hom : o ∣ m := odd_dvd_of_dvd hodd hoN
      obtain ⟨o', hm'⟩ := hom
      have hdiv : m / o = o' := by rw [hm', Nat.mul_div_cancel_left o' hpos]
      rw [hdiv] at hQ
      have hodd' : Odd o' := Nat.Odd.of_mul_right (hm' ▸ hm)
      have ho'pos : 0 < o' := hodd'.pos
      refine ⟨o', ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, hN0⟩, hodd', ?_⟩
        · rw [hN, hm']
          exact Dvd.dvd.mul_left (Dvd.intro_left o rfl) _
        · push_neg at hQ
          exact lt_of_le_of_ne hQ (hpar o' hodd').symm
      · show m / o' = o
        rw [hm', Nat.mul_div_cancel o ho'pos]

end OMA.P_oeis_a067742

open OMA.P_oeis_a067742 in
theorem OMA.solution : type_of% @OMA.S_oeis_a067742.main := by
  intro n hn
  have c1 : ∀ d : ℕ, (Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt (2 * (n : ℝ))) ↔
      (n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n) := by
    intro d
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      Real.lt_sqrt (by positivity)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : (n : ℝ) ≤ ((2 * d ^ 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : ((d ^ 2 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    · rintro ⟨h1, h2⟩
      have h1' : (n : ℝ) ≤ ((2 * d ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2' : ((d ^ 2 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h1' h2'
      constructor <;> linarith
  have c2 : ∀ d : ℕ, (Odd d ∧ (d : ℝ) ≤ Real.sqrt (2 * (n : ℝ))) ↔ (Odd d ∧ d ^ 2 ≤ 2 * n) := by
    intro d
    rw [Real.le_sqrt (by positivity) (by positivity)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : ((d ^ 2 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h2' : ((d ^ 2 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2'
      linarith
  have c3 : ∀ d : ℕ, (Odd d ∧ Real.sqrt (2 * (n : ℝ)) < (d : ℝ)) ↔ (Odd d ∧ 2 * n < d ^ 2) := by
    intro d
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : ((2 * n : ℕ) : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h2' : ((2 * n : ℕ) : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2'
      linarith
  rw [OMA.S_oeis_a067742.a, Finset.filter_congr (fun d _ => c1 d), Finset.filter_congr (fun d _ => c2 d),
    Finset.filter_congr (fun d _ => c3 d)]
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have := key e m hm
  omega

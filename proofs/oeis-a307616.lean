import OMAStatements.S_oeis_a307616
import Mathlib

namespace OMA.A307616Disproof

open OMA.S_oeis_a307616

/-- Explicit list of `1` and all prime powers `≤ 77`. -/
private def ppList77 : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32,
   37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73]

private lemma prime_pow_of_prime (p e : ℕ) (hp : p.Prime := by norm_num) (he : 0 < e := by norm_num) :
    isPrimePowerOrOne (p ^ e) :=
  Or.inr ⟨p, e, hp.prime, he, rfl⟩

private lemma isPPOrOne_of_mem_ppList77 {x : ℕ} (hx : x ∈ ppList77) :
    isPrimePowerOrOne x := by
  simp only [ppList77, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, prime_pow_of_prime 2 1, prime_pow_of_prime 3 1, prime_pow_of_prime 2 2,
    prime_pow_of_prime 5 1, prime_pow_of_prime 7 1, prime_pow_of_prime 2 3, prime_pow_of_prime 3 2,
    prime_pow_of_prime 11 1, prime_pow_of_prime 13 1, prime_pow_of_prime 2 4,
    prime_pow_of_prime 17 1, prime_pow_of_prime 19 1, prime_pow_of_prime 23 1,
    prime_pow_of_prime 5 2, prime_pow_of_prime 3 3, prime_pow_of_prime 29 1,
    prime_pow_of_prime 31 1, prime_pow_of_prime 2 5, prime_pow_of_prime 37 1,
    prime_pow_of_prime 41 1, prime_pow_of_prime 43 1, prime_pow_of_prime 47 1,
    prime_pow_of_prime 7 2, prime_pow_of_prime 53 1, prime_pow_of_prime 59 1,
    prime_pow_of_prime 61 1, prime_pow_of_prime 2 6, prime_pow_of_prime 67 1,
    prime_pow_of_prime 71 1, prime_pow_of_prime 73 1]

private lemma gcd_mul_of_coprime {a b k : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) k = Nat.gcd a k * Nat.gcd b k := by
  rw [Nat.gcd_comm, hcop.gcd_mul, Nat.gcd_comm k a, Nat.gcd_comm k b]

/-- Necessary condition for `validA307616 n k`: if `a * b ≤ n` with `2 ≤ a, b` and `Nat.Coprime a b`,
then `a ∣ k ∨ b ∣ k`. -/
private lemma dvd_or_dvd_of_valid {n k a b : ℕ} (hv : validA307616 n k)
    (ha : 2 ≤ a := by norm_num) (hb : 2 ≤ b := by norm_num) (hcop : Nat.Coprime a b := by norm_num)
    (hle : a * b ≤ n := by norm_num) :
    a ∣ k ∨ b ∣ k := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hna, hnb⟩
  have h1 : 1 ≤ a * b := by nlinarith
  have hpp := hv.2 (a * b) h1 hle
  have hga_lt : Nat.gcd a k < a := by
    have hle' := Nat.gcd_le_left k (by omega : 0 < a)
    by_contra hge
    have heq : Nat.gcd a k = a := by omega
    exact hna (heq ▸ Nat.gcd_dvd_right a k)
  have hgb_lt : Nat.gcd b k < b := by
    have hle' := Nat.gcd_le_left k (by omega : 0 < b)
    by_contra hge
    have heq : Nat.gcd b k = b := by omega
    exact hnb (heq ▸ Nat.gcd_dvd_right b k)
  have hga_pos : 0 < Nat.gcd a k := Nat.gcd_pos_of_pos_left k (by omega)
  have hgb_pos : 0 < Nat.gcd b k := Nat.gcd_pos_of_pos_left k (by omega)
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a k
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_left b k
  have hdiv_a_eq : a / Nat.gcd a k = qa := Nat.div_eq_of_eq_mul_right hga_pos hqa
  have hdiv_b_eq : b / Nat.gcd b k = qb := Nat.div_eq_of_eq_mul_right hgb_pos hqb
  have hqa2 : 2 ≤ qa := by
    by_contra hlt
    have : qa = 0 ∨ qa = 1 := by omega
    rcases this with rfl | rfl <;> nlinarith
  have hqb2 : 2 ≤ qb := by
    by_contra hlt
    have : qb = 0 ∨ qb = 1 := by omega
    rcases this with rfl | rfl <;> nlinarith
  have hprod_eq : a * b / Nat.gcd (a * b) k = qa * qb := by
    rw [gcd_mul_of_coprime hcop]
    apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos hga_pos hgb_pos)
    calc a * b = (Nat.gcd a k * qa) * (Nat.gcd b k * qb) := by rw [← hqa, ← hqb]
      _ = Nat.gcd a k * Nat.gcd b k * (qa * qb) := by ring
  have hcop_q : Nat.Coprime qa qb :=
    (hcop.coprime_dvd_left ⟨Nat.gcd a k, by rw [mul_comm, ← hqa]⟩).coprime_dvd_right
      ⟨Nat.gcd b k, by rw [mul_comm, ← hqb]⟩
  rw [hprod_eq] at hpp
  rcases hpp with h1' | hpp'
  · nlinarith
  · rw [isPrimePow_nat_iff] at hpp'
    rcases hpp' with ⟨p, e, hp, he, hpe⟩
    have hp1 : p ∣ qa := by
      have hqa_dvd : qa ∣ p ^ e := ⟨qb, hpe⟩
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hqa_dvd
      cases r with
      | zero => rw [pow_zero] at hr; omega
      | succ r' => rw [hr]; exact dvd_pow_self p (by omega)
    have hp2 : p ∣ qb := by
      have hqb_dvd : qb ∣ p ^ e := ⟨qa, by rw [mul_comm, ← hpe]⟩
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hqb_dvd
      cases r with
      | zero => rw [pow_zero] at hr; omega
      | succ r' => rw [hr]; exact dvd_pow_self p (by omega)
    have hp_dvd1 : p ∣ 1 := by
      have h := Nat.dvd_gcd hp1 hp2
      rwa [hcop_q.gcd_eq_one] at h
    exact hp.not_dvd_one hp_dvd1

/-- Helper: `a ∣ k` implies `a ≤ k` when `1 ≤ k`. -/
private lemma le_of_dvd_pos {a k : ℕ} (hk : 1 ≤ k) (h : a ∣ k) : a ≤ k :=
  Nat.le_of_dvd (by omega) h

private lemma dvd_mul3 {a b c k : ℕ} (ha : a ∣ k) (hb : b ∣ k) (hc : c ∣ k)
    (hab : Nat.Coprime a b := by norm_num) (hac : Nat.Coprime a c := by norm_num)
    (hbc : Nat.Coprime b c := by norm_num) : a * b * c ∣ k :=
  (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd (hab.mul_dvd_of_dvd_of_dvd ha hb) hc

private lemma dvd_mul4 {a b c d k : ℕ} (ha : a ∣ k) (hb : b ∣ k) (hc : c ∣ k) (hd : d ∣ k)
    (hab : Nat.Coprime a b := by norm_num) (hac : Nat.Coprime a c := by norm_num)
    (hbc : Nat.Coprime b c := by norm_num) (had : Nat.Coprime a d := by norm_num)
    (hbd : Nat.Coprime b d := by norm_num) (hcd : Nat.Coprime c d := by norm_num) :
    a * b * c * d ∣ k :=
  ((had.mul_left hbd).mul_left hcd).mul_dvd_of_dvd_of_dvd (dvd_mul3 ha hb hc hab hac hbc) hd

/-- Pure elementary lower bound: `validA307616 76 k → 360 ≤ k` (and if `¬(8∣k ∧ 3∣k ∧ 5∣k)` then `1260 ≤ k`). -/
private lemma valid76_structure {k : ℕ} (hv : validA307616 76 k) :
    (8 ∣ k ∧ 3 ∣ k ∧ 5 ∣ k ∧ (9 ∣ k ∨ 7 ∣ k)) ∨ 1260 ≤ k := by
  have hk1 : 1 ≤ k := hv.1
  by_cases h4 : 4 ∣ k
  · by_cases h3 : 3 ∣ k
    · by_cases h5 : 5 ∣ k
      · by_cases h8 : 8 ∣ k
        · left
          refine ⟨h8, h3, h5, dvd_or_dvd_of_valid hv⟩
        · right
          have h7 : 7 ∣ k := (dvd_or_dvd_of_valid hv (a := 8) (b := 7)).resolve_left h8
          have h9 : 9 ∣ k := (dvd_or_dvd_of_valid hv (a := 8) (b := 9)).resolve_left h8
          have hdvd : 4 * 9 * 5 * 7 ∣ k :=
            dvd_mul4 h4 h9 h5 h7
          exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)
      · right
        have h8 : 8 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 8)).resolve_left h5
        have h9 : 9 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 9)).resolve_left h5
        have h7 : 7 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 7)).resolve_left h5
        have h11 : 11 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 11)).resolve_left h5
        have hdvd : 8 * 9 * 7 * 11 ∣ k :=
          dvd_mul4 h8 h9 h7 h11
        exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)
    · right
      have h11 : 11 ∣ k := (dvd_or_dvd_of_valid hv (a := 3) (b := 11)).resolve_left h3
      have h13 : 13 ∣ k := (dvd_or_dvd_of_valid hv (a := 3) (b := 13)).resolve_left h3
      have h17 : 17 ∣ k := (dvd_or_dvd_of_valid hv (a := 3) (b := 17)).resolve_left h3
      have hdvd : 11 * 13 * 17 ∣ k :=
        dvd_mul3 h11 h13 h17
      exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)
  · right
    have h11 : 11 ∣ k := (dvd_or_dvd_of_valid hv (a := 4) (b := 11)).resolve_left h4
    have h13 : 13 ∣ k := (dvd_or_dvd_of_valid hv (a := 4) (b := 13)).resolve_left h4
    have h17 : 17 ∣ k := (dvd_or_dvd_of_valid hv (a := 4) (b := 17)).resolve_left h4
    have hdvd : 11 * 13 * 17 ∣ k :=
      dvd_mul3 h11 h13 h17
    exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)

private lemma valid76_ge_360 {k : ℕ} (hv : validA307616 76 k) : 360 ≤ k := by
  rcases valid76_structure hv with ⟨h8, h3, h5, h9 | h7⟩ | hge
  · have hdvd : 8 * 9 * 5 ∣ k :=
      dvd_mul3 h8 h9 h5
    exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
  · have hdvd : 8 * 3 * 5 * 7 ∣ k :=
      dvd_mul4 h8 h3 h5 h7
    exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
  · omega

private lemma valid77_ge_840 {k : ℕ} (hv : validA307616 77 k) : 840 ≤ k := by
  have hv76 : validA307616 76 k := ⟨hv.1, fun i hi1 hi76 => hv.2 i hi1 (by omega)⟩
  rcases valid76_structure hv76 with ⟨h8, h3, h5, _⟩ | hge
  · rcases dvd_or_dvd_of_valid hv (a := 7) (b := 11) with h7 | h11
    · have hdvd : 8 * 3 * 5 * 7 ∣ k :=
        dvd_mul4 h8 h3 h5 h7
      exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
    · have hdvd : 8 * 3 * 5 * 11 ∣ k :=
        dvd_mul4 h8 h3 h5 h11
      exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
  · omega

private lemma valid_76_360 : validA307616 76 360 := by
  refine ⟨by omega, fun i hi1 hi76 => ?_⟩
  have hchk : ∀ j : Fin 77, 1 ≤ j.1 → (j.1 / Nat.gcd j.1 360) ∈ ppList77 := by decide
  exact isPPOrOne_of_mem_ppList77 (hchk ⟨i, by omega⟩ hi1)

private lemma valid_77_840 : validA307616 77 840 := by
  refine ⟨by omega, fun i hi1 hi77 => ?_⟩
  have hchk : ∀ j : Fin 78, 1 ≤ j.1 → (j.1 / Nat.gcd j.1 840) ∈ ppList77 := by decide
  exact isPPOrOne_of_mem_ppList77 (hchk ⟨i, by omega⟩ hi1)

private lemma a307616_76 : a307616 76 = 360 := by
  classical
  unfold a307616
  apply le_antisymm
  · exact Nat.find_min' _ valid_76_360
  · exact valid76_ge_360 (Nat.find_spec _)

private lemma a307616_77 : a307616 77 = 840 := by
  classical
  unfold a307616
  apply le_antisymm
  · exact Nat.find_min' _ valid_77_840
  · exact valid77_ge_840 (Nat.find_spec _)

theorem refute :
    ¬ (∀ n : ℕ, 20 ≤ n →
        a307616 n = a307616 (n - 1) * a284600 (a307616 (n - 1) / Nat.gcd (a307616 (n - 1)) n)) := by
  intro h
  have h77 := h 77 (by omega)
  rw [show (77 - 1 : ℕ) = 76 by rfl, a307616_76, a307616_77] at h77
  have hdvd : 360 ∣ 840 := ⟨_, h77⟩
  norm_num at hdvd

end OMA.A307616Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307616.main) :=
  OMA.A307616Disproof.refute

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @MacChan1203

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R2

-- Bound the number of residual primes supplied by the binary factor.
def H1 : Prop := ∃ B : ℕ, ∀ p k e C, ((p = 5 ∧ k = 1 ∧ e = 3 ∧ C = 405) ∨
    (p = 11 ∧ k = 2 ∧ e = 3 ∧ C = 891) ∨ (p = 17 ∧ k = 1 ∧ e = 2 ∧ C = 459)) →
  ∀ T : Finset ℕ, (∀ x ∈ T, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) → p ∉ T → Odd ((∑ x ∈ T, (x+1).factorization 2)+k+7) →
  ((∑ x ∈ T, (x+1).factorization 2)+k+7).factorization 3 = 0 → (∑ x ∈ T, (x+1).factorization 3) = e →
  (2^((∑ x ∈ T, (x+1).factorization 2)+k+7)+1)*(∏ x ∈ T, (x+1)) = 2^((∑ x ∈ T, (x+1).factorization 2))*C*(∏ x ∈ T, x) →
  (T.filter (fun q => ¬ 3 ∣ q+1 ∧ q ∣ (2^((∑ x ∈ T, (x+1).factorization 2)+k+7)+1))).card ≤ B

-- Bound the number of residual primes supplied by a successor in the support.
def H2 : Prop := ∃ B : ℕ, ∀ p k e C, ((p = 5 ∧ k = 1 ∧ e = 3 ∧ C = 405) ∨
    (p = 11 ∧ k = 2 ∧ e = 3 ∧ C = 891) ∨ (p = 17 ∧ k = 1 ∧ e = 2 ∧ C = 459)) →
  ∀ T : Finset ℕ, (∀ x ∈ T, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) → p ∉ T → Odd ((∑ x ∈ T, (x+1).factorization 2)+k+7) →
  ((∑ x ∈ T, (x+1).factorization 2)+k+7).factorization 3 = 0 → (∑ x ∈ T, (x+1).factorization 3) = e →
  (2^((∑ x ∈ T, (x+1).factorization 2)+k+7)+1)*(∏ x ∈ T, (x+1)) = 2^((∑ x ∈ T, (x+1).factorization 2))*C*(∏ x ∈ T, x) →
  (T.filter (fun q => ¬ 3 ∣ q+1 ∧ ∃ y ∈ T, q ∣ y+1)).card ≤ B

-- A product estimate for positive integer denominators.
lemma packing_prod_bound (T : Finset ℕ) (m : ℕ)
    (hpos : ∀ x ∈ T, 0 < x) (hm : ∀ x ∈ T, m ≤ x) :
    (∏ x ∈ T, (x+1)) ≤ 2 ^ T.card * (∏ x ∈ T, x) ∧
    m * (∏ x ∈ T, (x+1)) ≤ (m + 2 ^ T.card) * (∏ x ∈ T, x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hposT : ∀ y ∈ T, 0 < y := fun y hy => hpos y (Finset.mem_insert_of_mem hy)
    have hmT : ∀ y ∈ T, m ≤ y := fun y hy => hm y (Finset.mem_insert_of_mem hy)
    have hxpos := hpos x (Finset.mem_insert_self x T)
    have hmx := hm x (Finset.mem_insert_self x T)
    obtain ⟨h₁, h₂⟩ := ih hposT hmT
    simp only [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ]
    constructor
    · calc
        _ ≤ (2*x) * (2 ^ T.card * (∏ y ∈ T, y)) :=
          Nat.mul_le_mul (by omega) h₁
        _ = _ := by ring
    · calc
        m * ((x + 1) * (∏ y ∈ T, (y+1))) =
            x * (m * (∏ y ∈ T, (y+1))) + m * (∏ y ∈ T, (y+1)) := by ring
        _ ≤ x * ((m + 2 ^ T.card) * (∏ y ∈ T, y)) +
            x * (2 ^ T.card * (∏ y ∈ T, y)) :=
          Nat.add_le_add (Nat.mul_le_mul_left x h₂) (Nat.mul_le_mul hmx h₁)
        _ = _ := by ring

lemma packing_min (T : Finset ℕ) (n d c : ℕ) (hcard : T.card ≤ n)
    (hd : 0 < d) (hpos : ∀ x ∈ T, 0 < x) (hne : T.Nonempty)
    (hbal : d * (∏ x ∈ T, (x+1)) = c * (∏ x ∈ T, x)) :
    ∃ m ∈ T, m ≤ d * 2^n := by
  let m := T.min' hne
  refine ⟨m, T.min'_mem hne, ?_⟩
  have hprod : 0 < ∏ x ∈ T, x := Finset.prod_pos hpos
  have hlt : (∏ x ∈ T, x) < (∏ x ∈ T, (x+1)) :=
    Finset.prod_lt_prod_of_nonempty hpos (fun x _ => Nat.lt_succ_self x) hne
  have hdc : d < c := by
    by_contra! h
    have hbad := Nat.mul_le_mul_right (∏ x ∈ T, x) h
    have hbad' : d * (∏ x ∈ T, (x+1)) ≤ d * (∏ x ∈ T, x) := by rw [hbal]; exact hbad
    exact (not_lt_of_ge hbad') (Nat.mul_lt_mul_of_pos_left hlt hd)
  have hpacking := (packing_prod_bound T m hpos (fun x hx => T.min'_le x hx)).2
  have hh : (m*c) * (∏ x ∈ T, x) ≤ (d * (m + 2 ^ T.card)) * (∏ x ∈ T, x) := by
    calc
      (m*c) * (∏ x ∈ T, x) = m * (c * (∏ x ∈ T, x)) := by ring
      _ = m * (d * (∏ x ∈ T, (x+1))) := by rw [hbal]
      _ = d * (m * (∏ x ∈ T, (x+1))) := by ring
      _ ≤ d * ((m + 2 ^ T.card) * (∏ x ∈ T, x)) := Nat.mul_le_mul_left d hpacking
      _ = _ := by ring
  have hc : m*c ≤ d * (m + 2 ^ T.card) := Nat.le_of_mul_le_mul_right hh hprod
  have hm : m ≤ d * 2 ^ T.card := by
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hdc)
    nlinarith only [h,hc]
  exact hm.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) hcard))

-- Remove a small denominator and induct on the remaining number of factors.
lemma packing_bound (n D : ℕ) :
    ∃ B : ℕ, ∀ (T : Finset ℕ) (d c : ℕ), T.card ≤ n → 0 < d → d ≤ D →
      (∀ x ∈ T, 0 < x) →
      d * (∏ x ∈ T, (x+1)) = c * (∏ x ∈ T, x) → ∀ x ∈ T, x ≤ B := by
  induction n generalizing D with
  | zero =>
    refine ⟨0, ?_⟩
    intro T d c hn _ _ _ _ x hx
    have hemp : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hemp] at hx
  | succ n ih =>
    let M := D * 2^(n+1)
    obtain ⟨B, hB⟩ := ih (D * (M+1))
    refine ⟨max M B, ?_⟩
    intro T d c hn hd hD hpos hbal x hx
    obtain ⟨m, hm, hsmall⟩ := packing_min T (n+1) d c hn hd hpos ⟨x,hx⟩ hbal
    have hmM : m ≤ M := hsmall.trans (Nat.mul_le_mul_right _ hD)
    by_cases heq : x = m
    · exact heq ▸ hmM.trans (le_max_left _ _)
    · have hcard : (T.erase m).card ≤ n := by
        rw [Finset.card_erase_of_mem hm]
        omega
      have hprod1 := Finset.mul_prod_erase T (fun z : ℕ => z+1) hm
      have hprod2 := Finset.mul_prod_erase T (fun z : ℕ => z) hm
      have hred : (d*(m+1)) * (∏ z ∈ T.erase m, (z+1)) =
          (c*m) * (∏ z ∈ T.erase m, z) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, hprod1, hprod2]
        exact hbal
      exact (hB (T.erase m) (d*(m+1)) (c*m) hcard (by positivity)
        (Nat.mul_le_mul hD (Nat.add_le_add_right hmM 1))
        (fun z hz => hpos z (Finset.mem_of_mem_erase hz)) hred x
        (Finset.mem_erase.mpr ⟨heq,hx⟩)).trans (le_max_right _ _)

-- The primes outside the two counted classes each use at least one factor of three.
lemma support_count (T : Finset ℕ) (seed : ℕ)
    (hprime : ∀ q ∈ T, Nat.Prime q)
    (hsource : ∀ q ∈ T, q ∣ seed * (∏ y ∈ T, (y + 1))) :
    T.card ≤ (T.filter (fun q => ¬ 3 ∣ q + 1 ∧ q ∣ seed)).card +
      (T.filter (fun q => ¬ 3 ∣ q + 1 ∧ ∃ y ∈ T, q ∣ y + 1)).card +
      ∑ x ∈ T, (x + 1).factorization 3 := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  by_cases hthree : 3 ∣ q + 1
  · have hone : 1 ≤ (q + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp (by simpa using hthree)
    omega
  · rcases (hprime q hq).dvd_mul.mp (hsource q hq) with hseed | hprod
    · simp [hthree, hseed] <;> omega
    · obtain ⟨y, hy, hqy⟩ := (Prime.dvd_finsetProd_iff (hprime q hq).prime (fun y => y + 1)).mp hprod
      have hex : ∃ y ∈ T, q ∣ y + 1 := ⟨y, hy, hqy⟩
      simp [hthree, hex] <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
  obtain ⟨B, hB⟩ := packing_bound (b₁ + b₂ + 3 + 1) 512
  refine ⟨B, ?_⟩
  intro p k e C hcase T hT hp hodd hthree hval hbal
  let s := ∑ x ∈ T, (x+1).factorization 2
  let A := s+k+7
  have hk : k = 1 ∨ k = 2 := by rcases hcase with h | h | h <;> omega
  have he : e ≤ 3 := by rcases hcase with h | h | h <;> omega
  have hsource := h₁ p k e C hcase T hT hp hodd hthree hval hbal
  have hlink := h₂ p k e C hcase T hT hp hodd hthree hval hbal
  have hdvd (q : ℕ) (hq : q ∈ T) :
      q ∣ (2^A+1) * ∏ y ∈ T, (y+1) := by
    rw [show (2^A+1) * (∏ y ∈ T, (y+1)) = _ from hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun z : ℕ => z) hq) _
  have hcard := support_count T (2^A + 1) (fun q hq => (hT q hq).1) hdvd
  change (T.filter (fun q => ¬ 3 ∣ q+1 ∧ q ∣ 2^A+1)).card ≤ b₁ at hsource
  have hbound : T.card ≤ b₁ + b₂ + 3 := by omega
  have hpower : (2:ℕ)^A = 2^s * 2^(k+7) := by
    simp only [A, Nat.add_assoc, pow_add]
  have hnot : 2^A ∉ T := by
    intro hm
    have hprime := (hT _ hm).1
    have htwo : 2 ∣ (2:ℕ)^A := dvd_pow_self 2 (by dsimp [A]; omega)
    have htwoeq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp htwo
    have hbig := A.lt_two_pow_self
    dsimp [A] at hbig htwoeq
    omega
  let S := insert (2^A) T
  have hsize : S.card ≤ b₁ + b₂ + 3 + 1 := by
    simpa only [S, Finset.card_insert_of_notMem hnot, Nat.add_le_add_iff_right] using hbound
  have hpos (x : ℕ) (hx : x ∈ S) : 0 < x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · positivity
    · exact (hT x hx).1.pos
  have hD : (2:ℕ)^(k+7) ≤ 512 := by rcases hk with rfl | rfl <;> decide
  have hexact : 2^(k+7) * (∏ x ∈ S, (x+1)) = C * (∏ x ∈ S, x) := by
    simp only [S, Finset.prod_insert hnot]
    calc
      _ = 2^(k+7) * ((2^A+1) * (∏ x ∈ T, (x+1))) := by rfl
      _ = 2^(k+7) * (2^s*C*(∏ x ∈ T, x)) := by rw [show (2^A+1) * (∏ x ∈ T, (x+1)) = _ from hbal]
      _ = _ := by rw [hpower]; ring
  have hx := hB S (2^(k+7)) C hsize (by positivity) hD hpos hexact (2^A) (Finset.mem_insert_self _ _)
  exact A.lt_two_pow_self.le.trans hx

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R2

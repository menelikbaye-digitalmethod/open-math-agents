import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2
import Mathlib

/-!
# Removing repeated and bounded primes from the factorial count

For a prime larger than twice the window width, the window contains at most
one multiple of that prime. Adding the gap from that multiple to the common
endpoint preserves all Kummer carries. Consequently, after the exceptional
endpoints from H2 are removed, every endpoint passing the first-power tests
in H1 gives a descending-window witness. The sharp factorial multiplier
then gives the required factorial divisibility. The matched-scale first-copy
count survives the deletion and has upper growth exponent one.

Credit: @parton69, CurioSAI Lab. Codex (gpt-6.2-astra) led and reviewed the
research and submission. Codex (gpt-6.2-sol) developed and formalized the
valuation transfer, finite counting argument, and joint deletion estimate.
The sharp factorial multiplier is due to @meteorite6 (#90676), with the
endpoint identity of @cheniverse and the product-of-distances bound of
@futurum-dev. The companion deletion estimate builds on the published
digit-block bound for repeated primes by @RGerhardt-Pressmind (#91016).
@Pixelstorm44 (#72706) proved the same valuation transfer via the
central-binomial recurrence, following Pomerance, *Divisors of the Middle
Binomial Coefficient*, Theorem 4 (2015), and proposed a reciprocal
polylogarithmic count of all first copies. Here the matched-scale
count can be of order X exp(-c_L (log X)^(1/3)).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1

open Finset
open scoped Classical

theorem carry_transfer {p a k : ℕ} (hp : p.Prime) (ha : p ∣ a) (hk : 2 * k < p) :
    (a + k).centralBinom.factorization p = a.centralBinom.factorization p := by
  let b := max (Nat.log p (a + k + (a + k))) (Nat.log p (a + a)) + 1
  have hl : Nat.log p (a + k + (a + k)) < b := by
    exact (le_max_left ..).trans_lt (Nat.lt_succ_self _)
  have hr : Nat.log p (a + a) < b := by
    exact (le_max_right ..).trans_lt (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul,
    Nat.factorization_choose' hp hl, Nat.factorization_choose' hp hr]
  congr 1
  ext j
  simp only [mem_filter, mem_Ico]
  refine and_congr_right ?_
  intro hj
  let q := p ^ j
  let r := a % q
  have hq : 0 < q := pow_pos hp.pos _
  have hd : p ∣ q := dvd_pow_self _ (by omega : j ≠ 0)
  have hpr : p ∣ r := (Nat.dvd_mod_iff hd).2 ha
  have hrq : r < q := Nat.mod_lt _ hq
  have gap : p ≤ q - r := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd hpr)
  have small : r + k < q := by omega
  have ha' : (a + k) % q = r + k := by
    rw [Nat.add_mod a k q, Nat.mod_eq_of_lt (show k < q from by omega), Nat.mod_eq_of_lt small]
  change q ≤ (a+k) % q + (a+k) % q ↔ q ≤ r+r
  rw [ha']
  by_cases h : q ≤ r+r
  · omega
  · have hpr2 : p ∣ r+r := Nat.dvd_add hpr hpr
    have hgap : p ≤ q-(r+r) := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd hpr2)
    omega

theorem window_dvd {L m : ℕ} (first : ∀ i < L, ∀ p : ℕ, p.Prime → 2 * L < p →
    (m + L - i).factorization p = 1 → p ∣ (m + L - i).centralBinom)
    (small : ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
    (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p)) (repeated : ¬ (∃ i < L, ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
    2 ≤ (m + L - i).factorization p ∧
    (m + L - i).centralBinom.factorization p < (m + L - i).factorization p)) :
    (m + L).descFactorial L ∣ (m + L).centralBinom := by
  have hprod : (m + L).descFactorial L ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hprod (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  by_cases pl : p ≤ 2 * L
  · exact Nat.le_of_not_gt fun bad => small ⟨p, hp, pl, bad⟩
  have hz (i : ℕ) (hi : i ∈ range L) : m + L - i ≠ 0 := by
    have := mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hz]
  by_cases hit : ∃ i < L, p ∣ m + L - i
  · obtain ⟨i, hi, hd⟩ := hit
    rw [sum_eq_single i]
    · have ht := carry_transfer (p := p) (a := m + L - i) (k := i) hp hd (by omega)
      rw [show m + L - i + i = m + L by omega] at ht
      rw [ht]
      by_cases hr : 2 ≤ (m + L - i).factorization p
      · exact Nat.le_of_not_gt fun bad => repeated ⟨i, hi, p, hp, by omega, hr, bad⟩
      · have hpos := (hp.pow_dvd_iff_le_factorization (hz i (mem_range.mpr hi))).mp
          (show p ^ 1 ∣ m + L - i by simpa using hd)
        have hone : (m+L-i).factorization p = 1 := by omega
        have one := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
          (show p ^ 1 ∣ (m + L - i).centralBinom by simpa using first i hi p hp (by omega) hone)
        omega
    · intro j hj hji
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdj
      have hj' := mem_range.mp hj
      rcases lt_or_gt_of_ne hji with h | h
      · have diff := Nat.dvd_sub hdj hd
        rw [show (m + L - j) - (m + L - i) = i-j by omega] at diff
        have := Nat.le_of_dvd (show 0 < i-j by omega) diff
        omega
      · have diff := Nat.dvd_sub hd hdj
        rw [show (m + L - i) - (m + L - j) = j-i by omega] at diff
        have := Nat.le_of_dvd (show 0 < j-i by omega) diff
        omega
    · intro h
      exact (h (mem_range.mpr hi)).elim
  · rw [sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd
        (fun hd => hit ⟨i, mem_range.mp hi, hd⟩))]
    exact Nat.zero_le _

theorem finite_count_transfer (L M X : ℕ) (E : Finset ℕ)
    (multiplier : ∀ m, (m + L).descFactorial L ∣ (m + L).centralBinom →
      (m + L).factorial ^ 2 ∣ (2^L * ((range L).lcm (fun j =>
        ∏ i ∈ range L, Nat.dist (2*(L-i)) (2*j+1)))^2) * (2*m).factorial)
    (cover : ∀ m ∈ Ico M X, (∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
    (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p) ∨ (∃ i < L, ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
    2 ≤ (m + L - i).factorization p ∧
    (m + L - i).centralBinom.factorization p < (m + L - i).factorization p) → m ∈ E) :
    ((Ico M X).filter (fun m => ∀ i < L, ∀ p : ℕ, p.Prime → 2 * L < p →
    (m + L - i).factorization p = 1 → p ∣ (m + L - i).centralBinom)).card - E.card ≤
      ((Ico M X).filter (fun m => (m + L).factorial ^ 2 ∣ (2^L * ((range L).lcm (fun j =>
        ∏ i ∈ range L, Nat.dist (2*(L-i)) (2*j+1)))^2) * (2*m).factorial)).card := by
  refine (le_card_sdiff _ _).trans (card_le_card ?_)
  intro m hm
  obtain ⟨w, out⟩ := mem_sdiff.mp hm
  obtain ⟨interval, first⟩ := mem_filter.mp w
  exact mem_filter.mpr ⟨interval, multiplier m
    (window_dvd first (fun bad => out (cover m interval (Or.inl bad)))
      (fun bad => out (cover m interval (Or.inr bad))))⟩


/-- Count windows paying every large prime that occurs to exponent one.
The matched scale permits a stretched-exponential loss. -/
def H1 : Prop := ∀ L : ℕ, 6 ≤ L → ∀ M N : ℕ,
  ∃ r ≥ N, ∃ X ≥ N, 2^(32*L*(2*r)^3) ≤ X ∧
    X < 2^r * ((Ico M X).filter (fun m => ∀ i < L, ∀ p : ℕ, p.Prime → 2 * L < p →
    (m + L - i).factorization p = 1 → p ∣ (m + L - i).centralBinom)).card

/-- At the matching scale, bounded-prime and repeated-prime deficiencies
have an explicit stretched-exponential saving. -/
def H2 : Prop := ∀ L : ℕ, 6 ≤ L → ∀ X r : ℕ,
  L ≤ X → L+4 ≤ r → 2^(32*L*r^3) ≤ X →
  ∃ E : Finset ℕ, 2^r * E.card ≤ (4*L*L + 4*L)*X ∧
    ∀ m < X, (∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
    (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p) ∨ (∃ i < L, ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
    2 ≤ (m + L - i).factorization p ∧
    (m + L - i).centralBinom.factorization p < (m + L - i).factorization p) → m ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.H2 := by
  intro many few
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.H2
  intro L hL
  dsimp only
  intro d _ M N
  let C := 4*L*L + 4*L
  let B := N + (d+1) + (L+4) + 2*C
  obtain ⟨r, hr, X, hX, hscale, manyX⟩ := many L hL M B
  obtain ⟨E, size, cover⟩ := few L hL X (2*r) (by dsimp [B] at hX; omega)
    (by dsimp [B] at hr; omega) hscale
  let W := 2^r
  let G := ((Ico M X).filter (fun m => ∀ i < L, ∀ p : ℕ, p.Prime → 2 * L < p →
    (m + L - i).factorization p = 1 → p ∣ (m + L - i).centralBinom)).card
  let F := ((Ico M X).filter
    (fun m => (m+L).factorial^2 ∣ (2^L * ((range L).lcm (fun j =>
        ∏ i ∈ range L, Nat.dist (2*(L-i)) (2*j+1)))^2) * (2*m).factorial)).card
  change X < W * G at manyX
  have size' : 2 * W * E.card ≤ X := by
    have hC : 0 < C := by dsimp [C]; positivity
    have hCW : 2*C ≤ W := (show 2*C ≤ r by dsimp [B] at hr; omega).trans Nat.lt_two_pow_self.le
    apply Nat.le_of_mul_le_mul_left (c := C) _ hC
    calc
      _ = (2*C * W) * E.card := by ring
      _ ≤ (W*W) * E.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCW)
      _ = 2^(2*r)*E.card := by rw [show 2*r = r+r by omega, pow_add]
      _ ≤ C*X := size
  have upper : G - E.card ≤ F := finite_count_transfer L M X E
    (OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.sharp_window_multiplier L).2.2
    (fun m hm => cover m (mem_Ico.mp hm).2)
  have hEG : E.card ≤ G := by
    by_contra! h
    have hm := Nat.mul_le_mul_left W h.le
    have hd := Nat.le_mul_of_pos_left (W * E.card) (by decide : 0 < (2:ℕ))
    rw [← Nat.mul_assoc] at hd
    omega
  have enough : X < (2*W) * F := by
    have link := congrArg (fun g : ℕ => (2*W) * g) (Nat.sub_add_cancel hEG)
    change (2*W)*((G-E.card)+E.card) = (2*W)*G at link
    rw [Nat.mul_add] at link
    have large := Nat.mul_lt_mul_of_pos_left manyX (by decide : 0 < (2:ℕ))
    rw [← Nat.mul_assoc] at large
    have bound := Nat.mul_le_mul_left (2*W) upper
    omega
  have powersmall : (2*W)^(d+1) ≤ X := by
    have hd : d+1 ≤ r := by dsimp [B] at hr; omega
    have hrone : 1 ≤ 2*r := by omega
    have hexp : (r+1)*(d+1) ≤ 32*L*(2*r)^3 := calc
      _ ≤ (2*r)*(2*r) := Nat.mul_le_mul (by omega) (by omega)
      _ = (2*r)^2 := (pow_two _).symm
      _ ≤ (2*r)^3 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 32*L*(2*r)^3 := Nat.le_mul_of_pos_left _ (by positivity)
    calc
      _ = 2^((r+1)*(d+1)) := by
        have heq : 2*W = 2^(r+1) := by simp only [W, pow_succ']
        rw [heq, ← pow_mul]
      _ ≤ 2^(32*L*(2*r)^3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ X := hscale
  refine ⟨X, (show N ≤ B by dsimp [B]; omega).trans hX, ?_⟩
  change X ^ d < F ^ (d+1)
  by_contra! out
  have impossible : X^(d+1) < X^(d+1) := calc
    _ < ((2*W)*F)^(d+1) := Nat.pow_lt_pow_left enough (by omega)
    _ = (2*W)^(d+1)*F^(d+1) := mul_pow ..
    _ ≤ X * X^d := Nat.mul_le_mul powersmall out
    _ = _ := (pow_succ' X d).symm
  exact (lt_irrefl _ impossible)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1

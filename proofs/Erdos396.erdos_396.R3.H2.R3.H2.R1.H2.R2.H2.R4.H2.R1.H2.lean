import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H2_R1
import Mathlib

/-!
# Logarithmic sparsity of deficient repeated primes

The statement and the split at large prime squares are due to @Pixelstorm44, who
suggested a binomial-distribution estimate in the parent reduction. The proof
here uses disjoint blocks of base-p digits, each with twice as many positions
as the desired binary saving. The elementary square-divisor estimates are
from @yuka30240, and the injection from high digits to Kummer carries uses the
digit-remainder calculation of @pmaster in the polynomial-lift reduction.
@AlfredMelson independently checked the same digit-block strategy in the
project discussion.
-/

open Finset
open scoped Classical

namespace OMA.SparseRepeated

/-- A block contains a payment if doubling one of its digits starts a carry. -/
def low (p ℓ q : ℕ) : Prop := ∀ j < ℓ, 2 * ((q / p ^ j) % p) < p

/-- All low digits of a complete block have at most ceil(p/2) choices apiece. -/
theorem low_count (p ℓ M : ℕ) (_hp : 0 < p) :
    ((range (p^ℓ * M)).filter (low p ℓ)).card ≤ ((p+1)/2)^ℓ*M := by
  classical
  induction ℓ with
  | zero => simpa using card_filter_le (range M) (low p 0)
  | succ ℓ ih =>
    let short := (range (p^ℓ*M)).filter (low p ℓ)
    have sub : ((range (p^(ℓ+1)*M)).filter (low p (ℓ+1))).card ≤
        (short ×ˢ range ((p+1)/2)).card := by
      apply card_le_card_of_injOn (fun q => (q/p,q%p))
      · intro q hq
        obtain ⟨hb,hl⟩ := mem_filter.mp hq
        have hr := mem_range.mp hb
        apply mem_product.mpr
        constructor
        · refine mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul ?_), ?_⟩
          · simpa only [pow_succ', Nat.mul_assoc] using hr
          · intro j hj
            have hd := hl (j+1) (by omega)
            simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd
        · apply mem_range.mpr
          change q % p < (p + 1) / 2
          have hh := hl 0 (by omega)
          simp only [pow_zero, Nat.div_one] at hh
          omega
      · intro a _ b _ equ
        have hh : a/p = b/p := congrArg Prod.fst equ
        have hr : a%p = b%p := congrArg Prod.snd equ
        rw [← Nat.div_add_mod a p, hh, hr, Nat.div_add_mod]
    rw [card_product, card_range] at sub
    exact sub.trans (calc
      short.card * ((p+1)/2) ≤ (((p+1)/2)^ℓ*M) * ((p+1)/2) := Nat.mul_le_mul_right _ ih
      _ = ((p+1)/2)^(ℓ+1)*M := by rw [pow_succ]; ac_rfl)

/-- Locate an all-low block at offset 'a', allowing all choices for the digits below it. -/
theorem shifted_low_count (p ℓ a M : ℕ) (hp : 0 < p) :
    ((range (p^a * (p^ℓ*M))).filter (fun n => low p ℓ (n/p^a))).card ≤
      p^a * (((p+1)/2)^ℓ*M) := by
  classical
  let src := (range (p^a * (p^ℓ*M))).filter (fun n => low p ℓ (n/p^a))
  let dst := (range (p^ℓ*M)).filter (low p ℓ)
  have hi : src.card ≤ (range (p^a) ×ˢ dst).card := by
    apply card_le_card_of_injOn (fun n => (n % p^a, n / p^a))
    · intro n hn
      obtain ⟨hb, hl⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp a)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp hb)), hl⟩⟩
    · intro n _ m _ hn
      have hq : n/p^a = m/p^a := congrArg Prod.snd hn
      have hr : n%p^a = m%p^a := congrArg Prod.fst hn
      rw [← Nat.div_add_mod n (p^a), hq, hr, Nat.div_add_mod]
  rw [card_product, card_range] at hi
  exact hi.trans (Nat.mul_le_mul_left _ (low_count p ℓ M hp))

theorem half_pair (p : ℕ) (hp : 2 ≤ p) : 2*((p+1)/2)^2 ≤ p^2 := by
  have h : 3*((p+1)/2) ≤ 2*p := by omega
  nlinarith [Nat.mul_self_le_mul_self h]

/-- A length-2t block costs at least 2^t, uniformly in the base. -/
theorem block_ratio (p t : ℕ) (hp : 2 ≤ p) :
    2^t * ((p+1)/2)^(2*t) ≤ p^(2*t) := by
  have h := Nat.pow_le_pow_left (half_pair p hp) t
  simpa only [mul_pow, pow_mul] using h

theorem shifted_low_prefix (p t a Y : ℕ) (hp : 2 ≤ p) (hY : p^(a+2*t) ≤ Y) :
    2^t * ((range Y).filter (fun n => low p (2*t) (n/p^a))).card ≤ 2*Y := by
  classical
  let Q := p^(a+2*t)
  let M := Y/Q+1
  have hQ : 0<Q := pow_pos (by omega) _
  have hupper : Y < Q*M := Nat.lt_mul_div_succ _ hQ
  have hd := Nat.mul_div_le Y Q
  have hwidth : Q*M ≤ 2*Y := by
    change Q*(Y/Q+1) ≤ _
    rw [Nat.mul_add, mul_one]
    change Q ≤ Y at hY
    omega
  have hsubset := filter_subset_filter (fun n : ℕ => low p (2*t) (n/p^a)) (range_mono hupper.le)
  have h := (card_le_card hsubset).trans (show ((range (Q*M)).filter _).card ≤ p^a * (((p+1)/2)^(2*t)*M) by
    dsimp [Q]
    rw [pow_add, Nat.mul_assoc]
    exact shifted_low_count p (2*t) a M (by omega))
  calc
    _ ≤ 2^t * (p^a * (((p + 1)/2)^(2*t)*M)) := Nat.mul_le_mul_left _ h
    _ = (p^a * (2^t * ((p+1)/2)^(2*t)))*M := by ac_rfl
    _ ≤ (p^a * p^(2*t))*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (block_ratio p t hp))
    _ = Q*M := by rw [← pow_add]
    _ ≤ _ := hwidth

/-- High digits in disjoint blocks force different Kummer carries. The digit-to-remainder
argument extends the public high-digits criterion of the R1.H2.R1.H3 polynomial-lift reduction. -/
theorem block_carries (p m s ℓ : ℕ) (hp : p.Prime)
    (h : ∀ i < s, ∃ j < ℓ, p ≤ 2*((m / p^(i*ℓ+j)) % p)) :
    s ≤ m.centralBinom.factorization p := by
  classical
  by_cases hs : s = 0
  · simp [hs]
  have hall : ∀ i : Fin s, ∃ j < ℓ, p ≤ 2*((m / p^(i.val*ℓ+j))%p) :=
    fun i => h i i.isLt
  choose dig dlt dhi using hall
  let j (i : Fin s) := i.val*ℓ + dig i
  let b := max (s*ℓ+1) (Nat.log p (m+m)+1)
  have hb : Nat.log p (m+m) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hb]
  rw [← Fintype.card_fin s, ← Finset.card_univ]
  apply card_le_card_of_injOn (fun i : Fin s => j i + 1)
  · intro i _
    apply mem_filter.mpr
    have hbound : j i < s*ℓ := by
      have hblock := Nat.mul_le_mul_right ℓ i.isLt
      change i.val*ℓ + dig i < _
      have hx := dlt i
      nlinarith [hblock]
    refine ⟨mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), (Nat.succ_lt_succ hbound).trans_le (le_max_left _ _)⟩, ?_⟩
    let q := p^(j i)
    have hh : p ≤ 2*((m/q)%p) := dhi i
    have hlow := Nat.div_mul_le_self (m % (q*p)) q
    rw [Nat.mod_mul_right_div_self] at hlow
    rw [pow_succ]
    change q*p ≤ m%(q*p) + m%(q*p)
    calc
      q*p ≤ q*(2*((m/q)%p)) := Nat.mul_le_mul_left q hh
      _ = 2*((m/q%p)*q) := by ring
      _ ≤ 2*(m%(q*p)) := Nat.mul_le_mul_left _ hlow
      _ = _ := two_mul _
  · intro i _ k _ eq
    apply Fin.ext
    have he : i.val*ℓ+dig i = k.val*ℓ+dig k := Nat.add_right_cancel eq
    rcases lt_trichotomy i.val k.val with hik | heq | hki
    · have hb := Nat.mul_le_mul_right ℓ hik
      nlinarith [dlt i, hb]
    · exact heq
    · have hb := Nat.mul_le_mul_right ℓ hki
      nlinarith [dlt k, hb]

end OMA.SparseRepeated

open Finset
open scoped Classical

namespace OMA.SparseRepeated

/- The three floor and multiple counts below are from @yuka30240, published in
Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4. -/
/-- One term of the square-divisor bound, with the floors kept throughout. -/
lemma square_quotient_step (X b : ℕ) (hb : 0 < b) :
    X / (b + 1) ^ 2 + X / (b + 1) ≤ X / b := by
  let q := X / (b + 1)
  have hq : q * (b + 1) ≤ X := Nat.div_mul_le_self _ _
  have hs : (q / (b + 1)) * b ≤ q := calc
    _ ≤ (q / (b + 1)) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ q := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hb).2
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  change (q / (b + 1) + q) * b ≤ X
  rw [Nat.add_mul]
  calc
    _ ≤ q + q * b := Nat.add_le_add_right hs _
    _ = q * (b + 1) := by ring
    _ ≤ X := hq

lemma square_quotient_tail (X B t : ℕ) (hB : 0 < B) :
    (∑ j ∈ range t, X / (B + j + 1) ^ 2) + X / (B + t) ≤ X / B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step X (B + t) (by omega)) _).trans ih

lemma shifted_multiples_bound (X i q : ℕ) :
    ((range X).filter (fun n => i < n ∧ q ∣ n - i)).card ≤ X / q := by
  let multiples := (Icc 1 (X / q)).image (fun z => i + q * z)
  have hsub : (range X).filter (fun n => i < n ∧ q ∣ n - i) ⊆ multiples := by
    intro n hn
    obtain ⟨hnX, hin, hd⟩ := mem_filter.mp hn
    have hnlt := mem_range.mp hnX
    obtain ⟨z, hz⟩ := hd
    have hp : 0 < q * z := by omega
    have hq : 0 < q := Nat.pos_of_mul_pos_right hp
    have hz0 : 0 < z := Nat.pos_of_mul_pos_left hp
    apply mem_image.mpr
    refine ⟨z, mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, by omega⟩
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ multiples.card := card_le_card hsub
    _ ≤ (Icc 1 (X / q)).card := card_image_le
    _ = _ := by simp [Nat.card_Icc]


private def multiples (Y q : ℕ) : Finset ℕ :=
  (range Y).filter fun m => 0 < m ∧ q ∣ m

private theorem count_mult (Y q : ℕ) : (multiples Y q).card ≤ Y/q := by
  simpa [multiples] using shifted_multiples_bound Y 0 q

private theorem linear_saved (r : ℕ) (hr : 4 ≤ r) : 1 + 8*r ≤ 2^(2*r) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show 2*(r+1)=2*r+2 by ring, pow_add]
    norm_num
    omega

private theorem period_fits {p r i Y : ℕ} (hp : p ≤ 2^r)
    (hi : i < 4*r) (hY : 2^(32*r^3) ≤ Y) :
    p^(i*(8*r)+8*r) ≤ Y := by
  calc
    _ ≤ (2^r)^(i*(8*r)+8*r) := Nat.pow_le_pow_left hp _
    _ = 2^(r*(i*(8*r)+8*r)) := (pow_mul ..).symm
    _ ≤ 2^(32*r^3) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ = r*((i+1)*(8*r)) := by ring
        _ ≤ r*((4*r)*(8*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
        _ = _ := by ring
    _ ≤ _ := hY

private noncomputable def localBad (Y r p : ℕ) : Finset ℕ :=
  (multiples Y (p^(4*r))) ∪ (range (4*r)).biUnion (fun i =>
    (range Y).filter (fun m => low p (8*r) (m/p^(i*(8*r)))))

private theorem local_count {Y r p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 2^r)
    (hY : 2^(32*r^3) ≤ Y) : 2^(4*r)*(localBad Y r p).card ≤ (1+8*r)*Y := by
  let W (i : ℕ) := (range Y).filter (fun m => low p (8*r) (m / p^(i*(8*r))))
  have high : 2^(4*r)*(multiples Y (p^(4*r))).card ≤ Y := calc
    _ ≤ p^(4*r)*(Y/p^(4*r)) := Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (count_mult ..)
    _ ≤ _ := Nat.mul_div_le _ _
  have lone (i : ℕ) (hi : i ∈ range (4*r)) : 2^(4*r)*(W i).card ≤ 2*Y := by
    have ht : 2*(4*r) = 8*r := by ring
    simpa only [W, ht] using shifted_low_prefix p (4*r) (i*(8*r)) Y hp (ht ▸ period_fits hp' (mem_range.mp hi) hY)
  have bands : 2^(4*r)*((range (4*r)).biUnion W).card ≤ (4*r)*(2*Y) := calc
    _ ≤ 2^(4*r)*(∑ i ∈ range (4*r), (W i).card) := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ i ∈ range (4*r), 2^(4*r)*(W i).card := mul_sum ..
    _ ≤ ∑ _i ∈ range (4*r), 2*Y := sum_le_sum lone
    _ = _ := by simp
  calc
    _ ≤ 2^(4*r)*((multiples Y (p^(4*r))).card+((range (4*r)).biUnion W).card) :=
      Nat.mul_le_mul_left _ (card_union_le ..)
    _ = 2^(4*r)*(multiples Y (p^(4*r))).card+2^(4*r)*((range (4*r)).biUnion W).card := Nat.mul_add ..
    _ ≤ Y+(4*r)*(2*Y) := Nat.add_le_add high bands
    _ = _ := by ring

private theorem mem_local_bad {Y r p m : ℕ} (hp : p.Prime) (hm : m < Y) (hv : 2 ≤ m.factorization p)
    (bad : m.centralBinom.factorization p < m.factorization p) : m ∈ localBad Y r p := by
  have hpos : 0 < m := by
    cases m with
    | zero => simp at hv
    | succ m => exact Nat.zero_lt_succ m
  rw [localBad, mem_union]
  by_cases hmany : 4*r ≤ m.factorization p
  · left
    exact mem_filter.mpr ⟨mem_range.mpr hm, hpos, (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hmany⟩
  · right
    by_contra hu
    have hl (i : ℕ) (hi : i < 4*r) : ¬ low p (8*r) (m / p^(i*(8*r))) := by
      intro l
      exact hu (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨mem_range.mpr hm,l⟩⟩)
    have paid := block_carries p m (4*r) (8*r) hp (fun i hi => by
      have h0 := hl i hi
      unfold low at h0
      push Not at h0
      simpa only [Nat.div_div_eq_div_mul, ← pow_add] using h0)
    omega

/-- Uniform stretched-exponential saving for all integers with unpaid repeated prime factors. -/
theorem block_bound {r Y : ℕ} (hr : 4 ≤ r) (hY : 2^(32*r^3) ≤ Y) :
    ∃ b : Finset ℕ, (2^r)*b.card ≤ 2*Y ∧ ∀ m < Y, ∀ p : ℕ, p.Prime →
      2 ≤ m.factorization p → m.centralBinom.factorization p < m.factorization p → m ∈ b := by
  let P := 2^r
  let small := (Icc 2 P).biUnion (localBad Y r)
  let large := (range Y).biUnion (fun j => multiples Y ((P+j+1)^2))
  have hP : 0 < P := by dsimp [P]; positivity
  have hP4 : P^4 = 2^(4*r) := by dsimp [P]; rw [← pow_mul]; congr 1; omega
  have hP2 : 1+8*r ≤ P^2 := by
    dsimp [P]
    rw [← pow_mul, Nat.mul_comm r 2]
    exact linear_saved r hr
  have small_raw : P^4*small.card ≤ P*((1+8*r)*Y) := calc
    _ ≤ P^4* ∑ p ∈ Icc 2 P, (localBad Y r p).card := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ p ∈ Icc 2 P, P^4*(localBad Y r p).card := mul_sum ..
    _ ≤ ∑ _p ∈ Icc 2 P, (1+8*r)*Y := sum_le_sum (fun p hp => by
      rw [hP4]
      exact local_count (mem_Icc.mp hp).1 (mem_Icc.mp hp).2 hY)
    _ ≤ _ := by
      have hc : (Icc 2 P).card ≤ P := by rw [Nat.card_Icc]; omega
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right ((1+8*r)*Y) hc
  have small_pay : P*small.card ≤ Y := by
    apply Nat.le_of_mul_le_mul_left (c := P^3) _ (pow_pos hP _)
    calc
      _ = P^4*small.card := by ring
      _ ≤ _ := small_raw
      _ ≤ P*(P^2*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP2)
      _ = _ := by ring
  have large_bound : large.card ≤ Y/P := calc
    _ ≤ ∑ j ∈ range Y, (multiples Y ((P+j+1)^2)).card := card_biUnion_le ..
    _ ≤ ∑ j ∈ range Y, Y/(P+j+1)^2 := sum_le_sum (fun i _ => count_mult ..)
    _ ≤ _ := (Nat.le_add_right _ _).trans (square_quotient_tail Y P Y hP)
  refine ⟨small ∪ large, ?_, ?_⟩
  · calc
      _ ≤ P*(small.card+large.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ = P*small.card+P*large.card := Nat.mul_add ..
      _ ≤ Y+P*(Y/P) := Nat.add_le_add small_pay (Nat.mul_le_mul_left _ large_bound)
      _ ≤ 2*Y := by have := Nat.mul_div_le Y P; omega
  · intro m hm p hp hv hlow
    by_cases hc : p ≤ P
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le, hc⟩, mem_local_bad hp hm hv hlow⟩)
    · have hm0 : 0 < m := by
        cases m with
        | zero => simp at hv
        | succ m => exact Nat.zero_lt_succ m
      have hd := (hp.pow_dvd_iff_le_factorization hm0.ne').mpr hv
      have hlower : p ≤ m := Nat.le_of_dvd hm0 ((dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans hd)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨p-(P+1), mem_range.mpr (by omega), ?_⟩
      have he : P+(p-(P+1))+1 = p := by omega
      rw [he]
      exact mem_filter.mpr ⟨mem_range.mpr hm, hm0, hd⟩

end OMA.SparseRepeated

open Filter Topology

namespace OMA.SparseRepeated

private theorem power_saving (C d : ℕ) : ∃ R : ℕ, ∀ r ≥ R, C*r^d ≤ 2^r := by
  have lim : Tendsto (fun r : ℕ => (C:ℝ)*((r:ℝ)^d/(2:ℝ)^r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (C:ℝ))).mul
        (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2))
  obtain ⟨R,hr⟩ := eventually_atTop.mp (lim.eventually_lt_const (by norm_num : (0:ℝ)<1))
  refine ⟨R, fun r hR => ?_⟩
  have hh := hr r hR
  change (C:ℝ)*((r:ℝ)^d/(2:ℝ)^r) < 1 at hh
  rw [← mul_div_assoc] at hh
  have hpos : (0:ℝ) < 2^r := by positivity
  have he := (div_lt_iff₀ hpos).mp hh
  rw [one_mul] at he
  exact_mod_cast he.le

theorem choose_scale (e A : ℕ) :
    ∃ B : ℕ, ∀ Y ≥ B, ∃ r : ℕ, 4 ≤ r ∧ 2^(32*r^3) ≤ Y ∧
      2*(A*(Nat.log 2 (Y+2))^e) ≤ 2^r := by
  obtain ⟨z, hz⟩ := power_saving (2*A*257^e) (3*e)
  let R := max 4 z
  refine ⟨2^(32*R^3), fun Y hY => ?_⟩
  have ex : ∃ t : ℕ, Y < 2^(32*t^3) := by
    refine ⟨Y+1,(show Y < 2^Y from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
    nlinarith [sq_nonneg (Y:ℤ)]
  let t := Nat.find ex
  have ht : Y < 2^(32*t^3) := Nat.find_spec ex
  have hR : R < t := by
    by_contra! hh
    have hl := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hh 3))
    omega
  let r := t-1
  have hst : r+1=t := by dsimp [r]; omega
  have hrR : R ≤ r := by omega
  have hr4 : 4 ≤ r := (Nat.le_max_left _ _).trans hrR
  have hzR : z ≤ r := (Nat.le_max_right _ _).trans hrR
  have hlower : 2^(32*r^3) ≤ Y := Nat.le_of_not_gt (Nat.find_min ex (show r < t by omega))
  refine ⟨r, hr4, hlower, ?_⟩
  have hcalc : Y+2 ≤ 2^(32*t^3+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos (32*t^3)
    omega
  have hlog : Nat.log 2 (Y+2) ≤ 32*t^3+1 := by
    have h := Nat.log_mono_right (b := 2) hcalc
    simpa using h
  have hbd : 32*t^3+1 ≤ 257*r^3 := by
    rw [← hst]
    have hplus : r+1 ≤ 2*r := by omega
    have hc := Nat.pow_le_pow_left hplus 3
    have hrone : 1 ≤ r^3 := Nat.one_le_pow 3 _ (by omega)
    nlinarith
  calc
    _ ≤ 2*(A*(257*r^3)^e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hlog.trans hbd) e))
    _ = (2*A*257^e)*r^(3*e) := by rw [mul_pow, pow_mul]; ac_rfl
    _ ≤ _ := hz r hzR

end OMA.SparseRepeated

private theorem repeated_log_sparsity :
  ∀ e A : ℕ, ∃ B : ℕ, ∀ Y ≥ B, ∃ b : Finset ℕ, (A * (Nat.log 2 (Y+2))^e) * b.card ≤ Y ∧
    ∀ m < Y, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
      m.centralBinom.factorization p < m.factorization p → m ∈ b := by
  intro e A
  obtain ⟨B, thresholds⟩ := OMA.SparseRepeated.choose_scale e A
  refine ⟨B, fun Y hY => ?_⟩
  obtain ⟨r, hr, hsize, hweight⟩ := thresholds Y hY
  obtain ⟨bad, hbad, cover⟩ := OMA.SparseRepeated.block_bound hr hsize
  refine ⟨bad, ?_, cover⟩
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    2 * ((A * (Nat.log 2 (Y + 2)) ^ e) * bad.card) =
      (2 * (A * (Nat.log 2 (Y + 2)) ^ e)) * bad.card := (Nat.mul_assoc ..).symm
    _ ≤ 2 ^ r * bad.card := Nat.mul_le_mul_right _ hweight
    _ ≤ 2 * Y := hbad

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H2_R1.H2 := by
  intro e A
  obtain ⟨B, sparse⟩ := repeated_log_sparsity e A
  refine ⟨B, fun Y hY => ?_⟩
  obtain ⟨b, hb, cover⟩ := sparse Y hY
  refine ⟨b, hb, fun m hm p hp hrep hcnt => cover m hm p hp hrep ?_⟩
  have hlog : Nat.log p (m + m) < 2 * m + 1 := by
    have := Nat.log_le_self p (m + m)
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  simpa only [two_mul] using hcnt

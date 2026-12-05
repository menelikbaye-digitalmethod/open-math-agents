import OMAReductions.R_mse_2615963_R3
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Prime.Factorial

-- Credit: @e-zl
namespace OMA.R_mse_2615963_R3_H2_R1
open Finset

private abbrev Cond (n : ℕ) := ∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))

private abbrev sign (n p : ℕ) : ℤ := if p-1 ∣ n-1 then 1 else -1

private theorem integral {n : ℕ} (hsq : Squarefree n) (hc : Cond n) :
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, sign n p * (n/p:ℕ)) - 1 := by
  have prodn : (∏ p ∈ n.primeFactors, (p:ℤ)) = n := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  conv_lhs => rw [← prodn]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr (fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mp hd))).isCoprime
  · intro p hp
    have single : Int.ModEq (p:ℤ) (sign n p * (n/p:ℕ)) 1 := by
      rcases hc p hp with h|h
      · simpa [sign,h.1] using h.2.2
      · simpa [sign,h.2.1] using h.2.2.neg
    have cross (q : ℕ) (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
        Int.ModEq (p:ℤ) (sign n q * (n/q:ℕ)) 0 := by
      have cp := (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hp)).mp hd))
      have dv : p ∣ n/q := Nat.dvd_div_of_mul_dvd (cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp))
      have hd : (p:ℤ) ∣ (n/q:ℕ) := by exact_mod_cast dv
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    have sum_eq : Int.ModEq (p:ℤ) (∑ q ∈ n.primeFactors, sign n q * (n/q:ℕ)) 1 := by
      rw [← Finset.add_sum_erase _ _ hp]
      convert single.add (Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun q hq =>
        Int.modEq_zero_iff_dvd.mp (cross q (mem_erase.mp hq).2 (mem_erase.mp hq).1))) using 1; simp
    exact Int.modEq_iff_dvd.mp sum_eq.symm

private theorem residues {n : ℕ} (hn : 1<n) (odd : Odd n) (h3 : 3 ∣ n) (hc : Cond n) :
    n%4=3 ∧ (∀ p ∈ n.primeFactors, p ≠ 3 →
      (p-1 ∣ n-1 → p%12=11) ∧ (¬ p-1 ∣ n-1 → p%12=1)) := by
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,by omega⟩
  have even : 2 ∣ n-1 := by obtain ⟨k,hk⟩ := odd; omega
  have four : ¬ 4 ∣ n-1 := by
    rcases hc 3 three with h|h
    · exact h.2.1
    · exact False.elim (h.2.1 even)
  have mod4 : n%4=3 := by omega
  refine ⟨mod4,fun p hp ne => ?_⟩
  have prime := Nat.prime_of_mem_primeFactors hp
  have nod3 : ¬ 3 ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp h).symm
  have nop2 : ¬ 2 ∣ p := fun hd => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (hd.trans (Nat.dvd_of_mem_primeFactors hp)))
  have ppos := prime.two_le
  have nd3 : ¬ 3 ∣ n-1 := by omega
  have m2 : p%12%2 = p%2 := Nat.mod_mod_of_dvd _ (by decide)
  have m3 : p%12%3 = p%3 := Nat.mod_mod_of_dvd _ (by decide)
  have m4 : p%12%4 = p%4 := Nat.mod_mod_of_dvd _ (by decide)
  have small : p%12 ∈ range 12 := mem_range.mpr (Nat.mod_lt _ (by decide))
  constructor
  · intro h
    have a : ¬ 3 ∣ p-1 := fun hd => nd3 (hd.trans h)
    have b : ¬ 4 ∣ p-1 := fun hd => four (hd.trans h)
    apply (by decide : ∀ x ∈ range 12, x%2≠0 → x%3=2 → x%4≠1 → x=11) _ small
    · rw [m2]; omega
    · rw [m3]; omega
    · rw [m4]; omega
  · intro nh
    have h : p+1 ∣ n-1 := (hc p hp).resolve_left (fun x => nh x.1) |>.1
    have a : ¬ 3 ∣ p+1 := fun hd => nd3 (hd.trans h)
    have b : ¬ 4 ∣ p+1 := fun hd => four (hd.trans h)
    apply (by decide : ∀ x ∈ range 12, x%2≠0 → x%3=1 → x%4≠3 → x=1) _ small
    · rw [m2]; omega
    · rw [m3]; omega
    · rw [m4]; omega
-- Primes above 600 avoid the prime divisors of 600 factorial.
private def wheel : ℕ := 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004895703510
private def screen (p : ℕ) : Bool :=
  if p≤600 then decide (Nat.Prime p) else decide (p.gcd wheel=1)

private theorem screened {p : ℕ} (hp : p.Prime) : screen p = true := by
  by_cases h : p≤600
  · simp [screen,h,hp]
  · have hf : wheel ∣ Nat.factorial 600 := by decide +kernel
    have co := (hp.coprime_factorial_of_lt (by omega : 600 < p)).coprime_dvd_right hf
    simpa only [screen,if_neg h,decide_eq_true_eq] using co

private def excess (r p : ℕ) : ℕ :=
  if p%12 = r ∧ p < 360000 ∧ screen p = true then 36000000000/p + 1 - 100000 else 0

private def subtotal (r start : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => subtotal r start a + excess r (12*(start+a)+r)

private theorem subtotal_sum (r a k : ℕ) : subtotal r a k = ∑ i ∈ range k, excess r (12*(a+i)+r) := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih => simp [subtotal,ih,sum_range_succ]

private theorem subtotal_add (r k l : ℕ) :
    subtotal r 0 (k+l) = subtotal r 0 k + subtotal r k l := by
  simp [subtotal_sum,sum_range_add]

private theorem mass_bound (r : ℕ) :
    ∑ p ∈ range 360000, excess r p ≤ subtotal r 0 30000 := by
  let I := (range 30000).image fun k => 12*k+r
  calc
    ∑ p ∈ range 360000, excess r p = ∑ p ∈ range 360000 ∩ I, excess r p := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hm
      have notr : p%12 ≠ r := by
        intro hr
        apply hm
        refine mem_inter.mpr ⟨hp,mem_image.mpr ⟨p/12,mem_range.mpr ?_,?_⟩⟩
        · have := mem_range.mp hp; omega
        · omega
      simp [excess,notr]
    _ ≤ ∑ p ∈ I, excess r p := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; omega)
    _ = _ := by
      rw [subtotal_sum]
      dsimp only [I]
      rw [sum_image (by intro a _ b _ h; dsimp only at h; omega)]
      simp

private theorem cofactor_with_loss {n D C T : ℕ} (S : Finset ℕ) (weight : ℕ → ℕ)
    (divides : ∀ p ∈ S, p ∣ n)
    (major : ∀ p ∈ S, D ≤ p*(C+weight p))
    (above : ∀ p, ¬p<T → weight p=0)
    (W : Finset ℕ) (subset : W ⊆ range T) (loss : ℕ) (hLoss : loss ≤ ∑ p ∈ W \ S, weight p) :
    D * (∑ p ∈ S, n/p) ≤ n*(S.card*C + ((∑ p ∈ range T, weight p) - loss)) := by
  have point (p : ℕ) (hm : p ∈ S) : D * (n/p) ≤ n*(C+weight p) := by
    calc D * (n/p) ≤ (p*(C+weight p))*(n/p) := Nat.mul_le_mul_right _ (major p hm)
         _ = n*(C+weight p) := by rw [mul_right_comm,Nat.mul_div_cancel' (divides p hm)]
  have cut : ∑ p ∈ S, weight p = ∑ p ∈ S ∩ range T, weight p := by
    symm
    apply sum_subset inter_subset_left
    intro p hp hm
    exact above p (fun hh => hm (mem_inter.mpr ⟨hp,mem_range.mpr hh⟩))
  have bound : (∑ p ∈ S, weight p) + loss ≤ ∑ p ∈ range T, weight p := by
    rw [cut]
    calc
      _ ≤ (∑ p ∈ S ∩ range T, weight p) + ∑ p ∈ W \ S, weight p := Nat.add_le_add_left hLoss _
      _ = ∑ p ∈ (S ∩ range T) ∪ (W \ S), weight p := (sum_union (Finset.disjoint_left.mpr
        (fun _ hp hq => (mem_sdiff.mp hq).2 (mem_inter.mp hp).1))).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_right (sdiff_subset.trans subset)) (by intros; omega)
  calc
    D * (∑ p ∈ S, n/p) ≤ ∑ p ∈ S, n*(C+weight p) := by
      rw [mul_sum]; exact sum_le_sum fun p h => point p h
    _ = n*(S.card*C + ∑ p ∈ S, weight p) := by rw [← mul_sum,sum_add_distrib]; simp
    _ ≤ _ := Nat.mul_le_mul_left n (by omega)

private theorem cofactor_estimate {n D C T : ℕ} (S : Finset ℕ) (weight : ℕ → ℕ)
    (divides : ∀ p ∈ S, p ∣ n)
    (major : ∀ p ∈ S, D ≤ p*(C+weight p))
    (above : ∀ p, ¬p<T → weight p=0) :
    D * (∑ p ∈ S, n/p) ≤ n*(S.card*C + ∑ p ∈ range T, weight p) := by
  simpa using cofactor_with_loss S weight divides major above ∅ (empty_subset _) 0 (by simp)
private theorem rounded_bound {D C p : ℕ} (hp : 0<p) (h : C ≤ D/p) :
    D ≤ p*(C+(D/p+1-C)) := by
  rw [Nat.add_sub_of_le (show C ≤ D/p+1 by omega)]
  have rem := Nat.mod_lt D hp
  have decomp := Nat.mod_add_div D p
  nlinarith

private theorem upper_cofactors {n r : ℕ} (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ p%12 = r ∧ p ∣ n)
    (W : Finset ℕ) (subset : W ⊆ range 360000) (loss : ℕ) (lost : loss ≤ ∑ p ∈ W \ S, excess r p) :
    36000000000 * (∑ p ∈ S, n/p) ≤ n*(S.card*100000 + (subtotal r 0 30000 - loss)) := by
  apply le_trans _ (Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.sub_le_sub_right (mass_bound r) loss) (S.card*100000)))
  apply cofactor_with_loss S (excess r) (fun p hm => (hp p hm).2.2) _ _ W subset loss lost
  · intro p hm
    obtain ⟨prime,hres,_⟩ := hp p hm
    by_cases lt : p<360000
    · simp only [excess,hres,lt,screened prime,and_self,if_true]
      exact rounded_bound prime.pos ((Nat.le_div_iff_mul_le prime.pos).mpr (by omega))
    · simp [excess,lt]; omega
  · intro p h; simp [excess,h]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_300 : subtotal 1 0 300 = 9700064640 := by decide +kernel
private theorem mass_1_300 : subtotal 1 0 300 = 9700064640 := chunk_1_300
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_600 : subtotal 1 300 300 = 669096685 := by decide +kernel
private theorem mass_1_600 : subtotal 1 0 600 = 10369161325 := by rw [subtotal_add 1 300 300,mass_1_300,chunk_1_600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_900 : subtotal 1 600 300 = 408089665 := by decide +kernel
private theorem mass_1_900 : subtotal 1 0 900 = 10777250990 := by rw [subtotal_add 1 600 300,mass_1_600,chunk_1_900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_1200 : subtotal 1 900 300 = 249541247 := by decide +kernel
private theorem mass_1_1200 : subtotal 1 0 1200 = 11026792237 := by rw [subtotal_add 1 900 300,mass_1_900,chunk_1_1200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_1500 : subtotal 1 1200 300 = 192184863 := by decide +kernel
private theorem mass_1_1500 : subtotal 1 0 1500 = 11218977100 := by rw [subtotal_add 1 1200 300,mass_1_1200,chunk_1_1500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_1800 : subtotal 1 1500 300 = 162850815 := by decide +kernel
private theorem mass_1_1800 : subtotal 1 0 1800 = 11381827915 := by rw [subtotal_add 1 1500 300,mass_1_1500,chunk_1_1800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_2100 : subtotal 1 1800 300 = 125336279 := by decide +kernel
private theorem mass_1_2100 : subtotal 1 0 2100 = 11507164194 := by rw [subtotal_add 1 1800 300,mass_1_1800,chunk_1_2100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_2400 : subtotal 1 2100 300 = 105024125 := by decide +kernel
private theorem mass_1_2400 : subtotal 1 0 2400 = 11612188319 := by rw [subtotal_add 1 2100 300,mass_1_2100,chunk_1_2400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_2700 : subtotal 1 2400 300 = 91629442 := by decide +kernel
private theorem mass_1_2700 : subtotal 1 0 2700 = 11703817761 := by rw [subtotal_add 1 2400 300,mass_1_2400,chunk_1_2700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_3000 : subtotal 1 2700 300 = 78292506 := by decide +kernel
private theorem mass_1_3000 : subtotal 1 0 3000 = 11782110267 := by rw [subtotal_add 1 2700 300,mass_1_2700,chunk_1_3000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_3300 : subtotal 1 3000 300 = 78710093 := by decide +kernel
private theorem mass_1_3300 : subtotal 1 0 3300 = 11860820360 := by rw [subtotal_add 1 3000 300,mass_1_3000,chunk_1_3300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_3600 : subtotal 1 3300 300 = 61468538 := by decide +kernel
private theorem mass_1_3600 : subtotal 1 0 3600 = 11922288898 := by rw [subtotal_add 1 3300 300,mass_1_3300,chunk_1_3600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_3900 : subtotal 1 3600 300 = 54024868 := by decide +kernel
private theorem mass_1_3900 : subtotal 1 0 3900 = 11976313766 := by rw [subtotal_add 1 3600 300,mass_1_3600,chunk_1_3900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_4200 : subtotal 1 3900 300 = 57119145 := by decide +kernel
private theorem mass_1_4200 : subtotal 1 0 4200 = 12033432911 := by rw [subtotal_add 1 3900 300,mass_1_3900,chunk_1_4200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_4500 : subtotal 1 4200 300 = 50742688 := by decide +kernel
private theorem mass_1_4500 : subtotal 1 0 4500 = 12084175599 := by rw [subtotal_add 1 4200 300,mass_1_4200,chunk_1_4500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_4800 : subtotal 1 4500 300 = 47501144 := by decide +kernel
private theorem mass_1_4800 : subtotal 1 0 4800 = 12131676743 := by rw [subtotal_add 1 4500 300,mass_1_4500,chunk_1_4800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_5100 : subtotal 1 4800 300 = 43077132 := by decide +kernel
private theorem mass_1_5100 : subtotal 1 0 5100 = 12174753875 := by rw [subtotal_add 1 4800 300,mass_1_4800,chunk_1_5100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_5400 : subtotal 1 5100 300 = 36294415 := by decide +kernel
private theorem mass_1_5400 : subtotal 1 0 5400 = 12211048290 := by rw [subtotal_add 1 5100 300,mass_1_5100,chunk_1_5400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_5700 : subtotal 1 5400 300 = 35267829 := by decide +kernel
private theorem mass_1_5700 : subtotal 1 0 5700 = 12246316119 := by rw [subtotal_add 1 5400 300,mass_1_5400,chunk_1_5700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_6000 : subtotal 1 5700 300 = 32140336 := by decide +kernel
private theorem mass_1_6000 : subtotal 1 0 6000 = 12278456455 := by rw [subtotal_add 1 5700 300,mass_1_5700,chunk_1_6000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_6300 : subtotal 1 6000 300 = 31404983 := by decide +kernel
private theorem mass_1_6300 : subtotal 1 0 6300 = 12309861438 := by rw [subtotal_add 1 6000 300,mass_1_6000,chunk_1_6300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_6600 : subtotal 1 6300 300 = 24841807 := by decide +kernel
private theorem mass_1_6600 : subtotal 1 0 6600 = 12334703245 := by rw [subtotal_add 1 6300 300,mass_1_6300,chunk_1_6600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_6900 : subtotal 1 6600 300 = 27956027 := by decide +kernel
private theorem mass_1_6900 : subtotal 1 0 6900 = 12362659272 := by rw [subtotal_add 1 6600 300,mass_1_6600,chunk_1_6900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_7200 : subtotal 1 6900 300 = 26349709 := by decide +kernel
private theorem mass_1_7200 : subtotal 1 0 7200 = 12389008981 := by rw [subtotal_add 1 6900 300,mass_1_6900,chunk_1_7200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_7500 : subtotal 1 7200 300 = 24950428 := by decide +kernel
private theorem mass_1_7500 : subtotal 1 0 7500 = 12413959409 := by rw [subtotal_add 1 7200 300,mass_1_7200,chunk_1_7500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_7800 : subtotal 1 7500 300 = 23065253 := by decide +kernel
private theorem mass_1_7800 : subtotal 1 0 7800 = 12437024662 := by rw [subtotal_add 1 7500 300,mass_1_7500,chunk_1_7800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_8100 : subtotal 1 7800 300 = 21924524 := by decide +kernel
private theorem mass_1_8100 : subtotal 1 0 8100 = 12458949186 := by rw [subtotal_add 1 7800 300,mass_1_7800,chunk_1_8100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_8400 : subtotal 1 8100 300 = 21068218 := by decide +kernel
private theorem mass_1_8400 : subtotal 1 0 8400 = 12480017404 := by rw [subtotal_add 1 8100 300,mass_1_8100,chunk_1_8400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_8700 : subtotal 1 8400 300 = 19843285 := by decide +kernel
private theorem mass_1_8700 : subtotal 1 0 8700 = 12499860689 := by rw [subtotal_add 1 8400 300,mass_1_8400,chunk_1_8700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_9000 : subtotal 1 8700 300 = 18148278 := by decide +kernel
private theorem mass_1_9000 : subtotal 1 0 9000 = 12518008967 := by rw [subtotal_add 1 8700 300,mass_1_8700,chunk_1_9000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_9300 : subtotal 1 9000 300 = 15956191 := by decide +kernel
private theorem mass_1_9300 : subtotal 1 0 9300 = 12533965158 := by rw [subtotal_add 1 9000 300,mass_1_9000,chunk_1_9300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_9600 : subtotal 1 9300 300 = 15436906 := by decide +kernel
private theorem mass_1_9600 : subtotal 1 0 9600 = 12549402064 := by rw [subtotal_add 1 9300 300,mass_1_9300,chunk_1_9600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_9900 : subtotal 1 9600 300 = 15996566 := by decide +kernel
private theorem mass_1_9900 : subtotal 1 0 9900 = 12565398630 := by rw [subtotal_add 1 9600 300,mass_1_9600,chunk_1_9900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_10200 : subtotal 1 9900 300 = 13906460 := by decide +kernel
private theorem mass_1_10200 : subtotal 1 0 10200 = 12579305090 := by rw [subtotal_add 1 9900 300,mass_1_9900,chunk_1_10200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_10500 : subtotal 1 10200 300 = 14447124 := by decide +kernel
private theorem mass_1_10500 : subtotal 1 0 10500 = 12593752214 := by rw [subtotal_add 1 10200 300,mass_1_10200,chunk_1_10500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_10800 : subtotal 1 10500 300 = 15250653 := by decide +kernel
private theorem mass_1_10800 : subtotal 1 0 10800 = 12609002867 := by rw [subtotal_add 1 10500 300,mass_1_10500,chunk_1_10800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_11100 : subtotal 1 10800 300 = 13038040 := by decide +kernel
private theorem mass_1_11100 : subtotal 1 0 11100 = 12622040907 := by rw [subtotal_add 1 10800 300,mass_1_10800,chunk_1_11100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_11400 : subtotal 1 11100 300 = 13139477 := by decide +kernel
private theorem mass_1_11400 : subtotal 1 0 11400 = 12635180384 := by rw [subtotal_add 1 11100 300,mass_1_11100,chunk_1_11400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_11700 : subtotal 1 11400 300 = 11171970 := by decide +kernel
private theorem mass_1_11700 : subtotal 1 0 11700 = 12646352354 := by rw [subtotal_add 1 11400 300,mass_1_11400,chunk_1_11700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_12000 : subtotal 1 11700 300 = 13031536 := by decide +kernel
private theorem mass_1_12000 : subtotal 1 0 12000 = 12659383890 := by rw [subtotal_add 1 11700 300,mass_1_11700,chunk_1_12000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_12300 : subtotal 1 12000 300 = 11016737 := by decide +kernel
private theorem mass_1_12300 : subtotal 1 0 12300 = 12670400627 := by rw [subtotal_add 1 12000 300,mass_1_12000,chunk_1_12300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_12600 : subtotal 1 12300 300 = 10159381 := by decide +kernel
private theorem mass_1_12600 : subtotal 1 0 12600 = 12680560008 := by rw [subtotal_add 1 12300 300,mass_1_12300,chunk_1_12600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_12900 : subtotal 1 12600 300 = 10837263 := by decide +kernel
private theorem mass_1_12900 : subtotal 1 0 12900 = 12691397271 := by rw [subtotal_add 1 12600 300,mass_1_12600,chunk_1_12900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_13200 : subtotal 1 12900 300 = 10007326 := by decide +kernel
private theorem mass_1_13200 : subtotal 1 0 13200 = 12701404597 := by rw [subtotal_add 1 12900 300,mass_1_12900,chunk_1_13200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_13500 : subtotal 1 13200 300 = 8478448 := by decide +kernel
private theorem mass_1_13500 : subtotal 1 0 13500 = 12709883045 := by rw [subtotal_add 1 13200 300,mass_1_13200,chunk_1_13500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_13800 : subtotal 1 13500 300 = 9094376 := by decide +kernel
private theorem mass_1_13800 : subtotal 1 0 13800 = 12718977421 := by rw [subtotal_add 1 13500 300,mass_1_13500,chunk_1_13800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_14100 : subtotal 1 13800 300 = 8518631 := by decide +kernel
private theorem mass_1_14100 : subtotal 1 0 14100 = 12727496052 := by rw [subtotal_add 1 13800 300,mass_1_13800,chunk_1_14100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_14400 : subtotal 1 14100 300 = 8283086 := by decide +kernel
private theorem mass_1_14400 : subtotal 1 0 14400 = 12735779138 := by rw [subtotal_add 1 14100 300,mass_1_14100,chunk_1_14400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_14700 : subtotal 1 14400 300 = 7002522 := by decide +kernel
private theorem mass_1_14700 : subtotal 1 0 14700 = 12742781660 := by rw [subtotal_add 1 14400 300,mass_1_14400,chunk_1_14700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_15000 : subtotal 1 14700 300 = 8668939 := by decide +kernel
private theorem mass_1_15000 : subtotal 1 0 15000 = 12751450599 := by rw [subtotal_add 1 14700 300,mass_1_14700,chunk_1_15000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_15300 : subtotal 1 15000 300 = 6264934 := by decide +kernel
private theorem mass_1_15300 : subtotal 1 0 15300 = 12757715533 := by rw [subtotal_add 1 15000 300,mass_1_15000,chunk_1_15300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_15600 : subtotal 1 15300 300 = 7626995 := by decide +kernel
private theorem mass_1_15600 : subtotal 1 0 15600 = 12765342528 := by rw [subtotal_add 1 15300 300,mass_1_15300,chunk_1_15600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_15900 : subtotal 1 15600 300 = 6689649 := by decide +kernel
private theorem mass_1_15900 : subtotal 1 0 15900 = 12772032177 := by rw [subtotal_add 1 15600 300,mass_1_15600,chunk_1_15900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_16200 : subtotal 1 15900 300 = 6691016 := by decide +kernel
private theorem mass_1_16200 : subtotal 1 0 16200 = 12778723193 := by rw [subtotal_add 1 15900 300,mass_1_15900,chunk_1_16200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_16500 : subtotal 1 16200 300 = 5846430 := by decide +kernel
private theorem mass_1_16500 : subtotal 1 0 16500 = 12784569623 := by rw [subtotal_add 1 16200 300,mass_1_16200,chunk_1_16500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_16800 : subtotal 1 16500 300 = 6428435 := by decide +kernel
private theorem mass_1_16800 : subtotal 1 0 16800 = 12790998058 := by rw [subtotal_add 1 16500 300,mass_1_16500,chunk_1_16800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_17100 : subtotal 1 16800 300 = 5702621 := by decide +kernel
private theorem mass_1_17100 : subtotal 1 0 17100 = 12796700679 := by rw [subtotal_add 1 16800 300,mass_1_16800,chunk_1_17100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_17400 : subtotal 1 17100 300 = 5394667 := by decide +kernel
private theorem mass_1_17400 : subtotal 1 0 17400 = 12802095346 := by rw [subtotal_add 1 17100 300,mass_1_17100,chunk_1_17400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_17700 : subtotal 1 17400 300 = 5110198 := by decide +kernel
private theorem mass_1_17700 : subtotal 1 0 17700 = 12807205544 := by rw [subtotal_add 1 17400 300,mass_1_17400,chunk_1_17700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_18000 : subtotal 1 17700 300 = 4765756 := by decide +kernel
private theorem mass_1_18000 : subtotal 1 0 18000 = 12811971300 := by rw [subtotal_add 1 17700 300,mass_1_17700,chunk_1_18000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_18300 : subtotal 1 18000 300 = 5090040 := by decide +kernel
private theorem mass_1_18300 : subtotal 1 0 18300 = 12817061340 := by rw [subtotal_add 1 18000 300,mass_1_18000,chunk_1_18300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_18600 : subtotal 1 18300 300 = 4073811 := by decide +kernel
private theorem mass_1_18600 : subtotal 1 0 18600 = 12821135151 := by rw [subtotal_add 1 18300 300,mass_1_18300,chunk_1_18600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_18900 : subtotal 1 18600 300 = 4615289 := by decide +kernel
private theorem mass_1_18900 : subtotal 1 0 18900 = 12825750440 := by rw [subtotal_add 1 18600 300,mass_1_18600,chunk_1_18900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_19200 : subtotal 1 18900 300 = 4644747 := by decide +kernel
private theorem mass_1_19200 : subtotal 1 0 19200 = 12830395187 := by rw [subtotal_add 1 18900 300,mass_1_18900,chunk_1_19200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_19500 : subtotal 1 19200 300 = 3685083 := by decide +kernel
private theorem mass_1_19500 : subtotal 1 0 19500 = 12834080270 := by rw [subtotal_add 1 19200 300,mass_1_19200,chunk_1_19500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_19800 : subtotal 1 19500 300 = 3212312 := by decide +kernel
private theorem mass_1_19800 : subtotal 1 0 19800 = 12837292582 := by rw [subtotal_add 1 19500 300,mass_1_19500,chunk_1_19800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_20100 : subtotal 1 19800 300 = 3376219 := by decide +kernel
private theorem mass_1_20100 : subtotal 1 0 20100 = 12840668801 := by rw [subtotal_add 1 19800 300,mass_1_19800,chunk_1_20100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_20400 : subtotal 1 20100 300 = 3660216 := by decide +kernel
private theorem mass_1_20400 : subtotal 1 0 20400 = 12844329017 := by rw [subtotal_add 1 20100 300,mass_1_20100,chunk_1_20400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_20700 : subtotal 1 20400 300 = 3589457 := by decide +kernel
private theorem mass_1_20700 : subtotal 1 0 20700 = 12847918474 := by rw [subtotal_add 1 20400 300,mass_1_20400,chunk_1_20700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_21000 : subtotal 1 20700 300 = 2853986 := by decide +kernel
private theorem mass_1_21000 : subtotal 1 0 21000 = 12850772460 := by rw [subtotal_add 1 20700 300,mass_1_20700,chunk_1_21000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_21300 : subtotal 1 21000 300 = 3429797 := by decide +kernel
private theorem mass_1_21300 : subtotal 1 0 21300 = 12854202257 := by rw [subtotal_add 1 21000 300,mass_1_21000,chunk_1_21300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_21600 : subtotal 1 21300 300 = 2715334 := by decide +kernel
private theorem mass_1_21600 : subtotal 1 0 21600 = 12856917591 := by rw [subtotal_add 1 21300 300,mass_1_21300,chunk_1_21600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_21900 : subtotal 1 21600 300 = 2619451 := by decide +kernel
private theorem mass_1_21900 : subtotal 1 0 21900 = 12859537042 := by rw [subtotal_add 1 21600 300,mass_1_21600,chunk_1_21900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_22200 : subtotal 1 21900 300 = 2629451 := by decide +kernel
private theorem mass_1_22200 : subtotal 1 0 22200 = 12862166493 := by rw [subtotal_add 1 21900 300,mass_1_21900,chunk_1_22200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_22500 : subtotal 1 22200 300 = 2705338 := by decide +kernel
private theorem mass_1_22500 : subtotal 1 0 22500 = 12864871831 := by rw [subtotal_add 1 22200 300,mass_1_22200,chunk_1_22500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_22800 : subtotal 1 22500 300 = 2437304 := by decide +kernel
private theorem mass_1_22800 : subtotal 1 0 22800 = 12867309135 := by rw [subtotal_add 1 22500 300,mass_1_22500,chunk_1_22800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_23100 : subtotal 1 22800 300 = 1999560 := by decide +kernel
private theorem mass_1_23100 : subtotal 1 0 23100 = 12869308695 := by rw [subtotal_add 1 22800 300,mass_1_22800,chunk_1_23100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_23400 : subtotal 1 23100 300 = 1947210 := by decide +kernel
private theorem mass_1_23400 : subtotal 1 0 23400 = 12871255905 := by rw [subtotal_add 1 23100 300,mass_1_23100,chunk_1_23400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_23700 : subtotal 1 23400 300 = 1806822 := by decide +kernel
private theorem mass_1_23700 : subtotal 1 0 23700 = 12873062727 := by rw [subtotal_add 1 23400 300,mass_1_23400,chunk_1_23700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_24000 : subtotal 1 23700 300 = 1832972 := by decide +kernel
private theorem mass_1_24000 : subtotal 1 0 24000 = 12874895699 := by rw [subtotal_add 1 23700 300,mass_1_23700,chunk_1_24000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_24300 : subtotal 1 24000 300 = 1893678 := by decide +kernel
private theorem mass_1_24300 : subtotal 1 0 24300 = 12876789377 := by rw [subtotal_add 1 24000 300,mass_1_24000,chunk_1_24300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_24600 : subtotal 1 24300 300 = 1751398 := by decide +kernel
private theorem mass_1_24600 : subtotal 1 0 24600 = 12878540775 := by rw [subtotal_add 1 24300 300,mass_1_24300,chunk_1_24600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_24900 : subtotal 1 24600 300 = 1422220 := by decide +kernel
private theorem mass_1_24900 : subtotal 1 0 24900 = 12879962995 := by rw [subtotal_add 1 24600 300,mass_1_24600,chunk_1_24900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_25200 : subtotal 1 24900 300 = 1405775 := by decide +kernel
private theorem mass_1_25200 : subtotal 1 0 25200 = 12881368770 := by rw [subtotal_add 1 24900 300,mass_1_24900,chunk_1_25200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_25500 : subtotal 1 25200 300 = 1391486 := by decide +kernel
private theorem mass_1_25500 : subtotal 1 0 25500 = 12882760256 := by rw [subtotal_add 1 25200 300,mass_1_25200,chunk_1_25500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_25800 : subtotal 1 25500 300 = 1287740 := by decide +kernel
private theorem mass_1_25800 : subtotal 1 0 25800 = 12884047996 := by rw [subtotal_add 1 25500 300,mass_1_25500,chunk_1_25800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_26100 : subtotal 1 25800 300 = 1028384 := by decide +kernel
private theorem mass_1_26100 : subtotal 1 0 26100 = 12885076380 := by rw [subtotal_add 1 25800 300,mass_1_25800,chunk_1_26100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_26400 : subtotal 1 26100 300 = 1130245 := by decide +kernel
private theorem mass_1_26400 : subtotal 1 0 26400 = 12886206625 := by rw [subtotal_add 1 26100 300,mass_1_26100,chunk_1_26400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_26700 : subtotal 1 26400 300 = 867145 := by decide +kernel
private theorem mass_1_26700 : subtotal 1 0 26700 = 12887073770 := by rw [subtotal_add 1 26400 300,mass_1_26400,chunk_1_26700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_27000 : subtotal 1 26700 300 = 765388 := by decide +kernel
private theorem mass_1_27000 : subtotal 1 0 27000 = 12887839158 := by rw [subtotal_add 1 26700 300,mass_1_26700,chunk_1_27000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_27300 : subtotal 1 27000 300 = 818512 := by decide +kernel
private theorem mass_1_27300 : subtotal 1 0 27300 = 12888657670 := by rw [subtotal_add 1 27000 300,mass_1_27000,chunk_1_27300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_27600 : subtotal 1 27300 300 = 660634 := by decide +kernel
private theorem mass_1_27600 : subtotal 1 0 27600 = 12889318304 := by rw [subtotal_add 1 27300 300,mass_1_27300,chunk_1_27600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_27900 : subtotal 1 27600 300 = 549674 := by decide +kernel
private theorem mass_1_27900 : subtotal 1 0 27900 = 12889867978 := by rw [subtotal_add 1 27600 300,mass_1_27600,chunk_1_27900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_28200 : subtotal 1 27900 300 = 528376 := by decide +kernel
private theorem mass_1_28200 : subtotal 1 0 28200 = 12890396354 := by rw [subtotal_add 1 27900 300,mass_1_27900,chunk_1_28200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_28500 : subtotal 1 28200 300 = 399804 := by decide +kernel
private theorem mass_1_28500 : subtotal 1 0 28500 = 12890796158 := by rw [subtotal_add 1 28200 300,mass_1_28200,chunk_1_28500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_28800 : subtotal 1 28500 300 = 293547 := by decide +kernel
private theorem mass_1_28800 : subtotal 1 0 28800 = 12891089705 := by rw [subtotal_add 1 28500 300,mass_1_28500,chunk_1_28800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_29100 : subtotal 1 28800 300 = 256866 := by decide +kernel
private theorem mass_1_29100 : subtotal 1 0 29100 = 12891346571 := by rw [subtotal_add 1 28800 300,mass_1_28800,chunk_1_29100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_29400 : subtotal 1 29100 300 = 180038 := by decide +kernel
private theorem mass_1_29400 : subtotal 1 0 29400 = 12891526609 := by rw [subtotal_add 1 29100 300,mass_1_29100,chunk_1_29400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_29700 : subtotal 1 29400 300 = 114388 := by decide +kernel
private theorem mass_1_29700 : subtotal 1 0 29700 = 12891640997 := by rw [subtotal_add 1 29400 300,mass_1_29400,chunk_1_29700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_1_30000 : subtotal 1 29700 300 = 33838 := by decide +kernel
private theorem mass_1_30000 : subtotal 1 0 30000 = 12891674835 := by rw [subtotal_add 1 29700 300,mass_1_29700,chunk_1_30000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_300 : subtotal 11 0 300 = 12213989033 := by decide +kernel
private theorem mass_11_300 : subtotal 11 0 300 = 12213989033 := chunk_11_300
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_600 : subtotal 11 300 300 = 721125523 := by decide +kernel
private theorem mass_11_600 : subtotal 11 0 600 = 12935114556 := by rw [subtotal_add 11 300 300,mass_11_300,chunk_11_600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_900 : subtotal 11 600 300 = 396561088 := by decide +kernel
private theorem mass_11_900 : subtotal 11 0 900 = 13331675644 := by rw [subtotal_add 11 600 300,mass_11_600,chunk_11_900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_1200 : subtotal 11 900 300 = 252742543 := by decide +kernel
private theorem mass_11_1200 : subtotal 11 0 1200 = 13584418187 := by rw [subtotal_add 11 900 300,mass_11_900,chunk_11_1200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_1500 : subtotal 11 1200 300 = 203728276 := by decide +kernel
private theorem mass_11_1500 : subtotal 11 0 1500 = 13788146463 := by rw [subtotal_add 11 1200 300,mass_11_1200,chunk_11_1500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_1800 : subtotal 11 1500 300 = 152643440 := by decide +kernel
private theorem mass_11_1800 : subtotal 11 0 1800 = 13940789903 := by rw [subtotal_add 11 1500 300,mass_11_1500,chunk_11_1800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_2100 : subtotal 11 1800 300 = 125897696 := by decide +kernel
private theorem mass_11_2100 : subtotal 11 0 2100 = 14066687599 := by rw [subtotal_add 11 1800 300,mass_11_1800,chunk_11_2100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_2400 : subtotal 11 2100 300 = 110913487 := by decide +kernel
private theorem mass_11_2400 : subtotal 11 0 2400 = 14177601086 := by rw [subtotal_add 11 2100 300,mass_11_2100,chunk_11_2400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_2700 : subtotal 11 2400 300 = 91481988 := by decide +kernel
private theorem mass_11_2700 : subtotal 11 0 2700 = 14269083074 := by rw [subtotal_add 11 2400 300,mass_11_2400,chunk_11_2700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_3000 : subtotal 11 2700 300 = 87651470 := by decide +kernel
private theorem mass_11_3000 : subtotal 11 0 3000 = 14356734544 := by rw [subtotal_add 11 2700 300,mass_11_2700,chunk_11_3000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_3300 : subtotal 11 3000 300 = 72392934 := by decide +kernel
private theorem mass_11_3300 : subtotal 11 0 3300 = 14429127478 := by rw [subtotal_add 11 3000 300,mass_11_3000,chunk_11_3300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_3600 : subtotal 11 3300 300 = 62386442 := by decide +kernel
private theorem mass_11_3600 : subtotal 11 0 3600 = 14491513920 := by rw [subtotal_add 11 3300 300,mass_11_3300,chunk_11_3600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_3900 : subtotal 11 3600 300 = 58114207 := by decide +kernel
private theorem mass_11_3900 : subtotal 11 0 3900 = 14549628127 := by rw [subtotal_add 11 3600 300,mass_11_3600,chunk_11_3900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_4200 : subtotal 11 3900 300 = 56941614 := by decide +kernel
private theorem mass_11_4200 : subtotal 11 0 4200 = 14606569741 := by rw [subtotal_add 11 3900 300,mass_11_3900,chunk_11_4200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_4500 : subtotal 11 4200 300 = 48386548 := by decide +kernel
private theorem mass_11_4500 : subtotal 11 0 4500 = 14654956289 := by rw [subtotal_add 11 4200 300,mass_11_4200,chunk_11_4500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_4800 : subtotal 11 4500 300 = 45734995 := by decide +kernel
private theorem mass_11_4800 : subtotal 11 0 4800 = 14700691284 := by rw [subtotal_add 11 4500 300,mass_11_4500,chunk_11_4800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_5100 : subtotal 11 4800 300 = 40044666 := by decide +kernel
private theorem mass_11_5100 : subtotal 11 0 5100 = 14740735950 := by rw [subtotal_add 11 4800 300,mass_11_4800,chunk_11_5100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_5400 : subtotal 11 5100 300 = 39703974 := by decide +kernel
private theorem mass_11_5400 : subtotal 11 0 5400 = 14780439924 := by rw [subtotal_add 11 5100 300,mass_11_5100,chunk_11_5400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_5700 : subtotal 11 5400 300 = 38297880 := by decide +kernel
private theorem mass_11_5700 : subtotal 11 0 5700 = 14818737804 := by rw [subtotal_add 11 5400 300,mass_11_5400,chunk_11_5700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_6000 : subtotal 11 5700 300 = 32663567 := by decide +kernel
private theorem mass_11_6000 : subtotal 11 0 6000 = 14851401371 := by rw [subtotal_add 11 5700 300,mass_11_5700,chunk_11_6000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_6300 : subtotal 11 6000 300 = 29833722 := by decide +kernel
private theorem mass_11_6300 : subtotal 11 0 6300 = 14881235093 := by rw [subtotal_add 11 6000 300,mass_11_6000,chunk_11_6300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_6600 : subtotal 11 6300 300 = 28143557 := by decide +kernel
private theorem mass_11_6600 : subtotal 11 0 6600 = 14909378650 := by rw [subtotal_add 11 6300 300,mass_11_6300,chunk_11_6600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_6900 : subtotal 11 6600 300 = 26189960 := by decide +kernel
private theorem mass_11_6900 : subtotal 11 0 6900 = 14935568610 := by rw [subtotal_add 11 6600 300,mass_11_6600,chunk_11_6900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_7200 : subtotal 11 6900 300 = 25066424 := by decide +kernel
private theorem mass_11_7200 : subtotal 11 0 7200 = 14960635034 := by rw [subtotal_add 11 6900 300,mass_11_6900,chunk_11_7200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_7500 : subtotal 11 7200 300 = 24044779 := by decide +kernel
private theorem mass_11_7500 : subtotal 11 0 7500 = 14984679813 := by rw [subtotal_add 11 7200 300,mass_11_7200,chunk_11_7500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_7800 : subtotal 11 7500 300 = 24244223 := by decide +kernel
private theorem mass_11_7800 : subtotal 11 0 7800 = 15008924036 := by rw [subtotal_add 11 7500 300,mass_11_7500,chunk_11_7800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_8100 : subtotal 11 7800 300 = 20251991 := by decide +kernel
private theorem mass_11_8100 : subtotal 11 0 8100 = 15029176027 := by rw [subtotal_add 11 7800 300,mass_11_7800,chunk_11_8100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_8400 : subtotal 11 8100 300 = 20052307 := by decide +kernel
private theorem mass_11_8400 : subtotal 11 0 8400 = 15049228334 := by rw [subtotal_add 11 8100 300,mass_11_8100,chunk_11_8400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_8700 : subtotal 11 8400 300 = 20605079 := by decide +kernel
private theorem mass_11_8700 : subtotal 11 0 8700 = 15069833413 := by rw [subtotal_add 11 8400 300,mass_11_8400,chunk_11_8700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_9000 : subtotal 11 8700 300 = 19136337 := by decide +kernel
private theorem mass_11_9000 : subtotal 11 0 9000 = 15088969750 := by rw [subtotal_add 11 8700 300,mass_11_8700,chunk_11_9000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_9300 : subtotal 11 9000 300 = 16636346 := by decide +kernel
private theorem mass_11_9300 : subtotal 11 0 9300 = 15105606096 := by rw [subtotal_add 11 9000 300,mass_11_9000,chunk_11_9300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_9600 : subtotal 11 9300 300 = 16555332 := by decide +kernel
private theorem mass_11_9600 : subtotal 11 0 9600 = 15122161428 := by rw [subtotal_add 11 9300 300,mass_11_9300,chunk_11_9600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_9900 : subtotal 11 9600 300 = 17256038 := by decide +kernel
private theorem mass_11_9900 : subtotal 11 0 9900 = 15139417466 := by rw [subtotal_add 11 9600 300,mass_11_9600,chunk_11_9900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_10200 : subtotal 11 9900 300 = 17238711 := by decide +kernel
private theorem mass_11_10200 : subtotal 11 0 10200 = 15156656177 := by rw [subtotal_add 11 9900 300,mass_11_9900,chunk_11_10200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_10500 : subtotal 11 10200 300 = 14039269 := by decide +kernel
private theorem mass_11_10500 : subtotal 11 0 10500 = 15170695446 := by rw [subtotal_add 11 10200 300,mass_11_10200,chunk_11_10500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_10800 : subtotal 11 10500 300 = 14533375 := by decide +kernel
private theorem mass_11_10800 : subtotal 11 0 10800 = 15185228821 := by rw [subtotal_add 11 10500 300,mass_11_10500,chunk_11_10800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_11100 : subtotal 11 10800 300 = 12528048 := by decide +kernel
private theorem mass_11_11100 : subtotal 11 0 11100 = 15197756869 := by rw [subtotal_add 11 10800 300,mass_11_10800,chunk_11_11100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_11400 : subtotal 11 11100 300 = 12663892 := by decide +kernel
private theorem mass_11_11400 : subtotal 11 0 11400 = 15210420761 := by rw [subtotal_add 11 11100 300,mass_11_11100,chunk_11_11400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_11700 : subtotal 11 11400 300 = 12948158 := by decide +kernel
private theorem mass_11_11700 : subtotal 11 0 11700 = 15223368919 := by rw [subtotal_add 11 11400 300,mass_11_11400,chunk_11_11700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_12000 : subtotal 11 11700 300 = 11187867 := by decide +kernel
private theorem mass_11_12000 : subtotal 11 0 12000 = 15234556786 := by rw [subtotal_add 11 11700 300,mass_11_11700,chunk_11_12000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_12300 : subtotal 11 12000 300 = 10440277 := by decide +kernel
private theorem mass_11_12300 : subtotal 11 0 12300 = 15244997063 := by rw [subtotal_add 11 12000 300,mass_11_12000,chunk_11_12300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_12600 : subtotal 11 12300 300 = 9996707 := by decide +kernel
private theorem mass_11_12600 : subtotal 11 0 12600 = 15254993770 := by rw [subtotal_add 11 12300 300,mass_11_12300,chunk_11_12600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_12900 : subtotal 11 12600 300 = 10292245 := by decide +kernel
private theorem mass_11_12900 : subtotal 11 0 12900 = 15265286015 := by rw [subtotal_add 11 12600 300,mass_11_12600,chunk_11_12900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_13200 : subtotal 11 12900 300 = 9620233 := by decide +kernel
private theorem mass_11_13200 : subtotal 11 0 13200 = 15274906248 := by rw [subtotal_add 11 12900 300,mass_11_12900,chunk_11_13200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_13500 : subtotal 11 13200 300 = 9729896 := by decide +kernel
private theorem mass_11_13500 : subtotal 11 0 13500 = 15284636144 := by rw [subtotal_add 11 13200 300,mass_11_13200,chunk_11_13500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_13800 : subtotal 11 13500 300 = 8745923 := by decide +kernel
private theorem mass_11_13800 : subtotal 11 0 13800 = 15293382067 := by rw [subtotal_add 11 13500 300,mass_11_13500,chunk_11_13800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_14100 : subtotal 11 13800 300 = 8741301 := by decide +kernel
private theorem mass_11_14100 : subtotal 11 0 14100 = 15302123368 := by rw [subtotal_add 11 13800 300,mass_11_13800,chunk_11_14100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_14400 : subtotal 11 14100 300 = 8843521 := by decide +kernel
private theorem mass_11_14400 : subtotal 11 0 14400 = 15310966889 := by rw [subtotal_add 11 14100 300,mass_11_14100,chunk_11_14400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_14700 : subtotal 11 14400 300 = 7007420 := by decide +kernel
private theorem mass_11_14700 : subtotal 11 0 14700 = 15317974309 := by rw [subtotal_add 11 14400 300,mass_11_14400,chunk_11_14700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_15000 : subtotal 11 14700 300 = 7241359 := by decide +kernel
private theorem mass_11_15000 : subtotal 11 0 15000 = 15325215668 := by rw [subtotal_add 11 14700 300,mass_11_14700,chunk_11_15000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_15300 : subtotal 11 15000 300 = 7345992 := by decide +kernel
private theorem mass_11_15300 : subtotal 11 0 15300 = 15332561660 := by rw [subtotal_add 11 15000 300,mass_11_15000,chunk_11_15300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_15600 : subtotal 11 15300 300 = 7341592 := by decide +kernel
private theorem mass_11_15600 : subtotal 11 0 15600 = 15339903252 := by rw [subtotal_add 11 15300 300,mass_11_15300,chunk_11_15600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_15900 : subtotal 11 15600 300 = 5882926 := by decide +kernel
private theorem mass_11_15900 : subtotal 11 0 15900 = 15345786178 := by rw [subtotal_add 11 15600 300,mass_11_15600,chunk_11_15900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_16200 : subtotal 11 15900 300 = 6256582 := by decide +kernel
private theorem mass_11_16200 : subtotal 11 0 16200 = 15352042760 := by rw [subtotal_add 11 15900 300,mass_11_15900,chunk_11_16200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_16500 : subtotal 11 16200 300 = 6176630 := by decide +kernel
private theorem mass_11_16500 : subtotal 11 0 16500 = 15358219390 := by rw [subtotal_add 11 16200 300,mass_11_16200,chunk_11_16500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_16800 : subtotal 11 16500 300 = 5771730 := by decide +kernel
private theorem mass_11_16800 : subtotal 11 0 16800 = 15363991120 := by rw [subtotal_add 11 16500 300,mass_11_16500,chunk_11_16800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_17100 : subtotal 11 16800 300 = 5768077 := by decide +kernel
private theorem mass_11_17100 : subtotal 11 0 17100 = 15369759197 := by rw [subtotal_add 11 16800 300,mass_11_16800,chunk_11_17100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_17400 : subtotal 11 17100 300 = 5623230 := by decide +kernel
private theorem mass_11_17400 : subtotal 11 0 17400 = 15375382427 := by rw [subtotal_add 11 17100 300,mass_11_17100,chunk_11_17400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_17700 : subtotal 11 17400 300 = 5461698 := by decide +kernel
private theorem mass_11_17700 : subtotal 11 0 17700 = 15380844125 := by rw [subtotal_add 11 17400 300,mass_11_17400,chunk_11_17700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_18000 : subtotal 11 17700 300 = 5173723 := by decide +kernel
private theorem mass_11_18000 : subtotal 11 0 18000 = 15386017848 := by rw [subtotal_add 11 17700 300,mass_11_17700,chunk_11_18000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_18300 : subtotal 11 18000 300 = 5023991 := by decide +kernel
private theorem mass_11_18300 : subtotal 11 0 18300 = 15391041839 := by rw [subtotal_add 11 18000 300,mass_11_18000,chunk_11_18300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_18600 : subtotal 11 18300 300 = 4256098 := by decide +kernel
private theorem mass_11_18600 : subtotal 11 0 18600 = 15395297937 := by rw [subtotal_add 11 18300 300,mass_11_18300,chunk_11_18600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_18900 : subtotal 11 18600 300 = 4437721 := by decide +kernel
private theorem mass_11_18900 : subtotal 11 0 18900 = 15399735658 := by rw [subtotal_add 11 18600 300,mass_11_18600,chunk_11_18900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_19200 : subtotal 11 18900 300 = 4544470 := by decide +kernel
private theorem mass_11_19200 : subtotal 11 0 19200 = 15404280128 := by rw [subtotal_add 11 18900 300,mass_11_18900,chunk_11_19200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_19500 : subtotal 11 19200 300 = 3799949 := by decide +kernel
private theorem mass_11_19500 : subtotal 11 0 19500 = 15408080077 := by rw [subtotal_add 11 19200 300,mass_11_19200,chunk_11_19500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_19800 : subtotal 11 19500 300 = 3745812 := by decide +kernel
private theorem mass_11_19800 : subtotal 11 0 19800 = 15411825889 := by rw [subtotal_add 11 19500 300,mass_11_19500,chunk_11_19800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_20100 : subtotal 11 19800 300 = 3931371 := by decide +kernel
private theorem mass_11_20100 : subtotal 11 0 20100 = 15415757260 := by rw [subtotal_add 11 19800 300,mass_11_19800,chunk_11_20100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_20400 : subtotal 11 20100 300 = 3612463 := by decide +kernel
private theorem mass_11_20400 : subtotal 11 0 20400 = 15419369723 := by rw [subtotal_add 11 20100 300,mass_11_20100,chunk_11_20400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_20700 : subtotal 11 20400 300 = 3170959 := by decide +kernel
private theorem mass_11_20700 : subtotal 11 0 20700 = 15422540682 := by rw [subtotal_add 11 20400 300,mass_11_20400,chunk_11_20700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_21000 : subtotal 11 20700 300 = 3509706 := by decide +kernel
private theorem mass_11_21000 : subtotal 11 0 21000 = 15426050388 := by rw [subtotal_add 11 20700 300,mass_11_20700,chunk_11_21000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_21300 : subtotal 11 21000 300 = 2921089 := by decide +kernel
private theorem mass_11_21300 : subtotal 11 0 21300 = 15428971477 := by rw [subtotal_add 11 21000 300,mass_11_21000,chunk_11_21300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_21600 : subtotal 11 21300 300 = 2906397 := by decide +kernel
private theorem mass_11_21600 : subtotal 11 0 21600 = 15431877874 := by rw [subtotal_add 11 21300 300,mass_11_21300,chunk_11_21600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_21900 : subtotal 11 21600 300 = 2658939 := by decide +kernel
private theorem mass_11_21900 : subtotal 11 0 21900 = 15434536813 := by rw [subtotal_add 11 21600 300,mass_11_21600,chunk_11_21900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_22200 : subtotal 11 21900 300 = 2629091 := by decide +kernel
private theorem mass_11_22200 : subtotal 11 0 22200 = 15437165904 := by rw [subtotal_add 11 21900 300,mass_11_21900,chunk_11_22200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_22500 : subtotal 11 22200 300 = 2327751 := by decide +kernel
private theorem mass_11_22500 : subtotal 11 0 22500 = 15439493655 := by rw [subtotal_add 11 22200 300,mass_11_22200,chunk_11_22500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_22800 : subtotal 11 22500 300 = 2372721 := by decide +kernel
private theorem mass_11_22800 : subtotal 11 0 22800 = 15441866376 := by rw [subtotal_add 11 22500 300,mass_11_22500,chunk_11_22800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_23100 : subtotal 11 22800 300 = 2427166 := by decide +kernel
private theorem mass_11_23100 : subtotal 11 0 23100 = 15444293542 := by rw [subtotal_add 11 22800 300,mass_11_22800,chunk_11_23100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_23400 : subtotal 11 23100 300 = 2180448 := by decide +kernel
private theorem mass_11_23400 : subtotal 11 0 23400 = 15446473990 := by rw [subtotal_add 11 23100 300,mass_11_23100,chunk_11_23400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_23700 : subtotal 11 23400 300 = 1975444 := by decide +kernel
private theorem mass_11_23700 : subtotal 11 0 23700 = 15448449434 := by rw [subtotal_add 11 23400 300,mass_11_23400,chunk_11_23700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_24000 : subtotal 11 23700 300 = 1553122 := by decide +kernel
private theorem mass_11_24000 : subtotal 11 0 24000 = 15450002556 := by rw [subtotal_add 11 23700 300,mass_11_23700,chunk_11_24000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_24300 : subtotal 11 24000 300 = 1767491 := by decide +kernel
private theorem mass_11_24300 : subtotal 11 0 24300 = 15451770047 := by rw [subtotal_add 11 24000 300,mass_11_24000,chunk_11_24300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_24600 : subtotal 11 24300 300 = 1541324 := by decide +kernel
private theorem mass_11_24600 : subtotal 11 0 24600 = 15453311371 := by rw [subtotal_add 11 24300 300,mass_11_24300,chunk_11_24600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_24900 : subtotal 11 24600 300 = 1482553 := by decide +kernel
private theorem mass_11_24900 : subtotal 11 0 24900 = 15454793924 := by rw [subtotal_add 11 24600 300,mass_11_24600,chunk_11_24900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_25200 : subtotal 11 24900 300 = 1206332 := by decide +kernel
private theorem mass_11_25200 : subtotal 11 0 25200 = 15456000256 := by rw [subtotal_add 11 24900 300,mass_11_24900,chunk_11_25200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_25500 : subtotal 11 25200 300 = 1542233 := by decide +kernel
private theorem mass_11_25500 : subtotal 11 0 25500 = 15457542489 := by rw [subtotal_add 11 25200 300,mass_11_25200,chunk_11_25500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_25800 : subtotal 11 25500 300 = 1273294 := by decide +kernel
private theorem mass_11_25800 : subtotal 11 0 25800 = 15458815783 := by rw [subtotal_add 11 25500 300,mass_11_25500,chunk_11_25800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_26100 : subtotal 11 25800 300 = 1091704 := by decide +kernel
private theorem mass_11_26100 : subtotal 11 0 26100 = 15459907487 := by rw [subtotal_add 11 25800 300,mass_11_25800,chunk_11_26100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_26400 : subtotal 11 26100 300 = 1001149 := by decide +kernel
private theorem mass_11_26400 : subtotal 11 0 26400 = 15460908636 := by rw [subtotal_add 11 26100 300,mass_11_26100,chunk_11_26400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_26700 : subtotal 11 26400 300 = 1054411 := by decide +kernel
private theorem mass_11_26700 : subtotal 11 0 26700 = 15461963047 := by rw [subtotal_add 11 26400 300,mass_11_26400,chunk_11_26700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_27000 : subtotal 11 26700 300 = 843409 := by decide +kernel
private theorem mass_11_27000 : subtotal 11 0 27000 = 15462806456 := by rw [subtotal_add 11 26700 300,mass_11_26700,chunk_11_27000]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_27300 : subtotal 11 27000 300 = 776089 := by decide +kernel
private theorem mass_11_27300 : subtotal 11 0 27300 = 15463582545 := by rw [subtotal_add 11 27000 300,mass_11_27000,chunk_11_27300]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_27600 : subtotal 11 27300 300 = 695449 := by decide +kernel
private theorem mass_11_27600 : subtotal 11 0 27600 = 15464277994 := by rw [subtotal_add 11 27300 300,mass_11_27300,chunk_11_27600]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_27900 : subtotal 11 27600 300 = 639112 := by decide +kernel
private theorem mass_11_27900 : subtotal 11 0 27900 = 15464917106 := by rw [subtotal_add 11 27600 300,mass_11_27600,chunk_11_27900]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_28200 : subtotal 11 27900 300 = 484400 := by decide +kernel
private theorem mass_11_28200 : subtotal 11 0 28200 = 15465401506 := by rw [subtotal_add 11 27900 300,mass_11_27900,chunk_11_28200]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_28500 : subtotal 11 28200 300 = 389484 := by decide +kernel
private theorem mass_11_28500 : subtotal 11 0 28500 = 15465790990 := by rw [subtotal_add 11 28200 300,mass_11_28200,chunk_11_28500]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_28800 : subtotal 11 28500 300 = 337503 := by decide +kernel
private theorem mass_11_28800 : subtotal 11 0 28800 = 15466128493 := by rw [subtotal_add 11 28500 300,mass_11_28500,chunk_11_28800]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_29100 : subtotal 11 28800 300 = 245693 := by decide +kernel
private theorem mass_11_29100 : subtotal 11 0 29100 = 15466374186 := by rw [subtotal_add 11 28800 300,mass_11_28800,chunk_11_29100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_29400 : subtotal 11 29100 300 = 178967 := by decide +kernel
private theorem mass_11_29400 : subtotal 11 0 29400 = 15466553153 := by rw [subtotal_add 11 29100 300,mass_11_29100,chunk_11_29400]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_29700 : subtotal 11 29400 300 = 114716 := by decide +kernel
private theorem mass_11_29700 : subtotal 11 0 29700 = 15466667869 := by rw [subtotal_add 11 29400 300,mass_11_29400,chunk_11_29700]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem chunk_11_30000 : subtotal 11 29700 300 = 34173 := by decide +kernel
private theorem mass_11_30000 : subtotal 11 0 30000 = 15466702042 := by rw [subtotal_add 11 29700 300,mass_11_29700,chunk_11_30000]
-- For a negative-sign divisor q, q+1 divides n-1. Any p dividing q+1 is excluded from the support.
private abbrev Star := ℕ × Finset ℕ
private def vertices (s : Star) := insert s.1 s.2
private def credit (s : Star) := min (excess 1 s.1) (∑ q ∈ s.2, excess 1 q)

private def allVertices : List Star → Finset ℕ
  | [] => ∅
  | s :: rest => vertices s ∪ allVertices rest
private def allCredits : List Star → ℕ
  | [] => 0
  | s :: rest => credit s + allCredits rest
private def admissible : List Star → Bool
  | [] => true
  | s :: rest => decide (∀ q ∈ s.2, s.1 ∣ q+1) &&
      decide (Disjoint (vertices s) (allVertices rest)) && admissible rest

private theorem one_loss (B : Finset ℕ) (cannot : ∀ p ∈ B, ∀ q ∈ B, ¬p ∣ q+1)
    (s : Star) (edges : ∀ q ∈ s.2, s.1 ∣ q+1) :
    credit s ≤ ∑ p ∈ vertices s \ B, excess 1 p := by
  by_cases hit : s.1 ∈ B
  · apply le_trans (min_le_right _ _)
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
    intro q h
    exact mem_sdiff.mpr ⟨mem_insert_of_mem h,fun hq => cannot s.1 hit q hq (edges q h)⟩
  · apply le_trans (min_le_left _ _)
    apply Finset.single_le_sum (f := excess 1) (fun _ _ => Nat.zero_le _)
    exact mem_sdiff.mpr ⟨mem_insert_self _ _,hit⟩

private theorem forest_loss (B : Finset ℕ) (cannot : ∀ p ∈ B, ∀ q ∈ B, ¬p ∣ q+1)
    (stars : List Star) (valid : admissible stars = true) :
    allCredits stars ≤ ∑ p ∈ allVertices stars \ B, excess 1 p := by
  induction stars with
  | nil => simp [allCredits,allVertices]
  | cons s rest ih =>
    simp only [admissible,Bool.and_eq_true_iff,decide_eq_true_eq] at valid
    obtain ⟨⟨edges,separate⟩,ok⟩ := valid
    rw [allVertices,Finset.union_sdiff_distrib,Finset.sum_union (separate.mono sdiff_subset sdiff_subset)]
    exact Nat.add_le_add (one_loss B cannot s edges) (ih ok)

private def exclusions : List Star := [
  (37,{73,2293,3181,4513,4957,6733,7177,7621}),
  (13,{181,337,1117,1429,1741,2053,2521,2677}),
  (97,{193,11833,23473,25801,36277,37441,39769,40933}),
  (157,{313,9733,11617,22921,28573,32341,36109,37993}),
  (229,{457,5953,14197,22441,25189,49921,60913,74653}),
  (61,{853,3049,6709,10369,13297,14029,15493,25741}),
  (577,{1153,42697,70393,77317,118861,132709,167329,215797}),
  (601,{1201,58897,66109,116593,145441,167077,174289,181501}),
  (661,{1321,25117,33049,152029,191689,199621,231349,263077}),
  (109,{2833,5449,15913,22453,23761,32917,35533,38149}),
  (877,{1753,12277,96469,106993,117517,201709,254329,306949}),
  (829,{1657,71293,130981,140929,170773,190669,220513,319993}),
  (937,{1873,69337,103069,181777,226753,237997,271729,282973}),
  (241,{3373,9157,12049,29401,58321,81457,84349,95917}),
  (997,{1993,61813,121633,133597,169489,229309,289129,325021}),
  (1069,{2137,27793,104761,168901,181729,258697}),
  (1009,{2017,110989,159421,171529,183637,244177,341041,353149}),
  (1237,{2473,17317,136069,225133,239977,284509}),
  (1297,{2593,33721,64849,158233,189361,236053,345001}),
  (397,{5557,10321,34141,43669,53197,67489,72253,77017}),
  (277,{3877,30469,37117,63709,67033,73681,80329,83653}),
  (1609,{3217,61141,80449,138373,176989,292837}),
  (613,{8581,15937,23293,30649,45361,67429,82141,133633}),
  (2029,{4057,77101,101449,198841}),
  (433,{11257,16453,21649,42433,47629,73609,141157,151549}),
  (2089,{4177,129517,254857,330061}),
  (373,{9697,14173,32077,63409,76837,139501,143977,161881}),
  (2221,{4441,111049,270961,297613}),
  (2617,{5233,36637,68041,225061,350677}),
  (2281,{4561,86677}),
  (2557,{5113,35797,127849}),
  (541,{7573,53017,59509,72493,91969,104953,117937,124429}),
  (757,{10597,19681,46933,65101,83269,92353,146857,219529}),
  (673,{9421,17497,49801,98257,138637,154789,227473,251701}),
  (3061,{6121,42853,299977}),
  (3169,{6337,82393,158449,196477,272533})]

private theorem exclusions_ok : admissible exclusions = true := by decide +kernel
private theorem missed_weight : allCredits exclusions = 1909621169 := by decide +kernel
private theorem vertices_small : allVertices exclusions ⊆ range 360000 := by
  intro q h
  exact mem_range.mpr ((by decide +kernel : ∀ p ∈ allVertices exclusions, p < 360000) q h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem many_factors {n : ℕ} (hn : 1<n) (sq : Squarefree n) (odd : Odd n) (hc : Cond n)
    (atleast : 5 ≤ n.primeFactors.card) (h3 : 3 ∣ n) : 10001 ≤ n.primeFactors.card := by
  by_contra! small
  have mem3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,by omega⟩
  have h2 : 2 ∣ n-1 := by obtain ⟨k,hk⟩ := odd; omega
  have cls := (residues hn odd h3 hc).2
  let U := n.primeFactors.erase 3
  let A := U.filter fun p => p-1 ∣ n-1
  let B := U.filter fun p => ¬p-1 ∣ n-1
  have cardU : U.card = n.primeFactors.card-1 := card_erase_of_mem mem3
  have Ac : A.card ≤ U.card := card_filter_le _ _
  have Bc : B.card ≤ U.card := card_filter_le _ _
  have Ubig : 3*11^U.card ≤ n := by
    have u (p : ℕ) (hp : p ∈ U) : 11 ≤ p := by
      obtain ⟨ne,hm⟩ := mem_erase.mp hp
      have := cls p hm ne
      have pos := (Nat.prime_of_mem_primeFactors hm).two_le
      by_cases h : p-1 ∣ n-1
      · have := this.1 h; omega
      · have := this.2 h; omega
    calc
      3*11^U.card = 3*∏ _ ∈ U, (11:ℕ) := by simp
      _ ≤ 3*∏ p ∈ U,p := Nat.mul_le_mul_left 3 (Finset.prod_le_prod' u)
      _ = n := (Finset.mul_prod_erase _ _ mem3).trans (Nat.prod_primeFactors_of_squarefree sq)
  have nmin : 43923 ≤ n := by
    have h4 : 4≤U.card := by omega
    have e := Nat.pow_le_pow_right (by decide : 0<11) h4
    norm_num at e
    omega
  have Ap (p : ℕ) (hp : p ∈ A) : p.Prime ∧ p%12=11 ∧ p ∣ n := by
    obtain ⟨hu,h⟩ := mem_filter.mp hp
    obtain ⟨ne,hm⟩ := mem_erase.mp hu
    exact ⟨Nat.prime_of_mem_primeFactors hm,(cls p hm ne).1 h,Nat.dvd_of_mem_primeFactors hm⟩
  have Bp (p : ℕ) (hp : p ∈ B) : p.Prime ∧ p%12=1 ∧ p ∣ n := by
    obtain ⟨hu,h⟩ := mem_filter.mp hp
    obtain ⟨ne,hm⟩ := mem_erase.mp hu
    exact ⟨Nat.prime_of_mem_primeFactors hm,(cls p hm ne).2 h,Nat.dvd_of_mem_primeFactors hm⟩
  let av := ∑ p ∈ A,n/p
  let bv := ∑ p ∈ B,n/p
  let total : ℤ := ∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)
  have split : total = (n/3:ℕ) + (av:ℤ) - (bv:ℤ) := by
    dsimp only [total,av,bv]
    rw [← Finset.add_sum_erase _ _ mem3]
    simp only [sign,show 3-1=2 by decide,if_pos h2,one_mul,Nat.cast_sum]
    rw [add_sub_assoc]
    congr 1
    dsimp only [A,B,U]
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    exact sum_congr rfl (fun p _ => by split_ifs <;> ring)
  have dv : (n:ℤ) ∣ total-1 := integral sq hc
  have cannot : ∀ p ∈ B, ∀ q ∈ B, ¬p ∣ q+1 := by
    intro p hp q hq hd
    have prime := (Bp p hp).1
    have dn := (Bp p hp).2.2
    have qn := (mem_erase.mp (mem_filter.mp hq).1).2
    have nq := (mem_filter.mp hq).2
    have dn' : p ∣ n-1 := hd.trans (((hc q qn).resolve_left (fun x => nq x.1)).1)
    have one := Nat.dvd_sub dn dn'
    rw [show n-(n-1)=1 by omega] at one
    exact prime.not_dvd_one one
  have loss := forest_loss B cannot exclusions exclusions_ok
  rw [missed_weight] at loss
  have Aup := upper_cofactors A Ap ∅ (empty_subset _) 0 (by simp)
  have Bup := upper_cofactors B Bp _ vertices_small _ loss
  rw [mass_11_30000] at Aup
  rw [mass_1_30000] at Bup
  have cardBound : U.card ≤9999 := by omega
  have acap : A.card*100000+15466702042 ≤ 16466602042 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Ac.trans cardBound)) _
  have bcap : B.card*100000+10982053666 ≤ 11981953666 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Bc.trans cardBound)) _
  have au : 36000000000*av ≤ n*16466602042 := Aup.trans (Nat.mul_le_mul_left n acap)
  have bu : 36000000000*bv ≤ n*11981953666 := Bup.trans (Nat.mul_le_mul_left n bcap)
  have third : n/3*3=n := Nat.div_mul_cancel h3
  have low : bv+1<n/3 := by omega
  have hi : av+n/3 < n := by omega
  have positive : 0 < total-1 := by omega
  have upper : total-1 < n := by omega
  exact (not_le_of_gt upper) (Int.le_of_dvd positive dv)

private def smallExcess (p : ℕ) := if 5≤p ∧ p<109 ∧ Nat.Prime p then 10900000/p+1-100000 else 0

private theorem small_identity {n : ℕ} (_hn : 1<n) (sq : Squarefree n) (odd : Odd n) (hc : Cond n)
    (h3 : ¬3 ∣ n) (least : 5 ≤ n.primeFactors.card) (small : n.primeFactors.card ≤ 26) :
    (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = 1 := by
  have five (p : ℕ) (hm : p ∈ n.primeFactors) : 5 ≤ p := by
    have prime := Nat.prime_of_mem_primeFactors hm
    have h2 : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hm))
    have ht : p≠3 := by rintro rfl; exact h3 (Nat.dvd_of_mem_primeFactors hm)
    have p2 := prime.two_le
    have ne4 : p≠4 := fun h4 => (by decide : ¬Nat.Prime 4) (h4 ▸ prime)
    omega
  have nmin : 3125 ≤ n := by
    have pre := Finset.prod_le_prod' five
    simp only [prod_const,Nat.prod_primeFactors_of_squarefree sq] at pre
    exact (Nat.pow_le_pow_right (by decide : 0<5) least).trans pre
  have total : ∑ p ∈ range 109, smallExcess p = 8283004 := by decide +kernel
  have bound := cofactor_estimate (n:=n) (D:=10900000) (C:=100000) (T:=109) n.primeFactors smallExcess
    (fun _ hp => Nat.dvd_of_mem_primeFactors hp) (fun p hm => by
      have pr := Nat.prime_of_mem_primeFactors hm
      by_cases lt : p<109
      · simp only [smallExcess,five p hm,lt,pr,and_self,if_true]
        exact rounded_bound pr.pos ((Nat.le_div_iff_mul_le pr.pos).mpr (by omega))
      · simp [smallExcess,lt]; omega) (fun p h => by simp [smallExcess,h])
  rw [total] at bound
  have cap : n.primeFactors.card*100000+8283004 ≤ 10883004 := Nat.add_le_add_right (Nat.mul_le_mul_right _ small) _
  have absb := bound.trans (Nat.mul_le_mul_left n cap)
  let a := ∑ p ∈ n.primeFactors,n/p
  have ab : a+1<n := by dsimp [a]; omega
  let z := ∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)
  have upper : z≤(a:ℤ) := by
    dsimp only [z,a]
    rw [Nat.cast_sum]
    exact sum_le_sum (fun p _ => by
      have hpos : 0 ≤ ((n/p:ℕ):ℤ) := Int.natCast_nonneg _
      unfold sign; split_ifs <;> simp only [one_mul,neg_one_mul] <;> omega)
  have lower : -(a:ℤ)≤z := by
    dsimp only [z,a]
    rw [Nat.cast_sum,← sum_neg_distrib]
    exact sum_le_sum (fun p _ => by
      have hpos : 0 ≤ ((n/p:ℕ):ℤ) := Int.natCast_nonneg _
      unfold sign; split_ifs <;> simp only [one_mul,neg_one_mul] <;> omega)
  have dv : (n:ℤ) ∣ z-1 := integral sq hc
  rcases lt_trichotomy z 1 with h|h|h
  · have ne : (n:ℤ) ∣ -(z-1) := dvd_neg.mpr dv
    have bad := Int.le_of_dvd (by omega : 0 < -(z-1)) ne
    omega
  · exact h
  · have bad := Int.le_of_dvd (by omega : 0 < z-1) dv
    omega

private theorem odd_count {n : ℕ} (odd : Odd n)
    (hz : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = 1) : Odd n.primeFactors.card := by
  have term (p : ℕ) (hm : p ∈ n.primeFactors) : Int.ModEq 2 (sign n p*(n/p:ℕ)) 1 := by
    have h : Odd (n/p*p) := (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hm)).symm ▸ odd
    obtain ⟨t,ht⟩ := (Nat.odd_mul.mp h).1
    unfold Int.ModEq sign
    rw [ht]
    push_cast
    split_ifs <;> omega
  have tot := Int.ModEq.sum term
  rw [hz] at tot
  simp only [sum_const,nsmul_eq_mul,mul_one] at tot
  change (1:ℤ)%2 = (n.primeFactors.card:ℤ)%2 at tot
  exact Nat.odd_iff.mpr (by omega)

/-- Candidates coprime to three obey an exact cofactor identity up to 26 prime factors. -/
def H1 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    ¬ 3 ∣ n →
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, (if p-1 ∣ n-1 then (1:ℤ) else -1) * (n/p:ℕ))-1 →
    (n.primeFactors.card ≤ 26 → (∑ p ∈ n.primeFactors, (if p-1 ∣ n-1 then (1:ℤ) else -1) * (n/p:ℕ)) = 1 ∧ Odd n.primeFactors.card) → False

/-- Candidates divisible by three have at least 10001 prime factors in restricted residue classes. -/
def H2 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    3 ∣ n →
    10001 ≤ n.primeFactors.card → n%4=3 →
    (∀ p ∈ n.primeFactors, p ≠ 3 → (p-1 ∣ n-1 → p%12=11) ∧ (¬p-1 ∣ n-1 → p%12=1)) →
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, (if p-1 ∣ n-1 then (1:ℤ) else -1) * (n/p:ℕ))-1 → False


theorem main : H1 → H2 → OMA.R_mse_2615963_R3.H2 := by
  intro h1 h2 n hn np sq odd least hc
  have intgr := integral sq hc
  by_cases h3 : 3 ∣ n
  · obtain ⟨mod4,cl⟩ := residues hn odd h3 hc
    exact h2 n hn np sq odd least hc h3 (many_factors hn sq odd hc least h3) mod4 cl intgr
  · apply h1 n hn np sq odd least hc h3 intgr
    intro sm
    have h := small_identity hn sq odd hc h3 least sm
    exact ⟨h,odd_count odd h⟩

end OMA.R_mse_2615963_R3_H2_R1

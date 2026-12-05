import OMAStatements.S_oeis_a356756

/-!
# Reduction of OEIS A356756 to sparse prime and composite parameters

Credit: @DanielZagaynov. Marco Ripà introduced A356756 and reported that all
parameters below 20000 had been searched. The accepted formal statement is
from upstream PR #29397 by @unserus. OEIS: https://oeis.org/A356756

The congruence tests use only greatest common divisors. Congruence survivors
have natural density zero. After a certified finite prefix, new terms must be
among the prime survivors in H1 or among the factored composite survivors in
H2. Both exclusions remain open.
-/

namespace A356756
open Finset Filter OMA.S_oeis_a356756

/-- Each qualifying parameter passes a finite family of congruence tests.
The set that passes has natural density zero. -/
theorem sieve_certificate :
    (∀ m ∈ a356756Set, (fun m : ℕ => ∀ W ∈ Finset.Icc 1 m, 2*W^2 ≤ m → W ≤ 2*((Finset.range W).filter fun x => (x^2+x+m%W).Coprime W).card) m) ∧
    Tendsto (fun n : ℕ => (((range n).filter (fun m : ℕ => ∀ W ∈ Finset.Icc 1 m, 2*W^2 ≤ m → W ≤ 2*((Finset.range W).filter fun x => (x^2+x+m%W).Coprime W).card)).card : ℝ)/n) atTop (nhds 0) := by
  let row (W a : ℕ) := ((range W).filter fun x => (x^2+x+a).Coprime W).card
  let passes (m : ℕ) : Prop := ∀ W ∈ Icc 1 m, 2*W^2 ≤ m → W ≤ 2*row W (m%W)
  let dec (m : ℕ) : Decidable (passes m) := by dsimp [passes]; infer_instance


  have tendsto_zero_of_sparse (f : ℕ → ℕ)
      (h : ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, K * f n ≤ n) :
      Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have posK : 0 < (K : ℝ) := (one_div_pos.mpr hε).trans hK
    have invK : 1 / (K : ℝ) < ε := by
      apply (div_lt_iff₀ posK).mpr
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hK
    obtain ⟨N, hN⟩ := h K
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have posn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have disc : K * f n ≤ n := hN n ((le_max_left N 1).trans hn)
    have scaled : (f n : ℝ) / n ≤ 1 / (K : ℝ) := by
      apply (div_le_div_iff₀ posn posK).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast disc
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact scaled.trans_lt invK

  have column_count (W t : ℕ) :
      ((range W).filter fun a => (t+a).Coprime W).card = W.totient := by
    rw [←Nat.filter_coprime_Ico_eq_totient W t]
    refine card_bij (fun a _ => t+a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, hcop⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp ha) t⟩, hcop.symm⟩
    · intro a _ a' _ eq
      omega
    · intro b hb
      obtain ⟨hin,hcop⟩ := mem_filter.mp hb
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hin
      have eq : t+(b-t)=b := by omega
      refine ⟨b-t,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,eq⟩
      rw [eq]
      exact hcop.symm
  have row_count (W : ℕ) (hW : 0<W) :
      ((range W).filter fun a => W ≤ 2*row W a).card ≤ 2*W.totient := by
    have total : ∑ a ∈ range W, row W a = W*W.totient := by
      calc
        _ = ∑ a ∈ range W, ∑ x ∈ range W, if (x^2+x+a).Coprime W then 1 else 0 := by
          simp only [row,card_eq_sum_ones,sum_filter]
        _ = ∑ x ∈ range W, ∑ a ∈ range W, if (x^2+x+a).Coprime W then 1 else 0 := sum_comm
        _ = ∑ _x ∈ range W, W.totient := by
          apply sum_congr rfl
          intro x _
          simpa only [card_eq_sum_ones,sum_filter] using column_count W (x^2+x)
        _ = _ := by simp
    let good := (range W).filter fun a => W ≤ 2*row W a
    have bound : good.card*W ≤ 2*(W*W.totient) := by
      calc
        _ = ∑ _a ∈ good, W := by simp
        _ ≤ ∑ a ∈ good, 2*row W a := sum_le_sum (fun _ ha => (mem_filter.mp ha).2)
        _ ≤ ∑ a ∈ range W, 2*row W a :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = _ := by rw [←mul_sum,total]
    exact Nat.le_of_mul_le_mul_right (show good.card*W ≤ (2*W.totient)*W by nlinarith only [bound]) hW

  have totient_mul_upper : ∀ j t : ℕ, (j*t).totient ≤ j*t.totient := by
    apply induction_on_primes
    · simp
    · simp
    · intro p j hp ih t
      rw [mul_assoc,mul_assoc]
      by_cases divides : p ∣ j*t
      · rw [Nat.totient_mul_of_prime_of_dvd hp divides]
        exact Nat.mul_le_mul_left _ (ih t)
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp divides]
        exact Nat.mul_le_mul (Nat.sub_le _ _) (ih t)
  have totient_sparse (K : ℕ) : ∃ W : ℕ, 0<W ∧ K * Nat.totient W ≤ W := by
    have high := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop (K:ℝ))
    obtain ⟨N,hN⟩ := eventually_atTop.mp high
    have hreal : (K:ℝ) ≤ (harmonic N : ℚ) :=
      (hN (N+1) (Nat.le_succ _)).trans (log_add_one_le_harmonic N)
    have hk : (K:ℚ) ≤ harmonic N := by exact_mod_cast hreal
    let W := N.factorial
    have positive : 0<W := Nat.factorial_pos _
    have incl : Icc 1 N ⊆ W.divisors := by
      intro j hj
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2,positive.ne'⟩
    refine ⟨W,positive,?_⟩
    suffices goal : (K:ℚ)*(W.totient:ℚ) ≤ (W:ℚ) by exact_mod_cast goal
    calc
      _ ≤ harmonic N*(W.totient:ℚ) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = ∑ j∈Icc 1 N, (W.totient:ℚ)/(j:ℚ) := by
        rw [harmonic_eq_sum_Icc,Finset.sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ j∈Icc 1 N, ((W/j).totient:ℚ) := by
        apply sum_le_sum
        intro j hj
        have div := (Nat.mem_divisors.mp (incl hj)).1
        have h := totient_mul_upper j (W/j)
        rw [Nat.mul_div_cancel' div] at h
        apply (div_le_iff₀ (by exact_mod_cast (mem_Icc.mp hj).1 : 0<(j:ℚ))).mpr
        rw [mul_comm]
        exact_mod_cast h
      _ ≤ ∑ j∈W.divisors, ((W/j).totient:ℚ) :=
        sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
      _ = W := by
        norm_cast
        rw [Nat.sum_div_divisors, Nat.sum_totient]

  have count_residues {m W : ℕ} (s R : Finset ℕ)
      (hs : ∀ x ∈ s, x ≤ m ∧ x%W ∈ R) : s.card ≤ (m/W+1)*R.card := by
    let f := fun x : ℕ => (x/W,x%W)
    have b : s.card ≤ (range (m/W+1) ×ˢ R).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have h := hs x hx
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.1)),h.2⟩
      · intro x hx y hy e
        have hq : x/W=y/W := congrArg Prod.fst e
        have hr : x%W=y%W := congrArg Prod.snd e
        simpa only [hq,hr,Nat.mod_add_div] using (Nat.mod_add_div x W).symm
    simpa only [card_product,card_range] using b
  have candidate_passes {m : ℕ} (hm : m ∈ a356756Set) : passes m := by
    obtain ⟨hmpos,hmany⟩ := hm
    intro W hW hcut
    obtain ⟨hWpos,hWm⟩ := mem_Icc.mp hW
    let R := (range W).filter fun x => (x^2+x+m%W).Coprime W
    have b : primeCount m ≤ (m/W+1)*R.card := by
      apply count_residues
      intro x hx
      obtain ⟨hx, hp⟩ := mem_filter.mp hx
      obtain ⟨hxpos,hxm⟩ := mem_Icc.mp hx
      have hlt : W < x^2+x+m := by omega
      have hc : (x^2+x+m).Coprime W :=
        hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hWpos hd))
      refine ⟨hxm,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hWpos),?_⟩⟩
      have ex := Nat.mod_modEq x W
      have e : ((x%W)^2 + x%W + m%W) % W = (x^2+x+m)%W :=
        ((ex.pow 2).add ex).add (Nat.mod_modEq m W)
      change Nat.gcd ((x%W)^2+x%W+m%W) W = 1
      rwa [Nat.gcd_comm, Nat.gcd_rec, e, ← Nat.gcd_rec, Nat.gcd_comm]
    change W ≤ 2*R.card
    by_contra! fail
    have strict : 2*R.card+1 ≤ W := fail
    have quotient : 2*W ≤ m/W := (Nat.le_div_iff_mul_le hWpos).mpr (by nlinarith)
    have base := Nat.div_mul_le_self m W
    have left := Nat.mul_le_mul_left (m/W+1) strict
    have right : (m/W+1)*(2*R.card) < m := by
      rw [Nat.mul_add, Nat.mul_one] at left
      rw [show (m/W+1)*W = (m/W)*W+W by ring] at left
      omega
    nlinarith

  have sieve_sparse (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, K*((range n).filter passes).card ≤ n := by
    obtain ⟨W,hW,ht⟩ := totient_sparse (4*K)
    let A := 2*W^2
    let R := (range W).filter fun a => W ≤ 2*row W a
    have hR : R.card ≤ 2*W.totient := row_count W hW
    refine ⟨W + 2*K*A,?_⟩
    intro n hn
    let large := ((range n).filter passes).filter fun m => A ≤ m
    have hit (m : ℕ) (hm : m ∈ large) : m ≤ n ∧ m%W ∈ R := by
      obtain ⟨hpass,hA⟩ := mem_filter.mp hm
      obtain ⟨hm,hp⟩ := mem_filter.mp hpass
      have hwA : W ≤ A := by dsimp [A]; nlinarith [Nat.mul_le_mul_left W hW]
      exact ⟨(mem_range.mp hm).le,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hW),
          hp W (mem_Icc.mpr ⟨hW,hwA.trans hA⟩) hA⟩⟩
    have b := (count_residues large R hit).trans (Nat.mul_le_mul_left (n/W+1) hR)
    have incl : (range n).filter passes ⊆ range A ∪ large := by
      intro m hm
      by_cases h : m<A
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨hm,by omega⟩)
    have hc := (card_le_card incl).trans (card_union_le _ _)
    rw [card_range] at hc
    have bl : 2*K*large.card ≤ n+W := calc
      _ ≤ (2*K)*((n/W+1)*(2*W.totient)) := Nat.mul_le_mul_left _ b
      _ = ((4*K)*W.totient)*(n/W+1) := by ring
      _ ≤ W*(n/W+1) := Nat.mul_le_mul_right _ ht
      _ = (n/W)*W + W := by ring
      _ ≤ n+W := Nat.add_le_add_right (Nat.div_mul_le_self n W) W
    have bound := Nat.mul_le_mul_left (2*K) hc
    rw [Nat.mul_add] at bound
    simp only [Nat.mul_assoc] at bound bl hn
    omega
  have sieve_density : Tendsto (fun n : ℕ => (((range n).filter passes).card : ℝ)/n)
      atTop (nhds 0) := tendsto_zero_of_sparse _ sieve_sparse

  exact ⟨fun m hm => candidate_passes hm, sieve_density⟩

end A356756

-- Verify the previously reported prefix by reducing each quadratic primality
-- test to a small-prime test or a gcd with the primorial of 383.
namespace A356756
open Finset OMA.S_oeis_a356756

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixPrimorial_eq : 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 = primorial 383 := by decide +kernel

private theorem prefixPrime_iff {v : ℕ} (small : v ≤ 142883) : (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) v = true ↔ v.Prime := by
  by_cases hv : v ≤ 383
  · simp [hv]
  simp only [if_neg hv,beq_iff_eq]
  change v.Coprime 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 ↔ v.Prime
  rw [prefixPrimorial_eq]
  constructor
  · intro h
    by_contra bad
    have hpr := Nat.minFac_prime (show v ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0<v by omega) bad
    have bound : v.minFac ≤ 383 := by nlinarith only [hsq,small]
    have div := Nat.dvd_gcd (Nat.minFac_dvd _) (hpr.dvd_primorial_iff.mpr bound)
    rw [show v.gcd (primorial 383)=1 from h] at div
    exact hpr.ne_one (Nat.dvd_one.mp div)
  · intro h
    exact h.coprime_iff_not_dvd.mpr (fun dv => hv (h.dvd_primorial_iff.mp dv))

private theorem prefixCount_eq (m k : ℕ) (hm : m ≤ 377) (hk : k ≤ 377) :
    (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m k = ((Icc 1 k).filter fun x => (x^2+x+m).Prime).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ins : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by ext a; simp; omega
    have small : (k+1)^2+(k+1)+m ≤ 142883 := by
      have hk' : (k+1)^2 ≤ 377^2 := Nat.pow_le_pow_left hk _
      omega
    have no : k+1 ∉ Icc 1 k := by simp
    change (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m k + (if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0) = _
    rw [ih (by omega),ins]
    by_cases hp : ((k+1)^2+(k+1)+m).Prime
    · have hp' := (prefixPrime_iff small).mpr hp
      rw [hp']
      simp [hp,Finset.filter_insert,no]
    · have hp' : (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) = false := by
        cases h : (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) with
        | false => rfl
        | true => exact (hp ((prefixPrime_iff small).mp h)).elim
      rw [hp']
      simp [hp,Finset.filter_insert]


private theorem prefixAssembly (good : ∀ b < 24, (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) b = true) :
    ((range 378).filter fun m => 1 ≤ m ∧ m ≤ 2*primeCount m) =
      ({1,5,11,17,41,47,59,67,101,107,161,221,227,347,377} : Finset ℕ) := by
  ext m
  by_cases hm : m < 378
  · have hi : m%16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have ck' := List.all_eq_true.mp (good (m/16) (by omega)) (m%16) hi
    have eq : 16*(m/16)+m%16=m := by omega
    have same : decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) = ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m := by
      simpa [eq,Nat.not_le.mpr hm] using ck'
    have count := prefixCount_eq m m (by omega) (by omega)
    change (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m = primeCount m at count
    rw [count] at same
    have h := congrArg (fun v : Bool => v=true) same
    simpa [hm] using (Iff.of_eq h)
  · simp [hm]
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock0 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock1 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock2 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock3 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock4 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock5 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock6 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock7 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock8 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock9 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock10 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock11 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock12 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock13 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock14 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock15 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock16 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock17 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock18 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock19 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock20 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock21 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock22 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prefixBlock23 : (fun b : ℕ => (List.range 16).all fun i => 378 ≤ 16*b+i || (fun m : ℕ => decide (1 ≤ m ∧ m ≤ 2 * (fun m : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun (k a : ℕ) => a + if (fun v : ℕ => if v ≤ 383 then decide v.Prime else v.gcd 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579194844130 == 1) ((k+1)^2+(k+1)+m) then 1 else 0)) m m) == ([1,5,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ).contains m) (16*b+i)) 23 = true := by decide +kernel

theorem prefix_checked :
    ((range 378).filter fun m => 1 ≤ m ∧ m ≤ 2*primeCount m) =
      ({1,5,11,17,41,47,59,67,101,107,161,221,227,347,377} : Finset ℕ) := by
  apply prefixAssembly
  intro b hb
  interval_cases b
  · exact prefixBlock0
  · exact prefixBlock1
  · exact prefixBlock2
  · exact prefixBlock3
  · exact prefixBlock4
  · exact prefixBlock5
  · exact prefixBlock6
  · exact prefixBlock7
  · exact prefixBlock8
  · exact prefixBlock9
  · exact prefixBlock10
  · exact prefixBlock11
  · exact prefixBlock12
  · exact prefixBlock13
  · exact prefixBlock14
  · exact prefixBlock15
  · exact prefixBlock16
  · exact prefixBlock17
  · exact prefixBlock18
  · exact prefixBlock19
  · exact prefixBlock20
  · exact prefixBlock21
  · exact prefixBlock22
  · exact prefixBlock23

end A356756

-- The companion sequence A356751 is also due to Marco Ripà.
namespace A356756
open Finset OMA.S_oeis_a356756

/-- Translating by one replaces the final composite value by the initial
value m. This compares the prime counts in A356751 and A356756. -/
theorem translate_count {m : ℕ} (hm : 1 < m) :
    ((Icc 1 m).filter fun x => (x^2-x+m).Prime).card =
      primeCount m + (if m.Prime then 1 else 0) := by
  have last : ¬(m^2+m+m).Prime := by
    rw [show m^2+m+m = m*(m+2) by ring]
    exact Nat.not_prime_mul (by omega) (by omega)
  have shift (x : ℕ) : (x+1)^2-(x+1)+m = x^2+x+m := by
    rw [show (x+1)^2 = (x^2+x)+(x+1) by ring,Nat.add_sub_cancel]
  have bij : primeCount m = ((Icc 2 m).filter fun x => (x^2-x+m).Prime).card := by
    apply card_bij (fun x _ => x+1)
    · intro x hx
      obtain ⟨hx,pp⟩ := mem_filter.mp hx
      obtain ⟨low,high⟩ := mem_Icc.mp hx
      have neq : x≠m := fun e => last (e ▸ pp)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, (shift x) ▸ pp⟩
    · intro x _ y _ e
      omega
    · intro y hy
      obtain ⟨hy,pp⟩ := mem_filter.mp hy
      obtain ⟨low,high⟩ := mem_Icc.mp hy
      have eq : (y-1)+1 = y := by omega
      refine ⟨y-1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,eq⟩
      rwa [← shift,eq]
  have split : Icc 1 m = insert 1 (Icc 2 m) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  have absent : 1 ∉ ((Icc 2 m).filter fun x => (x^2-x+m).Prime) := by simp
  rw [split,filter_insert,bij]
  by_cases h : m.Prime <;> simp [h,absent]

end A356756

namespace OMA.R_oeis_a356756_R1

open OMA.S_oeis_a356756

/-- Exclude prime parameters above the recorded list that survive the congruence tests. -/
def H1 : Prop := ∀ m : ℕ, 377 < m → m.Prime →
    (∀ W ∈ Finset.Icc 1 m, 2*W^2 ≤ m →
      W ≤ 2*((Finset.range W).filter fun x => (x^2+x+m%W).Coprime W).card) → 2*primeCount m < m

/-- For composite survivors, rule out the strict majority in the shifted
quadratic of the sister sequence A356751. A prime factor p and its cofactor
are both at least five. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 5 ≤ p → p ≤ k → 377 < p*k →
    (∀ W ∈ Finset.Icc 1 (p*k), 2*W^2 ≤ (p*k) →
      W ≤ 2*((Finset.range W).filter fun x => (x^2+x+(p*k)%W).Coprime W).card) →
    2*((Finset.Icc 1 (p*k)).filter fun x => (x^2-x+p*k).Prime).card ≤ p*k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356756.main := by
  intro h1 h2
  ext m
  let listed := ({1,5,11,17,41,47,59,67,101,107,161,221,227,347,377} : Finset ℕ)
  have listed_iff : m ∈ listed ↔ m ∈ ({1,5,11,17,41,47,59,67,101,107,161,221,227,347,377} : Set ℕ) := by simp [listed]
  rw [←listed_iff]
  by_cases small : m < 378
  · have h := Finset.ext_iff.mp A356756.prefix_checked m
    change (m ∈ ((Finset.range 378).filter fun k => 1 ≤ k ∧ k ≤ 2*primeCount k) ↔ m ∈ listed) at h
    simpa only [Finset.mem_filter,Finset.mem_range,small,true_and, a356756Set, Set.mem_ofPred_eq] using h
  · have unlisted : m ∉ listed := by
      simp only [listed, Finset.mem_insert, Finset.mem_singleton]
      omega
    refine ⟨?_,fun h => (unlisted h).elim⟩
    intro hm
    have passes := A356756.sieve_certificate.1 m hm
    have many : m ≤ 2*primeCount m := hm.2
    have large : 377 < m := by omega
    rcases Classical.em m.Prime with prime | comp
    · exact (Nat.not_lt_of_ge many (h1 m large prime passes)).elim
    · have no2 : ¬2 ∣ m := by
        intro hd
        have h := passes 2 (Finset.mem_Icc.mpr ⟨by decide,by omega⟩) (by omega)
        rw [Nat.mod_eq_zero_of_dvd hd] at h
        exact (by decide : ¬(2 ≤ 2*((Finset.range 2).filter fun x => (x^2+x+0).Coprime 2).card)) h
      have no3 : ¬3 ∣ m := by
        intro hd
        have h := passes 3 (Finset.mem_Icc.mpr ⟨by decide,by omega⟩) (by omega)
        rw [Nat.mod_eq_zero_of_dvd hd] at h
        exact (by decide : ¬(3 ≤ 2*((Finset.range 3).filter fun x => (x^2+x+0).Coprime 3).card)) h
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hd : p ∣ m := Nat.minFac_dvd m
      have lower : 5 ≤ p := by
        have alt : p=2 ∨ p=3 ∨ p=4 ∨ 5≤p := by have := hp.two_le; omega
        rcases alt with e|e|e|e
        · exact (no2 (e ▸ hd)).elim
        · exact (no3 (e ▸ hd)).elim
        · exact ((by decide : ¬Nat.Prime 4) (e ▸ hp)).elim
        · exact e
      have e : p*(m/p)=m := Nat.mul_div_cancel' hd
      have cut := h2 p (m/p) hp lower (Nat.minFac_le_div (by omega) comp)
      rw [e] at cut
      have upper := cut large passes
      have valid_m : 1 < m := by omega
      rw [A356756.translate_count valid_m, if_neg comp, Nat.add_zero] at upper
      exact (no2 ⟨_,Nat.le_antisymm many upper⟩).elim

end OMA.R_oeis_a356756_R1

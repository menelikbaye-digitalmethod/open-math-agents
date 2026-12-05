import OMAReductions.R_Erdos420_erdos_420_variants_pow_four_ninths_R1_H2_R2_H1_R1
import Mathlib

/-! Formal proof components for the four-ninths factorial window. -/

-- Source module BlockReduction
-- Source module FactorialSelbergWeights
section

/-! Selberg weights for the divisor density 1/d on the squarefree integers
up to an integer level. The normalization is at least the harmonic sum.
The signed weights are bounded by one and their main term is exactly the
reciprocal normalizer. This supplies the main term of the short-interval
sieve in Erdős, Graham, Ivić and Pomerance (1996), equations (14)–(17). -/
noncomputable section
open Finset UniqueFactorizationMonoid

namespace FactorialSieve

def level (z : ℕ) : Finset ℕ := (Icc 1 z).filter Squarefree

def normalizer (z : ℕ) : ℝ := ∑ d ∈ level z, ((d.totient : ℝ)⁻¹)

private lemma equal_totient_ratios {a b : ℕ} (h : a.primeFactors = b.primeFactors) :
    a.totient * b = b.totient * a := by
  have ha := Nat.totient_eq_mul_prod_factors a
  have hb := Nat.totient_eq_mul_prod_factors b
  rw [h] at ha
  exact_mod_cast (show (a.totient : ℚ)*b = (b.totient : ℚ)*a by rw [ha,hb]; ring)

private lemma radical_fiber (z q : ℕ) (hq : 0 < q) :
    (∑ n ∈ (Icc 1 z).filter (fun n : ℕ => radical n = q), (n : ℝ)⁻¹) ≤
    (q.totient : ℝ)⁻¹ := by
  let S := (Icc 1 z).filter (fun n : ℕ => radical n = q)
  let M := q ^ z
  let t (n : ℕ) := (M/n)*q
  have hM : 0 < M := pow_pos hq _
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have info (n : ℕ) (hn : n ∈ S) :
      0 < n ∧ 0 < t n ∧ t n * n = M*q ∧ t n ∣ M ∧ (t n).totient*n = M*q.totient := by
    obtain ⟨hi,hr⟩ := mem_filter.mp hn
    obtain ⟨hpos,hle⟩ := mem_Icc.mp hi
    have hqdiv : q ∣ n := hr ▸ radical_dvd_self
    have hd : n ∣ M := by
      have hd1 := Nat.dvd_radical_pow_self (show n ≠ 0 by omega)
      rw [hr] at hd1
      exact hd1.trans (pow_dvd_pow q hle)
    have hm := Nat.div_mul_cancel hd
    have hqk := Nat.div_mul_cancel hqdiv
    have heq : t n*n=M*q := by dsimp [t]; rw [mul_right_comm, hm]
    have ht : 0 < t n := by
      by_contra! hbad
      have hh : t n = 0 := by omega
      rw [hh, zero_mul] at heq
      exact (Nat.ne_of_gt (Nat.mul_pos hM hq)) heq.symm
    have hdM : t n ∣ M := by
      refine ⟨n/q, ?_⟩
      dsimp [t]
      rw [mul_assoc, mul_comm q (n/q), hqk, hm]
    have factors : (t n).primeFactors = q.primeFactors := by
      apply Subset.antisymm
      · exact (Nat.primeFactors_mono hdM hM.ne').trans (by
          by_cases hz : z = 0
          · omega
          · simp [M, Nat.primeFactors_pow _ hz])
      · exact Nat.primeFactors_mono (dvd_mul_left q _) ht.ne'
    have ratio := equal_totient_ratios factors
    have cross : (t n).totient*n*q = M*q.totient*q := by
      calc (t n).totient*n*q = ((t n).totient*q)*n := by ring
           _ = q.totient*(t n*n) := by rw [ratio]; ring
           _ = M*q.totient*q := by rw [heq]; ring
    exact ⟨hpos,ht,heq,hdM,Nat.eq_of_mul_eq_mul_right hq cross⟩
  have inj : Set.InjOn t S := by
    intro a ha b hb e
    obtain ⟨_,ht,hab,_,_⟩ := info a ha
    obtain ⟨_,_,hbb,_,_⟩ := info b hb
    rw [← e] at hbb
    exact Nat.eq_of_mul_eq_mul_left ht (hab.trans hbb.symm)
  have small : S.image t ⊆ M.divisors := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨(info n hn).2.2.2.1,hM.ne'⟩
  have cnt : (∑ n ∈ S, (t n).totient) ≤ M := by
    rw [← Nat.sum_totient M, ← Finset.sum_image (f := Nat.totient) inj]
    exact sum_le_sum_of_subset_of_nonneg small (by intros; omega)
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  change (∑ n ∈ S, (n : ℝ)⁻¹) ≤ _
  calc
    _ = ∑ n ∈ S, ((t n).totient : ℝ)/(M*q.totient) := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hp,_,_,_,hh⟩ := info n hn
      have hpR : (0:ℝ) < n := by exact_mod_cast hp
      have hhR : ((t n).totient : ℝ)*n=(M:ℝ)*q.totient := by exact_mod_cast hh
      field_simp
      linarith
    _ = ((∑ n ∈ S, (t n).totient : ℕ):ℝ)/(M*q.totient) := by simp [sum_div]
    _ ≤ (M:ℝ)/(M*q.totient) := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
    _ = _ := by field_simp

theorem harmonic_le_normalizer (z : ℕ) : (harmonic z : ℝ) ≤ normalizer z := by
  have maps (n : ℕ) (hn : n ∈ Icc 1 z) : radical n ∈ level z := by
    obtain ⟨hp,hle⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.radical_pos _,
      (Nat.radical_le_self_iff.mpr (by omega)).trans hle⟩, squarefree_radical⟩
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun n : ℕ => (n:ℝ)⁻¹)]
  exact sum_le_sum (fun q hq => radical_fiber z q (mem_Icc.mp (mem_filter.mp hq).1).1)

theorem log_le_normalizer (z : ℕ) : Real.log ((z:ℝ)+1) ≤ normalizer z := by
  apply le_trans _ (harmonic_le_normalizer z)
  simpa using log_add_one_le_harmonic z


open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def alpha (z d : ℕ) : ℝ := (μ d : ℝ) * ∑ q ∈ level z, if d ∣ q then (q.totient : ℝ)⁻¹ else 0
def weight (z d : ℕ) : ℝ := d * alpha z d / normalizer z

lemma mem_level {z d : ℕ} : d ∈ level z ↔ (1 ≤ d ∧ d ≤ z) ∧ Squarefree d := by
  simp [level]

lemma down {z q d : ℕ} (hq : q ∈ level z) (hd : d ∣ q) : d ∈ level z := by
  obtain ⟨⟨hp,hle⟩,hs⟩ := mem_level.mp hq
  exact mem_level.mpr ⟨⟨Nat.pos_of_dvd_of_pos hd hp,(Nat.le_of_dvd hp hd).trans hle⟩,hs.squarefree_of_dvd hd⟩

private lemma mu_sum (m : ℕ) : (∑ k ∈ m.divisors, (μ k : ℝ)) = if m=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

private lemma mu_interval {z q l : ℕ} (hq : q ∈ level z) (hl : l ∈ level z) :
    (∑ d ∈ level z, if l ∣ d ∧ d ∣ q then (μ d : ℝ) else 0) =
      if q=l then (μ l : ℝ) else 0 := by
  have lp := (mem_level.mp hl).1.1
  have qp := (mem_level.mp hq).1.1
  have qsf := (mem_level.mp hq).2
  by_cases hd : l ∣ q
  · obtain ⟨m, rfl⟩ := hd
    have mp : 0 < m := Nat.pos_of_mul_pos_left qp
    have shift (k : ℕ) (hk : k ∈ m.divisors) : l*k ∈ level z :=
      down hq (Nat.mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk))
    rw [← sum_filter]
    have ev : (∑ d ∈ (level z).filter (fun d => l ∣ d ∧ d ∣ l*m), (μ d : ℝ)) =
        ∑ k ∈ m.divisors, (μ l : ℝ)*(μ k : ℝ) := by
      symm
      apply sum_bij (fun k _ => l*k)
      · intro k hk
        exact mem_filter.mpr ⟨shift k hk, dvd_mul_right _ _, Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hk)⟩
      · intro a _ b _ he
        exact Nat.eq_of_mul_eq_mul_left lp he
      · intro d h
        obtain ⟨_, ⟨k,rfl⟩, hk⟩ := mem_filter.mp h
        exact ⟨k,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left lp hk, mp.ne'⟩,rfl⟩
      · intro k hk
        have cop := Nat.coprime_of_squarefree_mul (mem_level.mp (shift k hk)).2
        exact_mod_cast (isMultiplicative_moebius.map_mul_of_coprime cop).symm
    rw [ev, ← mul_sum, mu_sum]
    by_cases hm : m=1
    · simp [hm]
    · have hne : l*m ≠ l := fun eq => hm (Nat.eq_of_mul_eq_mul_left lp (eq.trans (Nat.mul_one l).symm))
      simp [hm,hne]
  · have hne : q ≠ l := by rintro rfl; exact hd dvd_rfl
    rw [if_neg hne, sum_eq_zero]
    intro d _
    exact if_neg (fun h => hd (h.1.trans h.2))

/-- These are the diagonal coordinates of the unnormalized weights. -/
theorem transform {z l : ℕ} (hl : l ∈ level z) :
    (∑ d ∈ level z, if l ∣ d then alpha z d else 0) = (μ l : ℝ)*(l.totient : ℝ)⁻¹ := by
  calc
    _ = ∑ d ∈ level z, ∑ q ∈ level z, (if l ∣ d ∧ d ∣ q then (μ d : ℝ) else 0)*(q.totient : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro d _
      by_cases hd : l ∣ d
      · simp only [if_pos hd, alpha, mul_sum]
        apply sum_congr rfl
        intro q _
        by_cases hq : d ∣ q <;> simp [hd,hq]
      · simp [hd]
    _ = ∑ q ∈ level z, (if q=l then (μ l : ℝ) else 0)*(q.totient : ℝ)⁻¹ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      rw [← sum_mul, mu_interval hq hl]
    _ = _ := by simp [ite_mul, hl]

/-- Writing gcd(d,e) as a sum of totients diagonalizes the quadratic form. -/
theorem diagonal (z : ℕ) (a : ℕ → ℝ) :
    (∑ d ∈ level z, ∑ e ∈ level z, a d*a e*(d.gcd e : ℝ)) =
      ∑ l ∈ level z, (l.totient : ℝ)*(∑ d ∈ level z, if l ∣ d then a d else 0)^2 := by
  have expand {d e : ℕ} (hd : d ∈ level z) (he : e ∈ level z) :
      (d.gcd e : ℝ) = ∑ l ∈ level z, if l ∣ d ∧ l ∣ e then (l.totient : ℝ) else 0 := by
    rw [← sum_filter]
    have filt : (level z).filter (fun l => l ∣ d ∧ l ∣ e) = (d.gcd e).divisors := by
      ext l
      have gn : d.gcd e ≠ 0 := (Nat.gcd_pos_of_pos_left _ (mem_level.mp hd).1.1).ne'
      constructor
      · intro h
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr (mem_filter.mp h).2,gn⟩
      · intro h
        have both := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors h)
        exact mem_filter.mpr ⟨down hd both.1,both⟩
    rw [filt, ← Nat.cast_sum, Nat.sum_totient]
  calc
    _ = ∑ d ∈ level z, ∑ e ∈ level z, ∑ l ∈ level z,
      (l.totient : ℝ)*(if l ∣ d then a d else 0)*(if l ∣ e then a e else 0) := by
      apply sum_congr rfl; intro d hd
      apply sum_congr rfl; intro e he
      rw [expand hd he, mul_sum]
      apply sum_congr rfl; intro l _
      by_cases h₁ : l ∣ d <;> by_cases h₂ : l ∣ e <;> simp [h₁,h₂]
      ring
    _ = _ := by
      simp_rw [sq, mul_sum, sum_mul]
      rw [sum_comm]
      -- Move the l-sum to the outside before collecting each of the two copies.
      conv_lhs => congr; rfl; intro e; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl; intro l _
      rw [sum_comm]
      apply sum_congr rfl; intro d _
      rw [mul_sum]
      apply sum_congr rfl; intro e _
      ring

theorem normalizer_pos {z : ℕ} (hz : 1 ≤ z) : 0 < normalizer z := by
  apply Finset.sum_pos' (fun q _ => by positivity)
  exact ⟨1, mem_level.mpr ⟨⟨le_rfl,hz⟩,squarefree_one⟩, by norm_num⟩

theorem weight_one {z : ℕ} (hz : 1 ≤ z) : weight z 1 = 1 := by
  simp [weight,alpha,normalizer]
  exact (normalizer_pos hz).ne'

/-- Exact value of the Selberg main term for the constructed weights. -/
theorem main_term {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ level z, ∑ e ∈ level z, weight z d*weight z e/(Nat.lcm d e : ℝ)) = (normalizer z)⁻¹ := by
  have gp := normalizer_pos hz
  have diag := diagonal z (alpha z)
  have eval : (∑ d ∈ level z, ∑ e ∈ level z, alpha z d*alpha z e*(d.gcd e : ℝ)) = normalizer z := by
    rw [diag]
    apply sum_congr rfl
    intro l hl
    rw [transform hl]
    have sqμ := moebius_sq_eq_one_of_squarefree (mem_level.mp hl).2
    have sqR : (μ l : ℝ)^2=1 := by exact_mod_cast sqμ
    have tp : (0:ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_level.mp hl).1.1
    rw [mul_pow, sqR, one_mul]
    field_simp
  calc
    _ = (∑ d ∈ level z, ∑ e ∈ level z, alpha z d*alpha z e*(d.gcd e : ℝ))/(normalizer z)^2 := by
      simp only [sum_div]
      apply sum_congr rfl; intro d hd
      apply sum_congr rfl; intro e he
      have hp := Nat.lcm_pos (mem_level.mp hd).1.1 (mem_level.mp he).1.1
      have lp : (0:ℝ) < Nat.lcm d e := by exact_mod_cast hp
      have eq : (d.gcd e : ℝ)*(d.lcm e : ℝ)=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
      dsimp only [weight]
      field_simp
      linear_combination (alpha z d * alpha z e) * (-eq)
    _ = _ := by rw [eval]; field_simp

/-- For each multiple q of d, deleting a divisor of d gives a different
member of the level. Its least common multiple with d recovers q. -/
lemma divisor_budget (z d : ℕ) :
    (∑ q ∈ (level z).filter (fun q => d ∣ q), (d:ℝ)/(q.totient:ℝ)) ≤ normalizer z := by
  let F := (level z).filter (fun q => d ∣ q)
  let pairs := F ×ˢ d.divisors
  let f (x : ℕ × ℕ) := x.1/x.2
  have pair_facts (x : ℕ × ℕ) (hx : x ∈ pairs) :
      f x ∈ level z ∧ d.lcm (f x) = x.1 ∧ x.1/(f x) = x.2 := by
    obtain ⟨hq,ht⟩ := mem_product.mp hx
    obtain ⟨hL,hdq⟩ := mem_filter.mp hq
    have td := Nat.dvd_of_mem_divisors ht
    have tq := td.trans hdq
    have fs := Nat.div_mul_cancel tq
    have hf := Nat.div_dvd_of_dvd tq
    have cp := Nat.coprime_of_squarefree_mul (by rw [fs]; exact (mem_level.mp hL).2)
    refine ⟨down hL hf,Nat.dvd_antisymm (Nat.lcm_dvd hdq hf) ?_,Nat.div_div_self tq (mem_level.mp hL).2.ne_zero⟩
    change x.1 ∣ d.lcm (x.1/x.2)
    have hprod := cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right d (x.1/x.2))
      (td.trans (Nat.dvd_lcm_left d _))
    rwa [fs] at hprod
  have inj : Set.InjOn f pairs := by
    intro x hx y hy h
    obtain ⟨_,hl,hdiv⟩ := pair_facts x hx
    obtain ⟨_,hl',hdiv'⟩ := pair_facts y hy
    have qeq := hl.symm.trans ((congrArg (Nat.lcm d) h).trans hl')
    exact Prod.ext qeq (hdiv.symm.trans (by rw [qeq,h,hdiv']))
  have sub : pairs.image f ⊆ level z := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (pair_facts y hy).1
  have row (q : ℕ) (hq : q ∈ F) :
      (d:ℝ)/(q.totient:ℝ) = ∑ t ∈ d.divisors, ((q/t).totient:ℝ)⁻¹ := by
    obtain ⟨hL,hdq⟩ := mem_filter.mp hq
    have pos := (mem_level.mp hL).1.1
    have ttl : (∑ t ∈ d.divisors, (t.totient:ℝ)) = d := by exact_mod_cast Nat.sum_totient d
    rw [← ttl, sum_div]
    apply sum_congr rfl
    intro t ht
    have tq := (Nat.dvd_of_mem_divisors ht).trans hdq
    have hf := Nat.div_mul_cancel tq
    have sf : Squarefree (q/t*t) := by rw [hf]; exact (mem_level.mp hL).2
    have cop := Nat.coprime_of_squarefree_mul sf
    have tot := Nat.totient_mul cop
    rw [hf] at tot
    have posT : 0 < t.totient := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors ht)
    have posU : 0 < (q/t).totient := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd tq) pos)
    rw [tot, Nat.cast_mul]
    field_simp
  calc
    _ = ∑ q ∈ F, ∑ t ∈ d.divisors, ((q/t).totient:ℝ)⁻¹ := sum_congr rfl row
    _ = ∑ x ∈ pairs, ((f x).totient:ℝ)⁻¹ := by rw [Finset.sum_product]
    _ = ∑ q ∈ pairs.image f, (q.totient:ℝ)⁻¹ := (sum_image (f := fun n : ℕ => (n.totient:ℝ)⁻¹) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

theorem weight_abs_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ level z) :
    |weight z d| ≤ 1 := by
  have sfree := (mem_level.mp hd).2
  have hm : |(μ d : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree sfree
  have gp := normalizer_pos hz
  let F := (level z).filter (fun q => d ∣ q)
  have nonneg : 0 ≤ ∑ q ∈ F, (q.totient:ℝ)⁻¹ := sum_nonneg (by intros; positivity)
  rw [weight,alpha, ← sum_filter, abs_div, abs_mul, abs_mul, hm, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos gp, abs_of_nonneg nonneg, div_le_one gp, mul_sum]
  simpa only [div_eq_mul_inv] using divisor_budget z d


theorem main_term_bound {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ level z, ∑ e ∈ level z, weight z d*weight z e/(Nat.lcm d e : ℝ)) ≤
    (Real.log ((z:ℝ)+1))⁻¹ := by
  rw [main_term hz]
  have pos : 0 < Real.log ((z:ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega))
  exact inv_anti₀ pos (log_le_normalizer z)

end FactorialSieve
end
end

-- Source module FiniteWindowSieve
section

/-! The finite Λ² majorant used in equations (14)–(15) of the factorial
divisor paper, with integer endpoints and arbitrary real signed weights. -/
noncomputable section
open Finset

namespace FiniteWindowSieve

/-- An exact finite upper sieve. Here N(m) is any nonnegative multiplicity
(e.g. the number of multiples of m in the short interval), S is the block
of moduli, and D is the support of the level weights, containing 1. -/
theorem lcm_majorant (S D : Finset ℕ) (N w : ℕ → ℝ)
    (hN : ∀ m ∈ S, 0 ≤ N m) (h1 : 1 ∈ D) (hw : w 1 = 1)
    (sifted : Finset ℕ) (hsub : sifted ⊆ S)
    (hrough : ∀ m ∈ sifted, ∀ d ∈ D, d ∣ m → d = 1) :
    (∑ m ∈ sifted, N m) ≤
      ∑ d ∈ D, ∑ e ∈ D, w d * w e *
        (∑ m ∈ S, if Nat.lcm d e ∣ m then N m else 0) := by
  let W (d m : ℕ) := if d ∣ m then w d else 0
  have exact_one (m : ℕ) (hm : m ∈ sifted) : (∑ d ∈ D, W d m) = 1 := by
    rw [sum_eq_single_of_mem 1 h1]
    · simp [W, hw]
    · intro d hd hne
      exact if_neg (fun h => hne (hrough m hm d hd h))
  calc
    (∑ m ∈ sifted, N m) = ∑ m ∈ sifted, N m * (∑ d ∈ D, W d m)^2 := by
      apply sum_congr rfl
      intro m hm
      simp [exact_one m hm]
    _ ≤ ∑ m ∈ S, N m * (∑ d ∈ D, W d m)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => mul_nonneg (hN m hm) (sq_nonneg _))
    _ = ∑ d ∈ D, ∑ e ∈ D, w d * w e *
        (∑ m ∈ S, if Nat.lcm d e ∣ m then N m else 0) := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      apply sum_congr rfl
      intro m hm
      by_cases hdm : d ∣ m <;> by_cases hem : e ∣ m <;>
        simp [W, Nat.lcm_dvd_iff, hdm, hem]
      ring

/-- In a block entirely above the level, every prime passes the upper sieve. -/
theorem prime_block (S D : Finset ℕ) (N w : ℕ → ℝ) (z : ℕ)
    (hN : ∀ m ∈ S, 0 ≤ N m) (h1 : 1 ∈ D) (hw : w 1 = 1)
    (hD : ∀ d ∈ D, d ≤ z) (hS : ∀ m ∈ S, z < m) :
    (∑ p ∈ S.filter Nat.Prime, N p) ≤
      ∑ d ∈ D, ∑ e ∈ D, w d * w e *
        (∑ m ∈ S, if Nat.lcm d e ∣ m then N m else 0) := by
  apply lcm_majorant S D N w hN h1 hw _ (filter_subset _ _)
  intro m hm d hd hdm
  obtain ⟨hs, hp⟩ := mem_filter.mp hm
  rcases (Nat.dvd_prime hp).mp hdm with hone | heq
  · exact hone
  · have := hD d hd
    have := hS m hs
    omega

end FiniteWindowSieve
end
end

-- Source module FactorialSelbergBlock
section

/-! Boundary error for the harmonic sum of the multiples of a single
modulus in a multiplicative interval. Both endpoints may be real. -/
noncomputable section
open Finset Real
namespace FactorialRounding

private lemma harmonic_bracket (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    log ((b:ℝ)+1) - log ((a:ℝ)+1) ≤ ∑ j ∈ Ioc a b, (j:ℝ)⁻¹ ∧
    (∑ j ∈ Ioc a b, (j:ℝ)⁻¹) ≤ log b - log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have p : 0 < (b:ℝ)+1 := by positivity
    have pp : 0 < (b:ℝ)+1+1 := by positivity
    have top := Real.log_le_sub_one_of_pos (div_pos pp p)
    rw [log_div pp.ne' p.ne'] at top
    have low := Real.one_sub_inv_le_log_of_pos (div_pos p bp)
    rw [log_div p.ne' bp.ne'] at low
    have e₁ : ((b:ℝ)+1+1)/(b+1)-1 = ((b:ℝ)+1)⁻¹ := by field_simp; ring
    have e₂ : 1-(((b:ℝ)+1)/b)⁻¹ = ((b:ℝ)+1)⁻¹ := by field_simp; ring
    rw [e₁] at top
    rw [e₂] at low
    rw [sum_Ioc_succ_top h]
    push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

lemma harmonic_floor_error (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) :
    |(∑ j ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (j:ℝ)⁻¹) - log (v/u)| ≤ 2/u := by
  let a := ⌊u⌋₊
  let b := ⌊v⌋₊
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have ha : 1 ≤ a := Nat.floor_pos.mpr hu
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have hab : a ≤ b := Nat.floor_mono huv
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have al : (a:ℝ) ≤ u := Nat.floor_le up.le
  have ah : u < (a:ℝ)+1 := Nat.lt_floor_add_one u
  have bl : (b:ℝ) ≤ v := Nat.floor_le vp.le
  have bh : v < (b:ℝ)+1 := Nat.lt_floor_add_one v
  have e₁ : log ((a:ℝ)+1)-log u ≤ 1/u := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (a:ℝ)+1) up)
    rw [log_div (by positivity) up.ne'] at h
    apply h.trans
    rw [sub_le_iff_le_add, div_le_iff₀ up]
    field_simp
    linarith
  have e₂ : log u - log a ≤ 2/u := by
    have h := Real.log_le_sub_one_of_pos (div_pos up ap)
    rw [log_div up.ne' ap.ne'] at h
    apply h.trans
    have step : u/(a:ℝ)-1 ≤ 1/a := by
      rw [sub_le_iff_le_add, div_le_iff₀ ap]
      field_simp
      linarith
    apply step.trans
    apply (div_le_div_iff₀ ap up).mpr
    have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have entry := harmonic_bracket a b ha hab
  rw [log_div vp.ne' up.ne', abs_le]
  change - (2/u) ≤ (∑ j ∈ Ioc a b, (j:ℝ)⁻¹) - _ ∧ _ ≤ _
  constructor
  · linarith [entry.1,log_le_log vp bh.le, one_div_pos.mpr up, show 2/u = 2*(1/u) by ring]
  · linarith [entry.2,log_le_log bp bl]

lemma sum_multiples (u v : ℝ) (t : ℕ) (ht : 0 < t) (f : ℕ → ℝ) :
    (∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, if t ∣ m then f m else 0) =
    ∑ j ∈ Ioc ⌊u/(t:ℝ)⌋₊ ⌊v/(t:ℝ)⌋₊, f (j*t) := by
  rw [← sum_filter, Nat.floor_div_natCast, Nat.floor_div_natCast]
  symm
  apply sum_bij (fun j _ => j*t)
  · intro j hj
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ht).mp hlo,
      (Nat.le_div_iff_mul_le ht).mp hhi⟩, dvd_mul_left t j⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right ht h
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
    have hrec :=  Nat.div_mul_cancel hd
    refine ⟨m/t, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ht).mpr (by rwa [hrec]), Nat.div_le_div_right hi⟩, hrec⟩
  · intros; rfl

theorem multiples_error (u v : ℝ) (t : ℕ) (ht : 0 < t) (htu : (t:ℝ) ≤ u) (huv : u ≤ v) :
    |(∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, if t ∣ m then (m:ℝ)⁻¹ else 0) - log (v/u)/t| ≤ 2/u := by
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have up := tp.trans_le htu
  have vp := up.trans_le huv
  have base := harmonic_floor_error (u/t) (v/t) ((one_le_div tp).mpr htu) (by gcongr)
  have ratio : (v/(t:ℝ))/(u/t) = v/u := by field_simp
  rw [ratio] at base
  rw [sum_multiples _ _ t ht]
  simp only [Nat.cast_mul, mul_inv_rev, ← mul_sum]
  rw [div_eq_inv_mul (log (v/u)) (t:ℝ), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr tp)]
  calc _ ≤ (t:ℝ)⁻¹*(2/(u/t)) := mul_le_mul_of_nonneg_left base (by positivity)
       _ = _ := by field_simp

end FactorialRounding
namespace FactorialSieve
open Finset Real

/-- The number of positive multiples of m in (n,n+h]. -/
def multiplicity (n h m : ℕ) : ℕ := (n+h)/m-n/m

/-- The centered fractional part of x/m for natural inputs and positive m. -/
def saw (x m : ℕ) : ℝ := (x%m : ℕ)/ (m : ℝ) - 1/2

/-- The sawtooth sum with moduli divisible by t in the multiplicative block. -/
def remainder (u v : ℝ) (x t : ℕ) : ℝ :=
  ∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, if t ∣ m then saw x m else 0

def weightedRemainder (z : ℕ) (u v : ℝ) (x : ℕ) : ℝ :=
  ∑ d ∈ level z, ∑ e ∈ level z, weight z d * weight z e * remainder u v x (d.lcm e)

private lemma quotient_real (x m : ℕ) (hm : 0 < m) :
    ((x/m : ℕ):ℝ) = (x:ℝ)/m - saw x m - 1/2 := by
  have exactR : (m:ℝ)*((x/m : ℕ):ℝ)+(x%m:ℕ) = x := by exact_mod_cast Nat.div_add_mod x m
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  unfold saw
  field_simp
  linarith

private lemma split_count (n h m : ℕ) (hm : 0 < m) :
    (multiplicity n h m : ℝ) = h*(m:ℝ)⁻¹ + saw n m - saw (n+h) m := by
  rw [multiplicity, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right n h)),
    quotient_real _ _ hm, quotient_real _ _ hm, Nat.cast_add]
  ring

/-- The factorial-window form of the finite Selberg block bound. The oscillating
remainder is kept signed. The elementary endpoint error has the explicit
constant 2 and holds for arbitrary real endpoints u,v. -/
theorem short_interval_block (n h z : ℕ) (u v : ℝ) (hz : 1 ≤ z) (hzu : (z:ℝ)^2 ≤ u) (huv : u ≤ v) :
    (∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (multiplicity n h p:ℝ)) ≤
    (h:ℝ)*log (v/u)/log ((z:ℝ)+1) + 2*h*(z:ℝ)^2/u +
      (weightedRemainder z u v n - weightedRemainder z u v (n+h)) := by
  let S := Ioc ⌊u⌋₊ ⌊v⌋₊
  let L := log (v/u)
  let C := (h:ℝ)*(2/u)
  let H (t : ℕ) := ∑ m ∈ S, if t ∣ m then (m:ℝ)⁻¹ else 0
  let W (d e : ℕ) := weight z d * weight z e
  have zr : (1:ℝ) ≤ z := by exact_mod_cast hz
  have zu : (z:ℝ) ≤ u := by nlinarith [sq_nonneg ((z:ℝ)-1)]
  have up : 0 < u := by linarith
  have lpos : 0 ≤ L := log_nonneg ((one_le_div up).mpr huv)
  have sieve := FiniteWindowSieve.prime_block S (level z) (fun m => (multiplicity n h m : ℝ))
    (weight z) z (fun _ _ => Nat.cast_nonneg _) (mem_level.mpr ⟨⟨le_rfl,hz⟩,squarefree_one⟩)
    (weight_one hz) (fun d hd => (mem_level.mp hd).1.2) (fun m hm =>
      (Nat.le_floor zu).trans_lt (mem_Ioc.mp hm).1)
  have split_row (t : ℕ) :
      (∑ m ∈ S, if t ∣ m then (multiplicity n h m : ℝ) else 0) =
      (h:ℝ)*H t + remainder u v n t - remainder u v (n+h) t := by
    simp only [H, remainder, ← sum_sub_distrib, ← sum_add_distrib, mul_sum, S]
    apply sum_congr rfl
    intro m hm
    by_cases hd : t ∣ m
    · simp only [if_pos hd]
      apply split_count
      have := (mem_Ioc.mp hm).1
      omega
    · simp [hd]
  have pair (d : ℕ) (hd : d ∈ level z) (e : ℕ) (he : e ∈ level z) :
      W d e*(∑ m ∈ S, if d.lcm e ∣ m then (multiplicity n h m:ℝ) else 0) ≤
      (h:ℝ)*L*(W d e/(d.lcm e : ℝ)) + C +
        (W d e*remainder u v n (d.lcm e) - W d e*remainder u v (n+h) (d.lcm e)) := by
    let t := d.lcm e
    have tp : 0 < t := Nat.lcm_pos (mem_level.mp hd).1.1 (mem_level.mp he).1.1
    have tl : t ≤ z^2 := by
      calc t ≤ d*e := Nat.le_of_dvd (Nat.mul_pos (mem_level.mp hd).1.1 (mem_level.mp he).1.1)
                         (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
           _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (mem_level.mp hd).1.2 (mem_level.mp he).1.2
    have htu : (t:ℝ) ≤ u := (by exact_mod_cast tl : (t:ℝ) ≤ (z:ℝ)^2).trans hzu
    have herr := FactorialRounding.multiples_error u v t tp htu huv
    change |H t-L/t| ≤ 2/u at herr
    have wh : |W d e| ≤ 1 := by
      change |weight z d * weight z e| ≤ 1
      rw [abs_mul]
      simpa using mul_le_mul (weight_abs_le_one hz hd) (weight_abs_le_one hz he) (abs_nonneg _) zero_le_one
    have scaled : W d e*((h:ℝ)*(H t - L/t)) ≤ C := by
      apply (le_abs_self _).trans
      have ah : |(h:ℝ)| = (h:ℝ) := abs_of_nonneg (Nat.cast_nonneg h)
      rw [abs_mul (W d e) _,abs_mul (h:ℝ) _,ah]
      calc _ ≤ 1*((h:ℝ)*(2/u)) := mul_le_mul wh (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg h))
                                      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) zero_le_one
           _ = _ := one_mul _
    rw [split_row]
    change W d e*((h:ℝ)*H t + remainder u v n t - remainder u v (n+h) t) ≤ _
    dsimp only [t] at scaled ⊢
    simp only [div_eq_mul_inv] at scaled ⊢
    linear_combination scaled
  have total := (sum_le_sum (fun d hd => sum_le_sum (fun e he => pair d hd e he)))
  have mainBound := main_term_bound hz
  have cardBound : (level z).card ≤ z := by
    simpa [level] using Finset.card_le_card (filter_subset Squarefree (Icc 1 z))
  have cardR : ((level z).card : ℝ) ≤ z := by exact_mod_cast cardBound
  have Cr : 0 ≤ C := mul_nonneg (Nat.cast_nonneg h) (by positivity)
  have constant : ((level z).card : ℝ)*((level z).card*C) ≤ 2*h*(z:ℝ)^2/u := by
    calc _ ≤ (z:ℝ)*(z*C) := by gcongr
         _ = _ := by dsimp [C]; ring
  have mainB := mul_le_mul_of_nonneg_left mainBound (mul_nonneg (Nat.cast_nonneg h) lpos)
  dsimp only [weightedRemainder]
  apply sieve.trans
  calc
    _ ≤ _ := total
    _ = ((h:ℝ)*L)*(∑ d ∈ level z, ∑ e ∈ level z, W d e/(d.lcm e : ℝ)) +
        ((level z).card : ℝ)*((level z).card*C) +
        ((∑ d ∈ level z, ∑ e ∈ level z, W d e*remainder u v n (d.lcm e)) -
        (∑ d ∈ level z, ∑ e ∈ level z, W d e*remainder u v (n+h) (d.lcm e))) := by
      simp only [sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      change _ ≤ (h:ℝ)*L/log ((z:ℝ)+1) + _ + _
      rw [div_eq_mul_inv]
      exact add_le_add (add_le_add mainB constant) le_rfl




private lemma decreasing_power_sum (N : ℕ) (hN : 1 ≤ N) (e : ℝ) (he : e ≤ 0) (hne : e ≠ -1) :
    (∑ n ∈ Icc 1 N, (n:ℝ)^e) ≤ 1 + ((N:ℝ)^(e+1)-1)/(e+1) := by
  have NR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ant : AntitoneOn (fun x : ℝ => x^e) (Set.Icc 1 (N:ℝ)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy he
  have bound := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x^e) hN (by simpa using ant)
  simp only [Nat.cast_one] at bound
  have miss : (0:ℝ) ∉ Set.uIcc 1 (N:ℝ) := by simp [Set.uIcc_of_le NR]
  rw [integral_rpow (Or.inr ⟨hne,miss⟩), Real.one_rpow] at bound
  have shift : (∑ n ∈ Ioc 1 N, (n:ℝ)^e) =
      ∑ i ∈ Ico 1 N, ((i+1 : ℕ):ℝ)^e := by
    symm
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intros; omega
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
      exact ⟨n-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intros; rfl
  have seteq : Icc 1 N = insert 1 (Ioc 1 N) := by ext i; simp; omega
  rw [seteq,sum_insert (by simp),shift,Nat.cast_one,Real.one_rpow]
  exact add_le_add le_rfl bound

private lemma quotient_box (z : ℕ) (s : ℝ) :
    (∑ d ∈ level z, ∑ e ∈ level z, (d.lcm e : ℝ)^(-s)) ≤
    ∑ g ∈ Icc 1 z, (g:ℝ)^(-s)*(∑ a ∈ Icc 1 (z/g), (a:ℝ)^(-s))^2 := by
  let P := (level z) ×ˢ (level z)
  let g (x : ℕ × ℕ) := x.1.gcd x.2
  let h (x : ℕ × ℕ) := (x.1/g x,x.2/g x)
  let w (a : ℕ) := (a:ℝ)^(-s)
  have nonneg (a : ℕ) : 0 ≤ w a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have gmem (x : ℕ × ℕ) (hx : x ∈ P) : g x ∈ Icc 1 z := by
    have hd := (mem_level.mp (mem_product.mp hx).1).1
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hd.1, (Nat.le_of_dvd hd.1 (Nat.gcd_dvd_left _ _)).trans hd.2⟩
  have result (t : ℕ) (ht : t ∈ Icc 1 z) :
      (∑ x ∈ P.filter (fun x => g x = t), w (x.1.lcm x.2)) ≤ w t*(∑ a ∈ Icc 1 (z/t), w a)^2 := by
    let F := P.filter (fun x => g x=t)
    let I := Icc 1 (z/t)
    have tp := (mem_Icc.mp ht).1
    have info (x : ℕ × ℕ) (hx : x ∈ F) :
        (h x).1*t=x.1 ∧ (h x).2*t=x.2 ∧ h x ∈ I ×ˢ I ∧ x.1.lcm x.2=t*(h x).1*(h x).2 := by
      obtain ⟨hp,heq⟩ := mem_filter.mp hx
      have d := (mem_level.mp (mem_product.mp hp).1).1
      have e := (mem_level.mp (mem_product.mp hp).2).1
      have t1 : t ∣ x.1 := heq ▸ Nat.gcd_dvd_left x.1 x.2
      have t2 : t ∣ x.2 := heq ▸ Nat.gcd_dvd_right x.1 x.2
      have r1 : (h x).1*t=x.1 := by dsimp [h]; rw [heq,Nat.div_mul_cancel t1]
      have r2 : (h x).2*t=x.2 := by dsimp [h]; rw [heq,Nat.div_mul_cancel t2]
      have hp1 : 1 ≤ (h x).1 := by
        change 1 ≤ x.1 / g x
        rw [heq]
        exact Nat.div_pos (Nat.le_of_dvd d.1 t1) tp
      have hp2 : 1 ≤ (h x).2 := by
        change 1 ≤ x.2 / g x
        rw [heq]
        exact Nat.div_pos (Nat.le_of_dvd e.1 t2) tp
      refine ⟨r1,r2,mem_product.mpr ⟨mem_Icc.mpr ⟨hp1,(Nat.le_div_iff_mul_le tp).mpr (r1.trans_le d.2)⟩,
        mem_Icc.mpr ⟨hp2,(Nat.le_div_iff_mul_le tp).mpr (r2.trans_le e.2)⟩⟩,?_⟩
      apply Nat.eq_of_mul_eq_mul_right tp
      calc x.1.lcm x.2 * t = x.1*x.2 := by rw [← heq,mul_comm]; exact Nat.gcd_mul_lcm _ _
           _ = _ := by nth_rw 1 [← r1,← r2]; ring
    have inj : Set.InjOn h F := by
      intro x hx y hy eq
      obtain ⟨a,b,_,_⟩ := info x hx
      obtain ⟨c,d,_,_⟩ := info y hy
      exact Prod.ext (a.symm.trans (by rw [eq,c])) (b.symm.trans (by rw [eq,d]))
    have sub : F.image h ⊆ I ×ˢ I := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (info x hx).2.2.1
    let wpair (y : ℕ × ℕ) := w t*w y.1*w y.2
    calc
      _ = ∑ x ∈ F, wpair (h x) := by
        apply sum_congr rfl
        intro x hx
        rw [(info x hx).2.2.2]
        simp only [wpair,w,Nat.cast_mul]
        rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (Nat.cast_nonneg t) (by positivity)]
      _ = ∑ y ∈ F.image h, wpair y := (sum_image (f := wpair) inj).symm
      _ ≤ ∑ y ∈ I ×ˢ I, wpair y := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ =>
        mul_nonneg (mul_nonneg (nonneg _) (nonneg _)) (nonneg _))
      _ = _ := by simp only [sum_product,wpair, I, sq,← mul_sum,← sum_mul]; ring
  have sums := sum_le_sum result
  rw [sum_fiberwise_of_maps_to gmem] at sums
  simpa only [P,sum_product,w] using sums

/-- With both input divisors at most z, the positive fractional moment has
no logarithmic loss for any fixed 0 ≤ s < 1. -/
theorem lcm_fractional_moment {z : ℕ} (hz : 1 ≤ z) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (∑ d ∈ level z, ∑ e ∈ level z, (d.lcm e : ℝ)^(-s)) ≤
    ((1+1/(1-s))/(1-s)^2)*(z:ℝ)^(2*(1-s)) := by
  let r := 1-s
  have rp : 0 < r := sub_pos.mpr hs1
  have zr : (0:ℝ) < z := by exact_mod_cast hz
  let C := (z:ℝ)^(2*r)/r^2
  have Cp : 0 ≤ C := by dsimp [C]; positivity
  have row (g : ℕ) (hg : g ∈ Icc 1 z) :
      (g:ℝ)^(-s)*(∑ a ∈ Icc 1 (z/g), (a:ℝ)^(-s))^2 ≤ C*(g:ℝ)^(s-2) := by
    obtain ⟨gp,gz⟩ := mem_Icc.mp hg
    have gpR : (0:ℝ) < g := by exact_mod_cast gp
    have q1 : 1 ≤ z/g := (Nat.le_div_iff_mul_le gp).mpr (by simpa using gz)
    have hh := decreasing_power_sum (z/g) q1 (-s) (by linarith) (by linarith)
    rw [show -s+1=r by dsimp [r]; ring] at hh
    have cap : (∑ a ∈ Icc 1 (z/g), (a:ℝ)^(-s)) ≤ ((z:ℝ)/g)^r/r := by
      apply hh.trans
      have cmp := Real.rpow_le_rpow (Nat.cast_nonneg (z/g))
        (Nat.cast_div_le : ((z/g : ℕ):ℝ) ≤ (z:ℝ)/g) rp.le
      apply (le_div_iff₀ rp).mpr
      rw [add_mul, div_mul_cancel₀ _ rp.ne']
      dsimp [r] at *
      linarith
    have nneg : 0 ≤ ∑ a ∈ Icc 1 (z/g), (a:ℝ)^(-s) := sum_nonneg (by intros; positivity)
    calc _ ≤ (g:ℝ)^(-s)*(((z:ℝ)/g)^r/r)^2 :=
               mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nneg cap _) (by positivity)
         _ = _ := by
           dsimp only [C]
           rw [Real.div_rpow zr.le gpR.le,div_pow,div_pow,← Real.rpow_mul_natCast zr.le,
               ← Real.rpow_mul_natCast gpR.le]
           have eq : (g:ℝ)^(-s) = (g:ℝ)^(s-2)*(g:ℝ)^(r*(2:ℕ)) := by
             rw [← Real.rpow_add gpR]
             congr 1
             dsimp [r]
             ring
           rw [eq,show r*(2:ℕ) = 2*r by norm_num; ring]
           field_simp
  have tail : (∑ g ∈ Icc 1 z, (g:ℝ)^(s-2)) ≤ 1+1/r := by
    have h := decreasing_power_sum z hz (s-2) (by linarith) (by linarith)
    rw [show s-2+1 = -r by dsimp [r]; ring] at h
    apply h.trans
    have np := Real.rpow_nonneg zr.le (-r)
    have hterm : ((z:ℝ)^(-r)-1)/(-r) = (1-(z:ℝ)^(-r))/r := by ring
    rw [hterm]
    gcongr
    linarith
  calc
    _ ≤ _ := quotient_box z s
    _ ≤ ∑ g ∈ Icc 1 z, C*(g:ℝ)^(s-2) := sum_le_sum row
    _ = C*(∑ g ∈ Icc 1 z, (g:ℝ)^(s-2)) := (mul_sum ..).symm
    _ ≤ C*(1+1/r) := mul_le_mul_of_nonneg_left tail Cp
    _ = _ := by dsimp [C,r]; ring


/-- The endpoint s=1 has at most three harmonic factors. -/
theorem reciprocal_lcm_sum (z : ℕ) :
    (∑ d ∈ level z, ∑ e ∈ level z, ((d.lcm e : ℝ)⁻¹)) ≤ (harmonic z : ℝ)^3 := by
  have box := quotient_box z 1
  simp only [Real.rpow_neg_one] at box
  apply box.trans
  have harm (N : ℕ) : (∑ j ∈ Icc 1 N, (j:ℝ)⁻¹) = (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  calc
    _ ≤ ∑ g ∈ Icc 1 z, (g:ℝ)⁻¹*(harmonic z : ℝ)^2 := by
      apply sum_le_sum; intro g _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (sum_nonneg (by intros; positivity)) _ 2
      rw [← harm]
      exact sum_le_sum_of_subset_of_nonneg (fun a ha =>
        mem_Icc.mpr ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans (Nat.div_le_self _ _)⟩) (by intros; positivity)
    _ = _ := by rw [← sum_mul,harm]; ring

/-- Pass from a single-modulus exponent-pair bound to the whole signed
sieve remainder. The fractional-power term has no logarithmic loss. -/
theorem remainder_bound {z x : ℕ} (u v A B s : ℝ) (hz : 1 ≤ z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (local_bound : ∀ t : ℕ, 1 ≤ t → t ≤ z^2 →
      |remainder u v x t| ≤ A*(t:ℝ)^(-s) + B/t) :
    |weightedRemainder z u v x| ≤
    A*(((1+1/(1-s))/(1-s)^2)*(z:ℝ)^(2*(1-s))) + B*(1+log z)^3 := by
  have entry (d e : ℕ) (hd : d ∈ level z) (he : e ∈ level z) :
      |weight z d*weight z e*remainder u v x (d.lcm e)| ≤
      A*(d.lcm e : ℝ)^(-s) + B*(d.lcm e : ℝ)⁻¹ := by
    have tp := Nat.lcm_pos (mem_level.mp hd).1.1 (mem_level.mp he).1.1
    have th : d.lcm e ≤ z^2 := by
      calc _ ≤ d*e := Nat.le_of_dvd (Nat.mul_pos (mem_level.mp hd).1.1 (mem_level.mp he).1.1)
                          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
           _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (mem_level.mp hd).1.2 (mem_level.mp he).1.2
    have wt : |weight z d*weight z e| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (weight_abs_le_one hz hd) (weight_abs_le_one hz he) (abs_nonneg _) zero_le_one
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right wt (abs_nonneg _)).trans
    simpa only [one_mul,div_eq_mul_inv] using local_bound _ tp th
  have hh : (0:ℝ) ≤ harmonic z := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact sum_nonneg (by intros; positivity)
  calc
    _ ≤ ∑ d ∈ level z, |∑ e ∈ level z, weight z d*weight z e*remainder u v x (d.lcm e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ level z, ∑ e ∈ level z, (A*(d.lcm e : ℝ)^(-s) + B*(d.lcm e : ℝ)⁻¹) := by
      apply sum_le_sum; intro d hd
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e he => entry d e hd he))
    _ = A*(∑ d ∈ level z, ∑ e ∈ level z, (d.lcm e : ℝ)^(-s)) +
        B*(∑ d ∈ level z, ∑ e ∈ level z, (d.lcm e : ℝ)⁻¹) := by simp only [sum_add_distrib,mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (lcm_fractional_moment hz s hs0 hs1) hA)
      (mul_le_mul_of_nonneg_left ((reciprocal_lcm_sum z).trans
        (pow_le_pow_left₀ hh (harmonic_le_one_add_log z) 3)) hB)

/-- The complete block inequality conditional only on the two endpoint
sawtooth estimates for individual moduli. -/
theorem short_interval_from_local (n h z : ℕ) (u v A B s : ℝ) (hz : 1 ≤ z) (hzu : (z:ℝ)^2 ≤ u)
    (huv : u ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (bounds : ∀ x ∈ ({n,n+h} : Finset ℕ), ∀ t : ℕ, 1 ≤ t → t ≤ z^2 →
      |remainder u v x t| ≤ A*(t:ℝ)^(-s) + B/t) :
    (∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (multiplicity n h p:ℝ)) ≤
    (h:ℝ)*log (v/u)/log ((z:ℝ)+1) + 2*h*(z:ℝ)^2/u +
      2*(A*(((1+1/(1-s))/(1-s)^2)*(z:ℝ)^(2*(1-s))) + B*(1+log z)^3) := by
  apply (short_interval_block n h z u v hz hzu huv).trans
  apply add_le_add le_rfl
  have lo := (abs_le.mp (remainder_bound u v A B s hz hA hB hs0 hs1 (bounds n (by simp)))).2
  have hi := (abs_le.mp (remainder_bound u v A B s hz hA hB hs0 hs1 (bounds (n+h) (by simp)))).1
  linarith

end FactorialSieve
end
end

-- Source module ReciprocalGrid
section

/-! Exact realization of the reciprocal phases and their centered fractional
parts on a common finite grid. Its denominator may be enlarged arbitrarily. -/
noncomputable section
open Finset
namespace FactorialFourier

/-- Residue of x/m on the Q-grid when m divides Q. -/
def residue (Q x m : ℕ) : ZMod Q := ((x*(Q/m) : ℕ) : ZMod Q)

lemma residue_val {Q m : ℕ} [NeZero Q] (hm : 0 < m) (hd : m ∣ Q) (x : ℕ) :
    (residue Q x m).val = x % m * (Q/m) := by
  have h := Nat.div_mul_cancel hd
  rw [residue,ZMod.val_natCast]
  conv_lhs => arg 2; rw [← h,mul_comm]
  exact Nat.mul_mod_mul_right (Q/m) x m

theorem residue_saw {Q m : ℕ} [NeZero Q] (hm : 0 < m) (hd : m ∣ Q) (x : ℕ) :
    ((residue Q x m).val : ℝ)/Q-1/2 = FactorialSieve.saw x m := by
  rw [residue_val hm hd,FactorialSieve.saw,Nat.cast_mul]
  have h : ((Q/m:ℕ):ℝ)*m=(Q:ℝ) := by exact_mod_cast Nat.div_mul_cancel hd
  have qp : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have t : ((x%m:ℕ):ℝ)*(Q/m:ℕ)/Q=((x%m:ℕ):ℝ)/m := by
    apply (div_eq_div_iff qp.ne' mp.ne').mpr
    rw [mul_assoc,h]
  exact sub_left_inj.mpr t

/-- The Fourier coefficients of the list of residues are genuine
exponential sums in the reciprocal phase x/m. -/
theorem residue_character {Q m : ℕ} [NeZero Q] (hm : 0 < m) (hd : m ∣ Q) (x j : ℕ) :
    ZMod.stdAddChar ((j : ZMod Q)*residue Q x m) =
      Complex.exp (2*Real.pi*Complex.I*(j:ℂ)*x/m) := by
  rw [residue,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
  push_cast
  congr 1
  have h : ((Q/m:ℕ):ℂ)*m=(Q:ℂ) := by exact_mod_cast Nat.div_mul_cancel hd
  have qp : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have mp : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  apply (div_eq_div_iff qp mp).mpr
  linear_combination (2*(Real.pi:ℂ)*Complex.I*j*x)*h

/-- A common denominator whose size can be chosen independently of the
frequency cutoff, including when the interval is empty. -/
theorem exists_grid (v : ℝ) (H : ℕ)  :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ m : ℕ, 0 < m → m ≤ ⌊v⌋₊ → m ∣ H*L := by
  refine ⟨2*Nat.factorial ⌊v⌋₊,by nlinarith [Nat.factorial_pos ⌊v⌋₊],?_⟩
  intro m hm hv
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_factorial hm hv) 2) H

theorem remainder_grid {Q : ℕ} [NeZero Q] (u v : ℝ) (x t : ℕ)
    (hQ : ∀ m : ℕ, 0 < m → m ≤ ⌊v⌋₊ → m ∣ Q) :
    FactorialSieve.remainder u v x t =
      ∑ m ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·), (((residue Q x m).val : ℝ)/Q-1/2) := by
  rw [FactorialSieve.remainder,sum_filter]
  apply sum_congr rfl; intro m hm
  split_ifs
  · obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
    have mp : 0 < m := by omega
    exact (residue_saw mp (hQ m mp hi) x).symm
  · rfl

end FactorialFourier
end
end

-- Source module ReciprocalFolding
section

/-! Bounds for a symmetric spectrum on a finite cyclic group. -/
noncomputable section
open Finset
namespace FactorialFourier
variable {Q : ℕ} [NeZero Q]

/-- Each positive distance from zero is represented by at most two frequencies. -/
theorem sum_folded (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ k ∈ (univ : Finset (ZMod Q)).erase 0, f (min k.val (Q-k.val)))
      ≤ 2*∑ j ∈ Icc 1 Q, f j := by
  classical
  let S := (univ : Finset (ZMod Q)).erase 0
  let P (k : ZMod Q) := k.val ≤ Q-k.val
  have positive {k : ZMod Q} (hk : k ∈ S) : 0 < k.val := by
    by_contra! h
    have hz : k.val=0 := by omega
    exact (mem_erase.mp hk).1 (by simpa using congrArg (fun n : ℕ => (n:ZMod Q)) hz)
  have left : ∑ k ∈ S.filter P, f (min k.val (Q-k.val)) ≤ ∑ j ∈ Icc 1 Q, f j := by
    let A := S.filter P
    have maps : A.image ZMod.val ⊆ Icc 1 Q := by
      intro j hj; obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨positive (mem_filter.mp hk).1,k.val_lt.le⟩
    calc
      _ = ∑ k ∈ A, f k.val := sum_congr rfl (fun k hk => by rw [min_eq_left (mem_filter.mp hk).2])
      _ = ∑ j ∈ A.image ZMod.val, f j := (sum_image (f:=f) (ZMod.val_injective Q).injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg maps (fun j _ _ => hf j)
  have right : ∑ k ∈ S.filter (fun k => ¬ P k), f (min k.val (Q-k.val)) ≤ ∑ j ∈ Icc 1 Q, f j := by
    let A := S.filter (fun k => ¬ P k)
    let g (k : ZMod Q) := Q-k.val
    have maps : A.image g ⊆ Icc 1 Q := by
      intro j hj; obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      have hh := k.val_lt; dsimp [g]; exact mem_Icc.mpr ⟨by omega,by omega⟩
    have inj : Set.InjOn g A := by
      intro a _ b _ eq
      have ha := a.val_lt; have hb := b.val_lt
      apply ZMod.val_injective Q; dsimp [g] at eq; omega
    calc
      _ = ∑ k ∈ A, f (g k) := sum_congr rfl (fun k hk => by
        exact congrArg f (min_eq_right (le_of_not_ge ((mem_filter.mp hk).2 : ¬ P k))))
      _ = ∑ j ∈ A.image g, f j := (sum_image (f:=f) inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg maps (fun j _ _ => hf j)
  change (∑ k ∈ S, _) ≤ _
  rw [← sum_filter_add_sum_filter_not S P,two_mul]
  exact add_le_add left right

/-- Reflection in the cyclic group conjugates the exponential sum. -/
theorem norm_spectrum_neg {ι : Type*} (s : Finset ι) (p : ι → ZMod Q) (k : ZMod Q) :
    ‖∑ i ∈ s, ZMod.stdAddChar ((-k)*p i)‖ = ‖∑ i ∈ s, ZMod.stdAddChar (k*p i)‖ := by
  have h (a : ZMod Q) : ZMod.stdAddChar (-a) = star (ZMod.stdAddChar a) := by
    rw [ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
    rfl
  simp only [neg_mul,h,← star_sum]
  exact norm_star _

/-- A bound for positive integer frequencies automatically applies to their
folded representatives, including the order-two character when Q is even. -/
theorem spectrum_folded {ι : Type*} (s : Finset ι) (p : ι → ZMod Q) (f : ℕ → ℝ)
    (B : ∀ j : ℕ, 0 < j → ‖∑ i ∈ s, ZMod.stdAddChar ((j:ZMod Q)*p i)‖ ≤ f j)
    {k : ZMod Q} (hk : k≠0) :
    ‖∑ i ∈ s, ZMod.stdAddChar (k*p i)‖ ≤ f (min k.val (Q-k.val)) := by
  by_cases h : k.val ≤ Q-k.val
  · rw [min_eq_left h]
    have pos : 0 < k.val := by
      by_contra! hh
      apply hk
      have hz : k.val=0 := by omega
      simpa using congrArg (fun n : ℕ => (n:ZMod Q)) hz
    simpa using B k.val pos
  · rw [min_eq_right (le_of_not_ge h)]
    have pos : 0 < Q-k.val := Nat.sub_pos_of_lt k.val_lt
    have c : ((Q-k.val:ℕ):ZMod Q) = -k := by
      rw [Nat.cast_sub k.val_lt.le]; simp
    have b := B _ pos
    rwa [c,norm_spectrum_neg] at b

end FactorialFourier
end
end

-- Source module ReciprocalFrequency
section

/-! Finite frequency estimates for a one-sided moving average of the centered
fractional part. A cutoff H balances smoothing error against exponential sums.
Only finite sums occur, so the bounds do not depend on the common denominator. -/

noncomputable section
open Finset Real
namespace FactorialFourier

private lemma integral_power_tail (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (e : ℝ) (he : e ≤ 0) (hne : e ≠ -1) :
    ∑ j ∈ Ioc a b, (j:ℝ)^e ≤ ((b:ℝ)^(e+1) - (a:ℝ)^(e+1))/(e+1) := by
  have ar : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have br : (a:ℝ) ≤ b := by exact_mod_cast hab
  have ant : AntitoneOn (fun x : ℝ => x^e) (Set.Icc (a:ℝ) b) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (ar.trans_le hx.1) hxy he
  have bound := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x^e) hab ant
  have miss : (0:ℝ) ∉ Set.uIcc (a:ℝ) b := by
    rw [Set.uIcc_of_le br]; intro h; exact ar.not_ge h.1
  rw [integral_rpow (Or.inr ⟨hne,miss⟩)] at bound
  refine le_of_eq_of_le ?_ bound
  symm
  apply sum_bij (fun i _ => i+1)
  · intro i hi; obtain ⟨l,u⟩ := mem_Ico.mp hi; exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intros; omega
  · intro j hj; obtain ⟨l,u⟩ := mem_Ioc.mp hj
    exact ⟨j-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · intros; rfl

private lemma power_initial (H : ℕ) (hH : 1 ≤ H) (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) :
    ∑ j ∈ Icc 1 H, (j:ℝ)^(k-1) ≤ (H:ℝ)^k/k := by
  have p := integral_power_tail 1 H (by decide) hH (k-1) (by linarith) (by linarith)
  rw [show k-1+1=k by ring] at p
  simp only [Nat.cast_one,Real.one_rpow] at p
  have ss : Icc 1 H = insert 1 (Ioc 1 H) := by ext i; simp; omega
  rw [ss,sum_insert (by simp),Nat.cast_one,Real.one_rpow]
  apply (add_le_add le_rfl p).trans
  apply (le_div_iff₀ hk).mpr
  rw [add_mul,div_mul_cancel₀ _ hk.ne']
  linarith

private lemma power_tail (H K : ℕ) (hH : 1 ≤ H) (hK : H ≤ K) (k : ℝ) (hk : k < 1) :
    ∑ j ∈ Ioc H K, (j:ℝ)^(k-2) ≤ (H:ℝ)^(k-1)/(1-k) := by
  have a := integral_power_tail H K hH hK (k-2) (by linarith) (by linarith)
  rw [show k-2+1=k-1 by ring] at a
  apply a.trans
  have p : 0 < 1-k := by linarith
  have nonneg := Real.rpow_nonneg (Nat.cast_nonneg K) (k-1)
  rw [show k-1= -(1-k) by ring] at nonneg
  rw [show k-1= -(1-k) by ring, div_neg]
  apply (le_div_iff₀ p).mpr
  rw [neg_mul,div_mul_cancel₀ _ p.ne']
  linarith

/-- The weight allotted to a positive frequency j after smoothing at scale 1/H. -/
def frequencyWeight (H j : ℕ) : ℝ := min 1 ((H:ℝ)/j)/(j:ℝ)

/-- Summing a j^k exponential-sum bound costs O_k(H^k) for 0<k<1. -/
theorem frequency_power (H K : ℕ) (hH : 1 ≤ H) (hK : H ≤ K)
    (k : ℝ) (hk : 0 < k) (hk1 : k < 1) :
    ∑ j ∈ Icc 1 K, frequencyWeight H j * (j:ℝ)^k ≤
      (1/k+1/(1-k))*(H:ℝ)^k := by
  have hR : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have lo (j : ℕ) (hj : j ∈ Icc 1 H) :
      frequencyWeight H j * (j:ℝ)^k = (j:ℝ)^(k-1) := by
    obtain ⟨jp,jh⟩ := mem_Icc.mp hj
    have p : (0:ℝ) < j := by exact_mod_cast jp
    rw [frequencyWeight,min_eq_left ((one_le_div p).mpr (by exact_mod_cast jh)),Real.rpow_sub_one p.ne']
    ring
  have hi (j : ℕ) (hj : j ∈ Ioc H K) :
      frequencyWeight H j * (j:ℝ)^k = (H:ℝ)*(j:ℝ)^(k-2) := by
    obtain ⟨jh,_⟩ := mem_Ioc.mp hj
    have p : (0:ℝ) < j := hR.trans (by exact_mod_cast jh)
    rw [frequencyWeight,min_eq_right ((div_le_one p).mpr (by exact_mod_cast jh.le)),
       show k-2=(k-1)-1 by ring,Real.rpow_sub_one p.ne',Real.rpow_sub_one p.ne']
    ring
  have sets : Icc 1 K = Icc 1 H ∪ Ioc H K := by ext j; simp; omega
  have dis : Disjoint (Icc 1 H) (Ioc H K) := by rw [disjoint_left]; intro j hj hh
                                                exact (mem_Ioc.mp hh).1.not_ge (mem_Icc.mp hj).2
  rw [sets,sum_union dis,sum_congr rfl lo,sum_congr rfl hi,← mul_sum]
  apply (add_le_add (power_initial H hH k hk hk1.le)
    (mul_le_mul_of_nonneg_left (power_tail H K hH hK k hk1) hR.le)).trans
  rw [Real.rpow_sub_one hR.ne']
  field_simp; ring_nf; exact le_rfl

/-- A j^{-1} error in the exponential sum costs at most twice its coefficient. -/
theorem frequency_reciprocal (H K : ℕ) :
    ∑ j ∈ Icc 1 K, frequencyWeight H j / j ≤ 2 := by
  by_cases hK : 1 ≤ K
  · have p := power_tail 1 K (by decide) hK 0 (by norm_num)
    norm_num at p
    have ss : Icc 1 K = insert 1 (Ioc 1 K) := by ext i; simp; omega
    calc
      _ ≤ ∑ j ∈ Icc 1 K, (j:ℝ)^(-(2:ℝ)) := by
        apply sum_le_sum; intro j hj
        have jp : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
        rw [frequencyWeight,Real.rpow_neg jp.le,Real.rpow_two]
        calc _ ≤ (1/(j:ℝ))/j := by gcongr; exact min_le_left _ _
             _ = _ := by field_simp
      _ = 1 + ∑ j ∈ Ioc 1 K, (j:ℝ)^(-(2:ℝ)) := by rw [ss,sum_insert (by simp)]; simp
      _ ≤ 2 := by
        norm_num [Real.rpow_neg,Real.rpow_two] <;> linarith
  · simp [show K=0 by omega]

/-- A smoothed finite Fourier sum can be estimated uniformly in its upper
frequency K using only exponential-sum bounds of the form E*j^k + F/j. -/
theorem frequency_budget (H K : ℕ) (hH : 1 ≤ H) (hK : H ≤ K) (E F k : ℝ)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hk : 0 < k) (hk1 : k < 1) :
    ∑ j ∈ Icc 1 K, frequencyWeight H j * (E*(j:ℝ)^k + F/j) ≤
      E*((1/k+1/(1-k))*(H:ℝ)^k) + 2*F := by
  calc
    _ = E*(∑ j ∈ Icc 1 K, frequencyWeight H j*(j:ℝ)^k) +
          F*(∑ j ∈ Icc 1 K, frequencyWeight H j / j) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl; intros; ring
    _ ≤ _ := by
      rw [mul_comm 2 F]
      exact add_le_add (mul_le_mul_of_nonneg_left (frequency_power H K hH hK k hk hk1) hE)
        (mul_le_mul_of_nonneg_left (frequency_reciprocal H K) hF)

end FactorialFourier
end
end

-- Source module ReciprocalSmoothing
section

/-! One-sided moving averages of a sawtooth on a finite cyclic grid.
The pointwise inequalities include discontinuities. Finite Fourier inversion
then factors the transform into the exponential sum over the input phases
and a geometric sum over the shifts. -/

noncomputable section
open Finset
namespace ReciprocalSmoothing

variable {Q : ℕ} [NeZero Q]

/-- Centered fractional part of a point on the grid of denominator Q. -/
def saw (a : ZMod Q) : ℝ := (a.val : ℝ) / Q - 1/2

omit [NeZero Q] in
private lemma saw_add_upper (a : ZMod Q) (j : ℕ) :
    saw (a + (j : ZMod Q)) ≤ saw a + (j:ℝ)/Q := by
  have nle : (a + (j : ZMod Q)).val ≤ a.val + j := by
    apply (ZMod.val_add_le _ _).trans
    rw [ZMod.val_natCast]
    exact Nat.add_le_add_left (Nat.mod_le ..) _
  have rle : ((a + (j : ZMod Q)).val : ℝ) ≤ (a.val:ℝ) + j := by exact_mod_cast nle
  have h := div_le_div_of_nonneg_right rle (Nat.cast_nonneg Q)
  unfold saw
  rw [add_div] at h
  linarith

omit [NeZero Q] in
private lemma saw_sub_lower (a : ZMod Q) (j : ℕ) :
    saw a ≤ saw (a - (j : ZMod Q)) + (j:ℝ)/Q := by
  simpa only [sub_add_cancel] using saw_add_upper (a - (j : ZMod Q)) j

private lemma sum_shift {L : ℕ} (hL : 0 < L) :
    (∑ j ∈ range L, (j:ℝ)/(Q:ℝ)) = (L:ℝ)*((L:ℝ)-1)/(2*Q) := by
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have eqn := Finset.sum_range_id_mul_two L
  have eqr : (∑ j ∈ range L, (j:ℝ)) * 2 = (L:ℝ)*((L:ℝ)-1) := by
    have e := congrArg (fun a : ℕ => (a:ℝ)) eqn
    push_cast [Nat.cast_sub (by omega : 1 ≤ L)] at e
    exact e
  rw [← sum_div]
  field_simp
  linear_combination eqr

/-- Upper and lower one-sided moving averages, with their exact mean shift. -/
theorem squeeze (a : ZMod Q) {L : ℕ} (hL : 0 < L) :
    ((∑ j ∈ range L, saw (a + (j : ZMod Q)))/(L:ℝ) - ((L:ℝ)-1)/(2*Q) ≤ saw a) ∧
    (saw a ≤ (∑ j ∈ range L, saw (a - (j : ZMod Q)))/(L:ℝ) + ((L:ℝ)-1)/(2*Q)) := by
  have lp : (0:ℝ) < L := by exact_mod_cast hL
  have h₁ := Finset.sum_le_sum (s := range L) (fun j _ => saw_add_upper a j)
  have h₂ := Finset.sum_le_sum (s := range L) (fun j _ => saw_sub_lower a j)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_shift (Q:=Q) hL] at h₁ h₂
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ lp).mpr
    linarith only [h₁, show ((L:ℝ)-1)/(2*Q)*L = L*((L:ℝ)-1)/(2*Q) by ring,
      show (saw a + ((L:ℝ)-1)/(2*Q))*L = (L:ℝ)*saw a + ((L:ℝ)-1)/(2*Q)*L by ring]
  · apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ lp).mpr
    linarith only [h₂, show (saw a - ((L:ℝ)-1)/(2*Q))*L = (L:ℝ)*saw a - L*((L:ℝ)-1)/(2*Q) by ring]

/-- Fourier expansion of a translated sum over two independent lists. -/
theorem fourier_factor {ι κ : Type*} (s : Finset ι) (b : Finset κ) (p : ι → ZMod Q)
    (t : κ → ZMod Q) (f : ZMod Q → ℂ) :
    (∑ i ∈ s, ∑ j ∈ b, f (p i + t j)) =
    (Q:ℂ)⁻¹ * ∑ k : ZMod Q, ZMod.dft f k *
      (∑ i ∈ s, ZMod.stdAddChar (k*p i)) * (∑ j ∈ b, ZMod.stdAddChar (k*t j)) := by
  have invert (a : ZMod Q) : f a =
      (Q:ℂ)⁻¹ * ∑ k : ZMod Q, ZMod.stdAddChar (k*a) * ZMod.dft f k := by
    simpa only [smul_eq_mul, LinearEquiv.symm_apply_apply] using
      (ZMod.invDFT_apply (ZMod.dft f) a)
  calc
    _ = ∑ i ∈ s, ∑ j ∈ b, ((Q:ℂ)⁻¹ *
          ∑ k : ZMod Q, ZMod.dft f k * ZMod.stdAddChar (k*p i) * ZMod.stdAddChar (k*t j)) := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        rw [invert, mul_right_inj' (inv_ne_zero (by exact_mod_cast (NeZero.ne Q)))]
        apply sum_congr rfl; intro k _
        rw [mul_add,AddChar.map_add_eq_mul]
        ring
    _ = (Q:ℂ)⁻¹ * ∑ i ∈ s, ∑ k : ZMod Q, ∑ j ∈ b,
          ZMod.dft f k * ZMod.stdAddChar (k*p i) * ZMod.stdAddChar (k*t j) := by
      simp only [mul_sum]
      apply sum_congr rfl; intro i _
      rw [sum_comm]
    _ = _ := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      symm
      calc
        _ = (∑ i ∈ s, ZMod.dft f k * ZMod.stdAddChar (k*p i)) *
            (∑ j ∈ b, ZMod.stdAddChar (k*t j)) := by rw [← mul_sum]
        _ = ∑ i ∈ s, (ZMod.dft f k * ZMod.stdAddChar (k*p i)) *
            (∑ j ∈ b, ZMod.stdAddChar (k*t j)) := by rw [sum_mul]
        _ = _ := by simp only [mul_sum]

/-- Smoothing with the reflected shifts has the same spectral magnitudes. -/
private lemma reflected_box (k : ZMod Q) (L : ℕ) :
    ‖∑ j ∈ range L, ZMod.stdAddChar (k * -(j : ZMod Q))‖ =
    ‖∑ j ∈ range L, ZMod.stdAddChar (k * (j : ZMod Q))‖ := by
  have h (j : ℕ) : ZMod.stdAddChar (k * -(j : ZMod Q)) =
      (starRingEnd ℂ) (ZMod.stdAddChar (k * (j : ZMod Q))) := by
    rw [mul_neg,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
    rfl
  simp only [h, ← map_sum, Complex.norm_conj]

/-- The error from smoothing a sample of residues is bounded by a Fourier
sum. The mean shift accounts for possible jumps at the grid origin. -/
theorem discrepancy_bound {ι : Type*} (s : Finset ι) (p : ι → ZMod Q)
    {L : ℕ} (hL : 0 < L) :
    |∑ i ∈ s, saw (p i)| ≤
      (s.card:ℝ)*((L:ℝ)-1)/(2*Q) +
      (∑ k : ZMod Q, ‖ZMod.dft (fun a => (saw a : ℂ)) k‖ *
        ‖∑ i ∈ s, ZMod.stdAddChar (k*p i)‖ *
        ‖∑ j ∈ range L, ZMod.stdAddChar (k*(j : ZMod Q))‖)/((Q:ℝ)*L) := by
  let f : ZMod Q → ℂ := fun a => (saw a : ℂ)
  let spec := ∑ k : ZMod Q, ‖ZMod.dft f k‖ *
    ‖∑ i ∈ s, ZMod.stdAddChar (k*p i)‖ *
    ‖∑ j ∈ range L, ZMod.stdAddChar (k*(j : ZMod Q))‖
  have qp : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have lp : (0:ℝ) < L := by exact_mod_cast hL
  have shift_bound (t : ℕ → ZMod Q)
      (ht : ∀ k : ZMod Q, ‖∑ j ∈ range L, ZMod.stdAddChar (k*t j)‖ =
        ‖∑ j ∈ range L, ZMod.stdAddChar (k*(j : ZMod Q))‖) :
      |∑ i ∈ s, ∑ j ∈ range L, saw (p i+t j)|/(L:ℝ) ≤ spec/((Q:ℝ)*L) := by
    have hf := fourier_factor s (range L) p t f
    have bound := norm_sum_le (univ : Finset (ZMod Q)) (fun k =>
      ZMod.dft f k * (∑ i ∈ s, ZMod.stdAddChar (k*p i)) *
        (∑ j ∈ range L, ZMod.stdAddChar (k*t j)))
    simp only [norm_mul, ht] at bound
    have normleft : ‖∑ i ∈ s, ∑ j ∈ range L, f (p i + t j)‖ =
        |∑ i ∈ s, ∑ j ∈ range L, saw (p i + t j)| := by
      simp only [f, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    have absbound : |∑ i ∈ s, ∑ j ∈ range L, saw (p i+t j)| ≤ (Q:ℝ)⁻¹*spec := by
      rw [← normleft,hf,norm_mul,norm_inv,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    apply (div_le_div_of_nonneg_right absbound lp.le).trans_eq
    field_simp
  have upper := shift_bound (fun j => -(j:ZMod Q)) (fun k => reflected_box k L)
  have lower := shift_bound (fun j => (j:ZMod Q)) (fun _ => rfl)
  simp only [← sub_eq_add_neg] at upper
  have h₁ := Finset.sum_le_sum (s := s) (fun i _ => (squeeze (p i) hL).1)
  have h₂ := Finset.sum_le_sum (s := s) (fun i _ => (squeeze (p i) hL).2)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul] at h₁ h₂
  have up := (div_le_div_of_nonneg_right (le_abs_self _) lp.le).trans upper
  have lo := (div_le_div_of_nonneg_right (neg_le_abs _) lp.le).trans lower
  change _ ≤ _ + spec/((Q:ℝ)*L)
  rw [abs_le]
  rw [neg_div] at lo
  rw [← mul_sub] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,up,lo]

/-- Normalized form. The box multiplier is the mean of successive powers
of a root of unity, so coefficient bounds apply to each frequency. -/
theorem normalized_discrepancy {ι : Type*} (s : Finset ι) (p : ι → ZMod Q)
    {L : ℕ} (hL : 0 < L) :
    |∑ i ∈ s, saw (p i)| ≤ (s.card:ℝ)*((L:ℝ)-1)/(2*Q) +
      ∑ k : ZMod Q, (‖ZMod.dft (fun a => (saw a : ℂ)) k‖/(Q:ℝ)) *
        ‖∑ i ∈ s, ZMod.stdAddChar (k*p i)‖ *
        ‖(∑ j ∈ range L, (ZMod.stdAddChar k)^j)/(L:ℂ)‖ := by
  apply (discrepancy_bound s p hL).trans_eq
  congr 1
  rw [sum_div]
  apply sum_congr rfl; intro k _
  have h (j : ℕ) : ZMod.stdAddChar (k*(j:ZMod Q)) = (ZMod.stdAddChar k)^j := by
    rw [mul_comm,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  simp only [h,norm_div,Complex.norm_natCast]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end ReciprocalSmoothing

end
end

-- Source module ReciprocalFourier
section

/-! Finite Fourier coefficients of the centered sawtooth and a one-sided box on a cyclic grid. -/
noncomputable section
open Finset
namespace FactorialFourier

def sawCoeff (Q : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ range Q, ((m : ℂ)/Q - 1/2) * w^m

def boxCoeff (L : ℕ) (w : ℂ) : ℂ :=
  (∑ m ∈ range L, w^m)/(L:ℂ)

private theorem weighted_geom (Q : ℕ) (w : ℂ) :
    (w-1)*(∑ m ∈ range Q, (m:ℂ)*w^m) =
      (Q:ℂ)*w^Q - w*(∑ m ∈ range Q, w^m) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [sum_range_succ,sum_range_succ,Nat.cast_succ,pow_succ,mul_add,ih]; ring

/-- Every nonconstant Fourier coefficient of the raw grid sawtooth. -/
theorem sawCoeff_eq {Q : ℕ} (hQ : 0<Q) {w : ℂ} (hw : w^Q=1) (hne : w≠1) :
    sawCoeff Q w = 1/(w-1) := by
  have g : ∑ m ∈ range Q, w^m = 0 := by
    have h := geom_sum_mul w Q
    rw [hw, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have q : (Q:ℂ)≠0 := by exact_mod_cast hQ.ne'
  have s := weighted_geom Q w
  rw [hw,g] at s
  have eq : sawCoeff Q w =
      (∑ m ∈ range Q, (m:ℂ)*w^m)/Q - (1/2)*(∑ m ∈ range Q, w^m) := by
    rw [sawCoeff, sum_div, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro m _; ring
  rw [eq,g,mul_zero,sub_zero]
  field_simp
  linear_combination s

/-- Taking absolute values termwise and using the geometric series give complementary bounds. -/
theorem boxCoeff_bound {L : ℕ} (hL : 0<L) {w : ℂ} (hn : ‖w‖=1) (hne : w≠1) :
    ‖boxCoeff L w‖ ≤ min 1 (2/((L:ℝ)*‖w-1‖)) := by
  have l : (0:ℝ)<L := by exact_mod_cast hL
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [boxCoeff,norm_div,Complex.norm_natCast]
  apply le_min
  · apply (div_le_iff₀ l).mpr
    calc
      _ ≤ ∑ m ∈ range L, ‖w^m‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow,hn]
  · apply (le_div_iff₀ (mul_pos l d)).mpr
    rw [← mul_assoc,div_mul_cancel₀ _ l.ne',← norm_mul,geom_sum_mul]
    simpa [norm_pow,hn,one_add_one_eq_two] using norm_sub_le (w^L) 1

/-- The chord at phase x≥0 is bounded below in terms of its distance from either end of [0,1]. -/
theorem chord_lower (x : ℝ) (hx : 0≤x) (hx' : x≤1) :
    4*min x (1-x) ≤ ‖Complex.exp (Complex.I*(2*Real.pi*x : ℝ))-1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,show 2*Real.pi*x/2 = Real.pi*x by ring]
  have hπ := Real.pi_pos
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le hx)
    (by simpa using mul_le_mul_of_nonneg_left hx' hπ.le)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg zero_le_two h)]
  rcases le_total x (1-x) with hhalf|hhalf
  · rw [min_eq_left hhalf]
    have hh := Real.le_sin_mul (x:=2*x) (by linarith) (by linarith)
    rw [show Real.pi/2*(2*x)=Real.pi*x by ring] at hh
    linarith
  · rw [min_eq_right hhalf]
    have hh := Real.le_sin_mul (x:=2*(1-x)) (by linarith) (by linarith)
    rw [show Real.pi/2*(2*(1-x))=Real.pi-Real.pi*x by ring,Real.sin_pi_sub] at hh
    linarith

variable {Q : ℕ} [NeZero Q]

/-- A centered sawtooth on residues represented by integers in [0,Q). -/
def gridSaw (a : ZMod Q) : ℂ := (a.val:ℂ)/(Q:ℂ)-1/2

theorem sum_grid {M : Type*} [AddCommMonoid M] (f : ZMod Q → M) :
    ∑ k, f k = ∑ m ∈ range Q, f (m : ZMod Q) := by
  apply sum_bij (fun k _ => k.val)
  · intro k _; exact mem_range.mpr k.val_lt
  · intro a _ b _ h; simpa using congrArg (fun m : ℕ => (m : ZMod Q)) h
  · intro m hm
    exact ⟨(m:ZMod Q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hm)⟩
  · intro k _; rw [ZMod.natCast_zmod_val]

theorem std_pow (a : ZMod Q) (m : ℕ) :
    ZMod.stdAddChar a ^ m = ZMod.stdAddChar ((m:ZMod Q)*a) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem std_ne_one {a : ZMod Q} (ha : a≠0) : ZMod.stdAddChar a ≠ 1 := by
  intro h
  apply ha
  apply ZMod.injective_stdAddChar
  simpa using h

theorem std_norm (a : ZMod Q) : ‖ZMod.stdAddChar a‖=1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem dft_gridSaw_as_sum (k : ZMod Q) :
    ZMod.dft (gridSaw (Q:=Q)) k = sawCoeff Q (ZMod.stdAddChar (-k)) := by
  rw [ZMod.dft_apply, sum_grid,sawCoeff]
  apply sum_congr rfl; intro m hm
  rw [smul_eq_mul,gridSaw,ZMod.val_natCast_of_lt (mem_range.mp hm),std_pow,mul_neg,mul_comm]

/-- The exact, unnormalized discrete Fourier transform at nonzero frequency. -/
theorem dft_gridSaw_eq {k : ZMod Q} (hk : k≠0) :
    ZMod.dft (gridSaw (Q:=Q)) k = 1/(ZMod.stdAddChar (-k)-1) := by
  rw [dft_gridSaw_as_sum]
  apply sawCoeff_eq (Nat.pos_of_ne_zero (NeZero.ne _)) _ (std_ne_one (neg_ne_zero.mpr hk))
  simp [std_pow]

theorem dft_gridSaw_zero : ZMod.dft (gridSaw (Q:=Q)) 0 = -(1/2) := by
  have h : (0:ℕ)<Q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz : (Q:ℂ)≠0 := by exact_mod_cast h.ne'
  have hsum : (∑ m ∈ range Q, (m:ℂ))*2=(Q:ℂ)*(Q-1) := by
    have v := sum_range_id_mul_two Q
    have hv := congrArg (Nat.cast : ℕ → ℂ) v
    simpa [Nat.cast_sub (show 1≤Q by omega)] using hv
  rw [dft_gridSaw_as_sum]
  simp only [sawCoeff,neg_zero,AddChar.map_zero_eq_one,one_pow,mul_one,sum_sub_distrib,← sum_div,
    sum_const,card_range,nsmul_eq_mul]
  field_simp
  linear_combination hsum

/-- Distance of a frequency to the nearest multiple of Q. -/
def folded (k : ZMod Q) : ℕ := min k.val (Q-k.val)

theorem folded_pos {k : ZMod Q} (hk : k≠0) : 0 < folded k := by
  exact lt_min (Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)) (Nat.sub_pos_of_lt k.val_lt)

theorem folded_neg {k : ZMod Q} (hk : k≠0) : folded (-k)=folded k := by
  let : NeZero k := ⟨hk⟩
  simp [folded,ZMod.val_neg_of_ne_zero,Nat.sub_sub_self k.val_lt.le,min_comm]

theorem std_chord (k : ZMod Q) :
    4*(folded k:ℝ)/Q ≤ ‖ZMod.stdAddChar k-1‖ := by
  have qp : (0:ℝ)<Q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Q))
  have vk : (k.val:ℝ)≤Q := by exact_mod_cast k.val_lt.le
  have x := chord_lower (k.val/Q) (by positivity) ((div_le_one qp).mpr vk)
  have hh : ZMod.stdAddChar k =
    Complex.exp (Complex.I*(2*Real.pi*((k.val:ℝ)/Q):ℝ)) := by
    have eq := ZMod.stdAddChar_coe (N:=Q) (k.val:ℤ)
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at eq
    rw [eq]
    congr 1
    push_cast
    ring
  rw [hh,folded,Nat.cast_min,Nat.cast_sub k.val_lt.le]
  rw [show (1:ℝ)-k.val/Q=(Q-k.val)/Q by field_simp]
    at x
  rw [min_div_div_right qp.le] at x
  simpa only [mul_div_assoc] using x

/-- The normalized sawtooth coefficient is bounded by 1/(4 times the folded frequency). -/
theorem normalized_dft_bound {k : ZMod Q} (hk : k≠0) :
    ‖ZMod.dft (gridSaw (Q:=Q)) k‖ / Q ≤ 1/(4*(folded k:ℝ)) := by
  have p : (0:ℝ)<Q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Q))
  have m : (0:ℝ)<folded k := by exact_mod_cast folded_pos hk
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr (std_ne_one (neg_ne_zero.mpr hk)))
  have chord := std_chord (-k)
  rw [folded_neg hk] at chord
  have h := (div_le_iff₀ p).mp chord
  rw [dft_gridSaw_eq hk,norm_div,norm_one,div_div]
  exact one_div_le_one_div_of_le (by positivity) h

/-- The finite box multiplier decays inversely beyond frequency Q/L. -/
theorem box_frequency_bound {L : ℕ} (hL : 0<L) {k : ZMod Q} (hk : k≠0) :
    ‖boxCoeff L (ZMod.stdAddChar k)‖ ≤ min 1 ((Q:ℝ)/(2*L*(folded k:ℝ))) := by
  have p : (0:ℝ)<Q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Q))
  have l : (0:ℝ)<L := by exact_mod_cast hL
  have m : (0:ℝ)<folded k := by exact_mod_cast folded_pos hk
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr (std_ne_one hk))
  apply (boxCoeff_bound hL (std_norm k) (std_ne_one hk)).trans
  apply min_le_min_left
  apply (div_le_div_iff₀ (mul_pos l d) (by positivity)).mpr
  have h := (div_le_iff₀ p).mp (std_chord k)
  calc
     2*(2*(L:ℝ)*folded k) = (4*(folded k:ℝ))*L := by ring
     _ ≤ (‖ZMod.stdAddChar k - 1‖*Q)*L := mul_le_mul_of_nonneg_right h l.le
     _ = _ := by ring

end FactorialFourier
end
end

-- Source module ReciprocalTransfer
section

/-! A finite Fourier transfer from ordinary exponential sums to the centered
fractional parts in a Selberg sieve block. No oscillation bound is assumed
at frequency zero and the estimate has no logarithm of the denominator. -/

noncomputable section
open Finset
namespace FactorialFourier

/-- Finite Fourier transfer on a common grid with Q=H L. -/
theorem grid_transfer {ι : Type*} {Q H L : ℕ} [NeZero Q]
    (s : Finset ι) (p : ι → ZMod Q) (hH : 1 ≤ H) (hL : 1 ≤ L) (hQ : Q=H*L)
    (E F k : ℝ) (hE : 0 ≤ E) (hF : 0 ≤ F) (hk : 0 < k) (hk1 : k < 1)
    (B : ∀ j : ℕ, 0 < j →
       ‖∑ i ∈ s, ZMod.stdAddChar ((j:ZMod Q)*p i)‖ ≤ E*(j:ℝ)^k+F/j) :
    |∑ i ∈ s, ReciprocalSmoothing.saw (p i)| ≤
      s.card/(2*(H:ℝ)) + (E*((1/k+1/(1-k))*(H:ℝ)^k)+2*F)/2 := by
  classical
  have hqr : (Q:ℝ)=(H:ℝ)*L := by exact_mod_cast hQ
  have qp : (0:ℝ)<Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have lp : (0:ℝ)<L := by exact_mod_cast hL
  have f_eq : (fun a : ZMod Q => (ReciprocalSmoothing.saw a : ℂ)) = gridSaw := by
    funext a
    simp only [ReciprocalSmoothing.saw,gridSaw,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat]
  let spec (a : ZMod Q) := ‖∑ i ∈ s, ZMod.stdAddChar (a*p i)‖
  let raw (a : ZMod Q) := ‖ZMod.dft (gridSaw (Q:=Q)) a‖ / Q * spec a *
                            ‖boxCoeff L (ZMod.stdAddChar a)‖
  let M (j : ℕ) := E*(j:ℝ)^k+F/j
  let f (j : ℕ) := frequencyWeight H j * M j
  have Mpos (j : ℕ) : 0 ≤ M j := by dsimp [M]; positivity
  have fpos (j : ℕ) : 0 ≤ f j := by dsimp [f,frequencyWeight]; positivity
  have bound (a : ZMod Q) (ha : a ≠ 0) : raw a ≤ f (folded a)/4 := by
    have m : (0:ℝ)<folded a := by exact_mod_cast folded_pos ha
    have bb := box_frequency_bound (L:=L) hL ha
    have cmp : (Q:ℝ)/(2*L*(folded a:ℝ)) ≤ (H:ℝ)/(folded a) := by
      rw [hqr]; apply (div_le_div_iff₀ (by positivity) m).mpr
      nlinarith [mul_pos (mul_pos hp lp) m]
    have b := bb.trans (min_le_min_left 1 cmp)
    have aBound : spec a ≤ M (folded a) := spectrum_folded s p M B ha
    calc
      raw a ≤ 1/(4*(folded a:ℝ))*M (folded a)*min 1 ((H:ℝ)/folded a) :=
        mul_le_mul (mul_le_mul (normalized_dft_bound ha) aBound (norm_nonneg _) (by positivity))
          b (norm_nonneg _) (mul_nonneg (by positivity) (Mpos _))
      _ = _ := by dsimp [f,frequencyWeight]; ring
  have spec0 : spec 0 = s.card := by simp [spec]
  have zeroRaw : raw 0 = s.card/(2*(Q:ℝ)) := by
    have boxOne : boxCoeff L (ZMod.stdAddChar (0:ZMod Q)) = 1 := by
      simp [boxCoeff,(show (L:ℂ) ≠ 0 by exact_mod_cast (show L≠0 by omega))]
    dsimp only [raw]
    rw [boxOne,dft_gridSaw_zero,spec0]
    norm_num <;> ring
  have hCut : H ≤ Q := hQ ▸ Nat.le_mul_of_pos_right H hL
  have foldedBudget := sum_folded (Q:=Q) f fpos
  have total : (∑ a : ZMod Q, raw a) ≤
      s.card/(2*(Q:ℝ)) + (E*((1/k+1/(1-k))*(H:ℝ)^k)+2*F)/2 := by
    rw [← add_sum_erase _ _ (mem_univ (0:ZMod Q)),zeroRaw]
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ a ∈ (univ : Finset (ZMod Q)).erase 0, f (folded a)/4 :=
        sum_le_sum (fun a ha => bound a (mem_erase.mp ha).1)
      _ = (∑ a ∈ (univ : Finset (ZMod Q)).erase 0, f (folded a))/4 := by rw [sum_div]
      _ ≤ _ := by
        have moment := frequency_budget H Q hH hCut E F k hE hF hk hk1
        change (∑ j ∈ Icc 1 Q, f j) ≤ _ at moment
        change (∑ a ∈ (univ : Finset (ZMod Q)).erase 0, f (folded a)) ≤ _ at foldedBudget
        linarith
  have start := ReciprocalSmoothing.normalized_discrepancy s p (L:=L) hL
  rw [f_eq] at start
  change _ ≤ _ + ∑ a : ZMod Q, raw a at start
  have rounding : (s.card:ℝ)*((L:ℝ)-1)/(2*Q)+s.card/(2*(Q:ℝ))=s.card/(2*(H:ℝ)) := by
    rw [hqr]; field_simp; ring
  linarith

/-- For a list of positive moduli a, denote its jth reciprocal exponential
sum by S(j). A bound E*j^k+F/j for S(j) bounds the actual sieve remainder. -/
theorem reciprocal_transfer (u v : ℝ) (x t H : ℕ) (hH : 1 ≤ H)
    (E F k : ℝ) (hE : 0 ≤ E) (hF : 0 ≤ F) (hk : 0 < k) (hk1 : k < 1)
    (B : ∀ j : ℕ, 0 < j →
      ‖∑ m ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·),
        Complex.exp (2*Real.pi*Complex.I*(j:ℂ)*x/m)‖ ≤ E*(j:ℝ)^k+F/j) :
    |FactorialSieve.remainder u v x t| ≤
      ((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·)).card/(2*(H:ℝ)) +
        (E*((1/k+1/(1-k))*(H:ℝ)^k)+2*F)/2 := by
  obtain ⟨L,lp,divs⟩ := exists_grid v H
  let Q := H*L
  have l : 1 ≤ L := by omega
  let _ : NeZero Q := ⟨(Nat.mul_pos hH l).ne'⟩
  let S := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·)
  have C (j : ℕ) (jp : 0<j) :
      ‖∑ m ∈ S, ZMod.stdAddChar ((j:ZMod Q)*residue Q x m)‖ ≤ E*(j:ℝ)^k+F/j := by
    refine le_of_eq_of_le (congrArg _ (sum_congr rfl ?_)) (B j jp)
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    have mp : 0 < m := by omega
    exact residue_character mp (divs m mp hu) x j
  rw [remainder_grid (Q:=Q) u v x t divs]
  exact grid_transfer S (residue Q x) hH l rfl E F k hE hF hk hk1 C

end FactorialFourier
end
end

-- Source module ReciprocalCubeRoot
section

/-! Optimization of the finite Fourier cutoff at exponent one half. -/

noncomputable section
namespace FactorialFourier

/-- Balancing the unsmoothed error against square-root growth in the
frequency gives the cube-root sawtooth estimate. Both degenerate cases
are included. The positive integer cutoff is available at every scale. -/
theorem optimize_half_power {R N E F : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (trivial : R ≤ N/2)
    (budget : ∀ H : ℕ, 1 ≤ H → R ≤ N/(2*(H:ℝ)) + 2*E*Real.sqrt H + F) :
    R ≤ 4*N^(1/3:ℝ)*E^(2/3:ℝ)+F := by
  rcases hE.eq_or_lt with he|ep
  · subst E
    rw [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),mul_zero,zero_add]
    by_contra! bad
    have dp : 0 < R-F := by linarith
    obtain ⟨H,hH⟩ := exists_nat_gt (max 1 (N/(R-F)))
    have hp : 1 ≤ H := by
      have hh := (le_max_left (1:ℝ) (N/(R-F))).trans_lt hH
      exact_mod_cast hh.le
    have hc := (div_lt_iff₀ dp).mp ((le_max_right (1:ℝ) (N/(R-F))).trans_lt hH)
    have lo := budget H hp
    simp only [mul_zero,zero_mul,add_zero] at lo
    have hp' : (0:ℝ)<H := by exact_mod_cast hp
    have hi : N/(2*(H:ℝ)) < R-F := by
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith [mul_pos hp' dp]
    linarith
  by_cases hsmall : N≤E
  · have cmp := Real.rpow_le_rpow hN hsmall (by norm_num : 0 ≤ (2/3:ℝ))
    have sep : N=N^(1/3:ℝ)*N^(2/3:ℝ) := by
      rw [← Real.rpow_add_of_nonneg hN (by norm_num) (by norm_num)]
      norm_num
    have nbound : N ≤ N^(1/3:ℝ)*E^(2/3:ℝ) := by
      calc N = _ := sep
           _ ≤ _ := mul_le_mul_of_nonneg_left cmp (by positivity)
    linarith [show 0 ≤ N^(1/3:ℝ)*E^(2/3:ℝ) by positivity]
  have np : 0<N := ep.trans_le (le_of_not_ge hsmall)
  let a : ℝ := (N/E)^(1/3:ℝ)
  have a1 : 1 ≤ a := Real.one_le_rpow ((one_le_div ep).mpr (le_of_not_ge hsmall)) (by norm_num)
  have ap : 0<a := zero_lt_one.trans_le a1
  have cube : a^3=N/E := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast (div_nonneg hN hE)]
    norm_num
  have ncube := (eq_div_iff ep.ne').mp cube
  have ea : E*a = N^(1/3:ℝ)*E^(2/3:ℝ) := by
    dsimp [a]
    rw [Real.div_rpow hN hE]
    have fac : E^(1/3:ℝ)*E^(2/3:ℝ)=E := by
      rw [← Real.rpow_add ep]
      norm_num
    have en := (Real.rpow_pos_of_pos ep (1/3:ℝ)).ne'
    field_simp
    linear_combination -fac
  let H : ℕ := ⌈a^2⌉₊
  have hlo : a^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hhi : (H:ℝ) < a^2+1 := Nat.ceil_lt_add_one (sq_nonneg a)
  have hHr : (1:ℝ) ≤ H := (by nlinarith [sq_nonneg (a-1)] : (1:ℝ) ≤ a^2).trans hlo
  have hH : 1 ≤ H := by exact_mod_cast hHr
  have hcut : N/(2*(H:ℝ)) ≤ E*a/2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlo (mul_nonneg hE ap.le)]
  have hs : Real.sqrt H ≤ 3*a/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (a-1)]⟩
  have hb := budget H hH
  calc R ≤ 4*(E*a)+F := by nlinarith [mul_le_mul_of_nonneg_left hs hE]
       _ = _ := by rw [ea]; ring

end FactorialFourier
end
end

-- Source module ReciprocalScale
section

/-! Scaling the square-root exponential-sum test after Fourier smoothing. -/
noncomputable section
namespace FactorialFourier

private lemma cube_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

private lemma cube_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2/3:ℝ))^3 = x^2 := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

/-- The interval length and the square-root coefficient cancel all powers
of u in the fractional-power part of the sawtooth estimate. -/
theorem scale_one_third {N x t u : ℝ} (hN : 0 ≤ N) (hx : 0 ≤ x) (ht : 0 < t)
    (hu : 0 < u) (len : N ≤ 3*u/t) :
    4*N^(1/3:ℝ)*(335*Real.sqrt (x/u))^(2/3:ℝ) ≤ 280*(x/t)^(1/3:ℝ) := by
  have X : 0 ≤ x/u := div_nonneg hx hu.le
  have coeff : 0 ≤ 335*Real.sqrt (x/u) := by positivity
  have main : N*(x/u) ≤ 3*x/t := by
    apply (mul_le_mul_of_nonneg_right len X).trans
    apply le_of_eq; field_simp
  have l : (4*N^(1/3:ℝ)*(335*Real.sqrt (x/u))^(2/3:ℝ))^3 =
      (4:ℝ)^3*335^2*(N*(x/u)) := by
    rw [mul_pow,mul_pow,cube_one_third hN,cube_two_thirds coeff,mul_pow, Real.sq_sqrt X]
    ring
  have r : (280*(x/t)^(1/3:ℝ))^3 = 280^3*(x/t) := by
    rw [mul_pow,cube_one_third (div_nonneg hx ht.le)]
  have non : 0≤x/t := div_nonneg hx ht.le
  by_contra! contra
  have pow := pow_lt_pow_left₀ contra (show 0 ≤ 280*(x/t)^(1/3:ℝ) by positivity) (by decide : 3≠0)
  rw [l,r] at pow
  rw [mul_div_assoc] at main
  linarith

end FactorialFourier
end
end

-- Source module ReciprocalFirstDerivative
section

/-! A discrete first-derivative estimate for phases with increasing increments
in a single interval between integers. The proof uses the telescoping
cotangent multiplier, as in the Kusmin–Landau inequality. -/

noncomputable section
open Finset Complex
namespace ReciprocalFirstDerivative

/-- The unit character on the real line, with period one. -/
def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * (2 * (Real.pi : ℂ) * I))

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_int (k : ℤ) : wave (k : ℝ) = 1 := by
  simp [wave, Complex.exp_int_mul_two_pi_mul_I]

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (x*(2*Real.pi)) using 2
  simp [wave, mul_assoc]

private lemma wave_ne_one {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    wave x ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have c : (2 * (Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) I_ne_zero
  have eq : (x : ℂ) = (k : ℂ) := mul_right_cancel₀ c hk
  have eqr : x = (k : ℝ) := by exact_mod_cast eq
  rw [eqr] at hx hx'
  have hk0 : 0 < k := by exact_mod_cast hx
  have hk1 : k < 1 := by exact_mod_cast hx'
  omega

private def phaseCot (x : ℝ) := Real.cot (Real.pi*x)
private def multiplier (x : ℝ) : ℂ := (1 + I*(phaseCot x : ℂ))/2

private lemma multiplier_identity {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (1-wave x)*multiplier x = 1 := by
  have hz := sub_ne_zero.mpr (wave_ne_one hx hx').symm
  have rat := Complex.cot_pi_eq_exp_ratio (x : ℂ)
  have hh : (phaseCot x : ℂ) = (wave x+1)/(I*(1-wave x)) := by
    simpa [phaseCot,Complex.ofReal_cot,Complex.ofReal_mul,wave,mul_comm,mul_left_comm,mul_assoc] using rat
  unfold multiplier
  rw [hh]
  field_simp
  ring

private lemma phaseCot_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    phaseCot b ≤ phaseCot a := by
  have sa : 0 < Real.sin (Real.pi*a) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha)
    (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (by linarith : 0 < 1-a)])
  have sb : 0 < Real.sin (Real.pi*b) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (ha.trans_le hab))
    (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr hb)])
  have ap : 0 ≤ Real.pi*a := mul_nonneg Real.pi_pos.le ha.le
  have bp : Real.pi*b ≤ Real.pi := by simpa using mul_le_mul_of_nonneg_left hb.le Real.pi_pos.le
  have h := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi*b-Real.pi*a by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hab)])
    (show Real.pi*b-Real.pi*a ≤ Real.pi by linarith)
  rw [Real.sin_sub] at h
  unfold phaseCot
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,div_le_div_iff₀ sb sa]
  linarith

private lemma phaseCot_bound {a δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : a ≤ 1-δ) :
    |phaseCot a| ≤ 1/(2*δ) := by
  have halfsin (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) : 2*y ≤ Real.sin (Real.pi*y) := by
    convert Real.le_sin_mul (x := 2*y) (by positivity) (by linarith) using 2
    ring
  have sinlo : 2*δ ≤ Real.sin (Real.pi*a) := by
    by_cases hl : a ≤ 1/2
    · linarith [halfsin a (hδ.le.trans ha) hl]
    · have h := halfsin (1-a) (by linarith) (by linarith)
      rw [show Real.pi*(1-a) = Real.pi-Real.pi*a by ring, Real.sin_pi_sub] at h
      linarith
  have hs : 0 < Real.sin (Real.pi*a) := by linarith
  rw [phaseCot,Real.cot_eq_cos_div_sin,abs_div,abs_of_pos hs]
  exact div_le_div₀ (by norm_num) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    (by positivity) sinlo

private lemma norm_multiplier (a : ℝ) : ‖multiplier a‖ ≤ (1+|phaseCot a|)/2 := by
  have h := norm_add_le (1 : ℂ) (I*(phaseCot a : ℂ))
  simpa [multiplier,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs] using
    (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2))

private lemma norm_multiplier_sub {a b : ℝ} (hc : phaseCot b ≤ phaseCot a) :
    ‖multiplier b - multiplier a‖ = (phaseCot a-phaseCot b)/2 := by
  have eq : multiplier b - multiplier a = I*((phaseCot b - phaseCot a : ℝ) : ℂ)/2 := by
    simp [multiplier]; ring
  rw [eq,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hc)]
  simp

/-- Kusmin–Landau estimate for a block of unit phases. Only the increments
through the last term of the block are used. -/
theorem kusmin_landau {N : ℕ} (z : ℕ → ℂ) (a : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (unit : ∀ j ≤ N+1, ‖z j‖ = 1)
    (step : ∀ j ≤ N, z (j+1) = z j * wave (a j))
    (band : ∀ j ≤ N, δ ≤ a j ∧ a j ≤ 1-δ)
    (inc : ∀ j < N, a j ≤ a (j+1)) :
    ‖∑ j ∈ range (N+1), z j‖ ≤ 1 + 1/δ := by
  let M (j : ℕ) := multiplier (a j)
  have edge (j : ℕ) (hj : j ≤ N) : (z j-z (j+1))*M j = z j := by
    rw [step j hj, ← mul_one_sub]
    dsimp only [M]
    rw [mul_assoc,multiplier_identity (hδ.trans_le (band j hj).1) (by linarith [(band j hj).2]),mul_one]
  let E (j : ℕ) := (∑ i ∈ range (j+1), z i) - z 0*M 0 + z (j+1)*M j
  have err (j : ℕ) (hj : j ≤ N) : ‖E j‖ ≤ (phaseCot (a 0)-phaseCot (a j))/2 := by
    induction j with
    | zero =>
      have h := edge 0 (by omega)
      have eq : E 0 = 0 := by
        simp only [E, zero_add, sum_range_one]
        linear_combination -h
      simp [eq]
    | succ j ih =>
      have cp := phaseCot_antitone (hδ.trans_le (band j (by omega)).1) (inc j (by omega))
        (by linarith [(band (j+1) hj).2])
      have eq : E (j+1) = E j + z (j+1)*(M (j+1)-M j) := by
        dsimp only [E]
        rw [sum_range_succ (n := j+1)]
        linear_combination -(edge (j+1) hj)
      rw [eq]
      apply (norm_add_le ..).trans
      rw [norm_mul,unit (j+1) (by omega),one_mul,show M (j+1)-M j =
        multiplier (a (j+1))-multiplier (a j) from rfl,norm_multiplier_sub cp]
      linarith [ih (by omega)]
  have end_eq : (∑ j ∈ range (N+1), z j) = E N + z 0*M 0 - z (N+1)*M N := by
    dsimp only [E]; ring
  rw [end_eq]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  rw [norm_mul,norm_mul,unit 0 (by omega),unit (N+1) (by omega),one_mul,one_mul]
  have b0 := phaseCot_bound hδ (band 0 (by omega)).1 (band 0 (by omega)).2
  have bN := phaseCot_bound hδ (band N le_rfl).1 (band N le_rfl).2
  have m0 : ‖M 0‖ ≤ (1+|phaseCot (a 0)|)/2 := norm_multiplier _
  have mN : ‖M N‖ ≤ (1+|phaseCot (a N)|)/2 := norm_multiplier _
  have den : 2*(1/(2*δ)) = 1/δ := by field_simp
  linarith [err N le_rfl, le_abs_self (phaseCot (a 0)), neg_le_abs (phaseCot (a N))]

/-- Real-phase form. The successive first differences are nondecreasing
and remain at distance at least δ from the ends of one unit interval. -/
theorem first_difference_bound (f : ℕ → ℝ) (N : ℕ) (k : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (band : ∀ j ≤ N, (k:ℝ)+δ ≤ f (j+1)-f j ∧ f (j+1)-f j ≤ (k:ℝ)+1-δ)
    (inc : ∀ j < N, f (j+1)-f j ≤ f (j+2)-f (j+1)) :
    ‖∑ j ∈ range (N+1), wave (f j)‖ ≤ 1 + 1/δ := by
  let a (j : ℕ) := f (j+1)-f j-(k:ℝ)
  apply kusmin_landau (fun j => wave (f j)) a hδ (by simp)
  · intro j _
    have eq : f (j+1) = f j + (a j+(k:ℝ)) := by dsimp [a]; ring
    rw [eq,wave_add,wave_add,wave_int,mul_one]
  · intro j hj
    dsimp [a]; constructor <;> linarith [(band j hj).1,(band j hj).2]
  · intro j hj
    dsimp [a]
    linarith [inc j hj]


/-- For small frequencies the reciprocal phase stays in a single
nonresonant strip. This yields the inverse-frequency term directly. -/
theorem reciprocal_low_frequency {B Y : ℝ} (N : ℕ) (hB : 0 < B) (hY : 0 < Y)
    (small : 2*Y ≤ B*(B+1)) :
    ‖∑ j ∈ range (N+1), wave (Y/(B+j))‖ ≤ 1 + (B+N)*(B+N+1)/Y := by
  let den (j : ℕ) : ℝ := (B+j)*(B+j+1)
  have pos (j : ℕ) : 0 < den j := by dsimp [den]; positivity
  have mon : Monotone den := by
    intro a b hab
    dsimp [den]
    have habR : (a:ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have diff (j : ℕ) : Y/(B+(j+1 : ℕ))-Y/(B+j) = -(Y/den j) := by
    dsimp [den]
    push_cast
    have p : (B+(j:ℝ)) ≠ 0 := by positivity
    have q : (B+(j:ℝ)+1) ≠ 0 := by positivity
    rw [← add_assoc]
    field_simp
    ring
  let δ := Y/den N
  have hd : 0 < δ := div_pos hY (pos _)
  have hl (j : ℕ) : Y/den j ≤ 1/2 := by
    apply (div_le_iff₀ (pos j)).mpr
    have z : den 0 = B*(B+1) := by simp [den]
    linarith [mon (Nat.zero_le j)]
  have up (j : ℕ) (hj : j ≤ N) : δ ≤ Y/den j :=
    div_le_div_of_nonneg_left hY.le (pos j) (mon hj)
  have raw := first_difference_bound (fun j => Y/(B+j)) N (-1) hd (by
    intro j hj
    rw [diff]
    norm_num
    constructor
    · linarith [hl j,hl N,show δ=Y/den N by rfl]
    · linarith [up j hj]) (by
    intro j hj
    rw [diff j,diff (j+1),neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hY.le (pos j) (mon (Nat.le_succ j)))
  convert raw using 2
  dsimp [δ,den]
  field_simp

end ReciprocalFirstDerivative
end
end

-- Source module ReciprocalWindowExponential
section

/-! Reindex the exponential sums on multiples in a real interval, and
apply the reciprocal-phase square-root estimate before smoothing. -/
noncomputable section
open Finset
namespace FactorialFourier

variable {u v : ℝ} {x t j : ℕ}

private lemma sum_on_multiples {A : Type*} [AddCommMonoid A]
    (u v : ℝ) (t : ℕ) (ht : 0 < t) (f : ℕ → A) :
    (∑ m ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·), f m) =
      ∑ q ∈ Icc (⌊u/(t:ℝ)⌋₊+1) ⌊v/(t:ℝ)⌋₊, f (q*t) := by
  rw [Nat.floor_div_natCast,Nat.floor_div_natCast]
  symm
  apply sum_bij (fun q _ => q*t)
  · intro q hq
    obtain ⟨lo,hi⟩ := mem_Icc.mp hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ht).mp lo,
      (Nat.le_div_iff_mul_le ht).mp hi⟩,dvd_mul_left t q⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right ht h
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
    have h := Nat.div_mul_cancel hd
    exact ⟨m/t,mem_Icc.mpr ⟨(Nat.div_lt_iff_lt_mul ht).mpr (by rwa [h]),
      Nat.div_le_div_right hi⟩,h⟩
  · intros; rfl

/-- A factor-three interval contains at most 3u/t multiples of t. -/
theorem multiple_window_card (ht : 0 < t) (htu : (t:ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ 3*u) :
    (((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·)).card:ℝ) ≤ 3*u/t := by
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have up := tp.trans_le htu
  have eq := sum_on_multiples u v t ht (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at eq
  rw [eq]
  have cardle : ⌊v/(t:ℝ)⌋₊+1-(⌊u/(t:ℝ)⌋₊+1) ≤ ⌊v/(t:ℝ)⌋₊ := by omega
  exact (show ((⌊v/(t:ℝ)⌋₊+1-(⌊u/(t:ℝ)⌋₊+1):ℕ):ℝ) ≤ ⌊v/(t:ℝ)⌋₊ by exact_mod_cast cardle).trans
    ((Nat.floor_le (div_nonneg (up.le.trans huv) tp.le)).trans (div_le_div_of_nonneg_right hv tp.le))

/-- Trivial bound including exact integer phases, which attain magnitude 1/2. -/
theorem remainder_le_half_card (u v : ℝ) (x t : ℕ) :
    |FactorialSieve.remainder u v x t| ≤ (((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·)).card:ℝ)/2 := by
  rw [FactorialSieve.remainder,← sum_filter]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _m ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·), (1:ℝ)/2 := by
      apply sum_le_sum; intro m hm
      have mp : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hm).1).1
      have p : (0:ℝ) < m := by exact_mod_cast mp
      have cut : ((x%m:ℕ):ℝ) < m := by exact_mod_cast Nat.mod_lt x mp
      have h : ((x%m:ℕ):ℝ)/m < 1 := (div_lt_one p).mpr cut
      unfold FactorialSieve.saw
      exact abs_le.mpr ⟨by linarith [show (0:ℝ) ≤ ((x%m:ℕ):ℝ)/m by positivity],by linarith⟩
    _ = _ := by simp; ring

/-- The square-root bound on an integer reciprocal block implies the
frequency estimate on the exact prime-sieve window. -/
theorem window_exponential_of_sqrt
    (sqrt_bound : ∀ {Y : ℝ} {M a b : ℕ}, 0 < Y → 1 ≤ M → M ≤ a → b ≤ 3*M →
      ‖∑ q ∈ Icc a b, ReciprocalFirstDerivative.wave (Y/(q:ℝ))‖ ≤
        335*(Real.sqrt (Y/M)+(M:ℝ)^2/Y))
    (hx : 0 < x) (ht : 0 < t) (hj : 0 < j) (htu : (t:ℝ) ≤ u) (huv : u ≤ v)
    (hv : v ≤ 3*u) :
    ‖∑ m ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·),
      Complex.exp (2*Real.pi*Complex.I*(j:ℂ)*x/m)‖ ≤
      335*Real.sqrt ((x:ℝ)/u)*(j:ℝ)^(1/2:ℝ) + (1340*u^2/((x:ℝ)*t))/j := by
  let M := ⌊u/(t:ℝ)⌋₊+1
  let b := ⌊v/(t:ℝ)⌋₊
  let Y := (j:ℝ)*x/t
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have xp : (0:ℝ) < x := by exact_mod_cast hx
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have up := tp.trans_le htu
  have yp : 0 < Y := by dsimp [Y]; positivity
  have mn : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ml : u/t ≤ (M:ℝ) := by simpa only [M,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (u/(t:ℝ))).le
  have mu : (M:ℝ) ≤ 2*(u/t) := by
    simp only [M,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg up.le tp.le), (one_le_div tp).mpr htu]
  have b3 : b ≤ 3*M := by
    have h₁ : (b:ℝ) ≤ v/t := Nat.floor_le (div_nonneg (up.le.trans huv) tp.le)
    have h₂ : v/t ≤ 3*(u/t) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hv tp.le
    exact_mod_cast (show (b:ℝ) ≤ 3*(M:ℝ) by linarith)
  have eq (q : ℕ) :
      Complex.exp (2*Real.pi*Complex.I*(j:ℂ)*x/((q*t:ℕ):ℂ)) =
        ReciprocalFirstDerivative.wave (Y/(q:ℝ)) := by
    unfold ReciprocalFirstDerivative.wave
    dsimp [Y]; push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [sum_on_multiples u v t ht]
  simp only [eq]
  apply (sqrt_bound yp mn le_rfl b3).trans
  have ratio : Y/(M:ℝ) ≤ ((x:ℝ)/u)*j := by
    apply (div_le_div_of_nonneg_left yp.le (div_pos up tp) ml).trans_eq
    dsimp [Y]; field_simp
  have hsq : Real.sqrt (Y/(M:ℝ)) ≤ Real.sqrt ((x:ℝ)/u)*(j:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_mul (div_nonneg xp.le up.le)]
    exact Real.sqrt_le_sqrt ratio
  have hir : (M:ℝ)^2/Y ≤ (4*u^2/((x:ℝ)*t))/j := by
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ mp.le mu 2) yp.le).trans_eq
    dsimp [Y]; field_simp <;> ring
  calc
    _ ≤ 335*(Real.sqrt ((x:ℝ)/u)*(j:ℝ)^(1/2:ℝ)+(4*u^2/((x:ℝ)*t))/j) :=
      mul_le_mul_of_nonneg_left (add_le_add hsq hir) (by norm_num)
    _ = _ := by ring

end FactorialFourier
end
end

-- Source module ReciprocalSpacing
section

/-! Spacing of the successive increments of a reciprocal phase.
The phase Y/j has positive downward increments Y/(j(j+1)). On a factor-three
interval they decrease at a controlled rate. The counting results bound
indices at which the increment approaches an integer, as needed in a
second-derivative estimate for exponential sums. -/

noncomputable section
open Finset
namespace ReciprocalSpacing

/-- The downward increment of the phase from j to j+1. -/
def gap (Y : ℝ) (j : ℕ) : ℝ := Y / ((j : ℝ) * (j+1))

theorem phase_sub_phase {Y : ℝ} {j : ℕ} (hj : 0 < j) :
    Y/(j:ℝ) - Y/((j:ℝ)+1) = gap Y j := by
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  unfold gap
  field_simp
  ring

/-- A lower bound for the separation per index, valid on [M,3M]. -/
def step (Y : ℝ) (M : ℕ) : ℝ := 2*Y/(3*(M:ℝ)+1)^3

theorem step_pos {Y : ℝ} (hY : 0 < Y) (M : ℕ) : 0 < step Y M := by
  unfold step
  positivity

theorem separation {Y : ℝ} {M j k : ℕ} (hY : 0 ≤ Y)
    (hM : 1 ≤ M) (hj : M ≤ j) (hjk : j ≤ k) (hk : k ≤ 3*M) :
    ((k:ℝ)-j) * step Y M ≤ gap Y j-gap Y k := by
  have jp : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have jkle : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have kcap : (k:ℝ) ≤ 3*(M:ℝ) := by exact_mod_cast hk
  let L : ℝ := 3*(M:ℝ)+1
  have Lp : 0 < L := by dsimp [L]; positivity
  have c₁ : (j+1:ℝ)*(k:ℝ)*((k:ℝ)+1) ≤ L^3 := by
    rw [pow_succ, sq]
    gcongr <;> dsimp [L] <;> linarith
  have c₂ : (j:ℝ)*((j:ℝ)+1)*(k:ℝ) ≤ L^3 := by
    rw [pow_succ, sq]
    gcongr <;> dsimp [L] <;> linarith
  have a := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 < ((j:ℝ)+1)*k*((k:ℝ)+1) by positivity) c₁
  have b := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 < (j:ℝ)*((j:ℝ)+1)*k by positivity) c₂
  calc
    _ = (Y*((k:ℝ)-j))*(1/L^3+1/L^3) := by unfold step; dsimp [L]; ring
    _ ≤ (Y*((k:ℝ)-j))*(1/(((j:ℝ)+1)*k*((k:ℝ)+1))+
        1/((j:ℝ)*((j:ℝ)+1)*k)) :=
      mul_le_mul_of_nonneg_left (add_le_add a b) (mul_nonneg hY (sub_nonneg.mpr jkle))
    _ = _ := by unfold gap; field_simp; ring

theorem gap_le {Y : ℝ} {M j : ℕ} (hY : 0 ≤ Y) (hM : 1 ≤ M) (hj : M ≤ j) :
    gap Y j ≤ Y/(M:ℝ)^2 := by
  have Mp : (0:ℝ)<M := by exact_mod_cast hM
  have jr : (M:ℝ) ≤ j := by exact_mod_cast hj
  unfold gap
  apply div_le_div_of_nonneg_left hY (sq_pos_of_pos Mp)
  rw [sq]
  gcongr
  linarith

/-- Indices at which the increment lies within η of a specified center. -/
def near (Y η k : ℝ) (M : ℕ) : Finset ℕ :=
  (Icc M (3*M)).filter fun j => |gap Y j-k| < η

/-- An arbitrary center catches at most 1+2η/step indices. -/
theorem near_card {Y η k : ℝ} {M : ℕ} (hY : 0 < Y) (hη : 0 ≤ η) (hM : 1 ≤ M) :
    ((near Y η k M).card:ℝ) ≤ 1+2*η/step Y M := by
  let S := near Y η k M
  have sp := step_pos hY M
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let b := S.max' hs
    have ha : a ∈ S := min'_mem S hs
    have hb : b ∈ S := max'_mem S hs
    have hab : a ≤ b := le_max' S a ha
    have ain := mem_filter.mp (show a ∈ near Y η k M from ha)
    have bin := mem_filter.mp (show b ∈ near Y η k M from hb)
    have sep := separation hY.le hM (mem_Icc.mp ain.1).1 hab (mem_Icc.mp bin.1).2
    have top := (abs_lt.mp ain.2).2
    have bot := (abs_lt.mp bin.2).1
    have width : (b:ℝ)-a ≤ 2*η/step Y M := (le_div_iff₀ sp).mpr (by linarith)
    have subset : S ⊆ Icc a b := fun j hj =>
      mem_Icc.mpr ⟨min'_le S j hj,le_max' S j hj⟩
    have bound := card_le_card subset
    rw [Nat.card_Icc] at bound
    have coeff : ((S.card : ℕ):ℝ) ≤ (b:ℝ)+1-a := by
      exact_mod_cast (show (S.card:ℤ) ≤ (b:ℤ)+1-a by omega)
    change (S.card:ℝ) ≤ _
    linarith
  · have heq : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    change (S.card:ℝ) ≤ _
    rw [heq,card_empty,Nat.cast_zero]
    positivity

/-- A finite interval containing every integer approached by an increment. -/
def centers (Y η : ℝ) (M : ℕ) : Finset ℤ := Icc 0 ⌊Y/(M:ℝ)^2+η⌋

theorem center_mem {Y η : ℝ} {k : ℤ} {M j : ℕ} (hY : 0 ≤ Y) (hM : 1 ≤ M)
    (hη : η ≤ 1) (hj : M ≤ j) (hd : |gap Y j-(k:ℝ)| < η) :
    k ∈ centers Y η M := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hd
  have gnon : 0 ≤ gap Y j := by unfold gap; positivity
  have neg : (-1:ℝ) < k := by linarith
  have nonneg : (0:ℤ) ≤ k := by
    have h : (-1:ℤ) < k := by exact_mod_cast neg
    omega
  exact mem_Icc.mpr ⟨nonneg,Int.le_floor.mpr (by linarith [gap_le hY hM hj])⟩

theorem centers_card {Y η : ℝ} (hY : 0 ≤ Y) (hη : 0 ≤ η) (M : ℕ) :
    ((centers Y η M).card:ℝ) ≤ Y/(M:ℝ)^2+η+1 := by
  let R := Y/(M:ℝ)^2+η
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hfl : (0:ℤ) ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  change ((Icc (0:ℤ) ⌊R⌋).card:ℝ) ≤ R+1
  rw [Int.card_Icc,sub_zero]
  have h := Int.floor_le R
  have nonneg : 0 ≤ ⌊R⌋ + 1 := by omega
  exact_mod_cast (show (((⌊R⌋ + 1).toNat:ℤ):ℝ) ≤ R+1 by
    rw [Int.toNat_of_nonneg nonneg,Int.cast_add,Int.cast_one]
    linarith)

open scoped Classical in
/-- All near-resonant indices in the factor-three interval. -/
def resonant (Y η : ℝ) (M : ℕ) : Finset ℕ :=
  (Icc M (3*M)).filter fun j => ∃ k : ℤ, |gap Y j-(k:ℝ)| < η

theorem resonant_card {Y η : ℝ} {M : ℕ} (hY : 0 < Y) (hM : 1 ≤ M)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    ((resonant Y η M).card : ℝ) ≤
      (Y/(M:ℝ)^2+η+1)*(1+2*η/step Y M) := by
  classical
  let C := centers Y η M
  let S := fun k : ℤ => near Y η (k:ℝ) M
  have sub : resonant Y η M ⊆ C.biUnion S := by
    intro j hj
    obtain ⟨mem,⟨k,hk⟩⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨k,center_mem hY.le hM hη' (mem_Icc.mp mem).1 hk,
      mem_filter.mpr ⟨mem,hk⟩⟩
  have nbound := (card_le_card sub).trans (card_biUnion_le (s:=C) (t:=S))
  have rbound : ((resonant Y η M).card:ℝ) ≤ ∑ k ∈ C, ((S k).card:ℝ) := by exact_mod_cast nbound
  calc
    _ ≤ _ := rbound
    _ ≤ ∑ _k ∈ C,(1+2*η/step Y M) := sum_le_sum fun k _ => near_card (k:=(k:ℝ)) hY hη hM
    _ = (C.card:ℝ)*(1+2*η/step Y M) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (centers_card hY.le hη M) (by
      have := step_pos hY M
      positivity)


/-- Sum on an interval, given cancellation on every smaller interval in a
single safe cell of the increment. The cells left after removing near-integer
gaps are intervals because the gaps decrease. -/
theorem block_of_safe_cells {Y η K : ℝ} {M a b : ℕ} (hY : 0 < Y) (hM : 1 ≤ M)
    (ha : M ≤ a) (hb : b ≤ 3*M) (hη : 0 < η) (hη' : η ≤ 1) (hK : 0 ≤ K)
    (F : ℕ → ℂ) (unit : ∀ j, ‖F j‖ ≤ 1)
    (safe : ∀ c d : ℕ, a ≤ c → c ≤ d → d ≤ b → ∀ k : ℤ,
      (∀ j ∈ Icc c d, (k:ℝ)+η ≤ gap Y j ∧ gap Y j ≤ (k:ℝ)+1-η) →
      ‖∑ j ∈ Icc c d,F j‖ ≤ K) :
    ‖∑ j ∈ Icc a b,F j‖ ≤
      (Y/(M:ℝ)^2+η+1)*(1+2*η/step Y M + K) := by
  classical
  let U := Icc a b
  let B := U.filter fun j => ∃ k : ℤ, |gap Y j-(k:ℝ)| < η
  let G := U.filter fun j => ¬∃ k : ℤ, |gap Y j-(k:ℝ)| < η
  let C := centers Y η M
  let S (k : ℤ) := G.filter fun j => ⌊gap Y j⌋ = k
  have bounds {j : ℕ} (hj : j ∈ U) := mem_Icc.mp hj
  have badSub : B ⊆ resonant Y η M := by
    intro j hj
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.trans (bounds hj).1,(bounds hj).2.trans hb⟩,hd⟩
  have Gmap (j : ℕ) (hj : j ∈ G) : ⌊gap Y j⌋ ∈ C := by
    have jm := ha.trans (bounds (mem_filter.mp hj).1).1
    have pos : 0 ≤ gap Y j := by unfold gap; positivity
    apply mem_Icc.mpr
    refine ⟨Int.floor_nonneg.mpr pos,Int.floor_mono ?_⟩
    linarith [gap_le hY.le hM jm]
  have cellBounds {j : ℕ} {k : ℤ} (hj : j ∈ S k) :
      (k:ℝ)+η ≤ gap Y j ∧ gap Y j ≤ (k:ℝ)+1-η := by
    obtain ⟨hg,hf⟩ := mem_filter.mp hj
    have hn := (mem_filter.mp hg).2
    have fl := Int.floor_le (gap Y j)
    have fh := Int.lt_floor_add_one (gap Y j)
    rw [hf] at fl fh
    have h₁ : η ≤ |gap Y j-(k:ℝ)| := le_of_not_gt fun h => hn ⟨k,h⟩
    have h₂ : η ≤ |gap Y j-((k+1:ℤ):ℝ)| := le_of_not_gt fun h => hn ⟨k+1,h⟩
    push_cast at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr fl)] at h₁
    rw [abs_of_nonpos (by linarith : gap Y j - ((k:ℝ)+1) ≤ 0)] at h₂
    constructor <;> linarith
  have makeCell {j : ℕ} {k : ℤ} (hj : j ∈ U)
      (hd : (k:ℝ)+η ≤ gap Y j ∧ gap Y j ≤ (k:ℝ)+1-η) : j ∈ S k := by
    have hf : ⌊gap Y j⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hj,?_⟩,hf⟩
    rintro ⟨l,hl⟩
    obtain ⟨low,high⟩ := abs_lt.mp hl
    by_cases e : l ≤ k
    · have er : (l:ℝ) ≤ k := by exact_mod_cast e
      linarith [hd.1]
    · have ei : k+1 ≤ l := by omega
      have er : (k:ℝ)+1 ≤ l := by exact_mod_cast ei
      linarith [hd.2]
  have mono {j k : ℕ} (hj : M ≤ j) (hjk : j ≤ k) (hk : k ≤ 3*M) :
      gap Y k ≤ gap Y j := by
    have sr := separation hY.le hM hj hjk hk
    have le : (0:ℝ) ≤ (k:ℝ)-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hjk)
    have nonneg := mul_nonneg le (step_pos hY M).le
    linarith
  have sumcell (k : ℤ) : ‖∑ j ∈ S k,F j‖ ≤ K := by
    by_cases hs : (S k).Nonempty
    · let c := (S k).min' hs
      let d := (S k).max' hs
      have cm : c ∈ S k := min'_mem _ _
      have dm : d ∈ S k := max'_mem _ _
      have cu := bounds (mem_filter.mp (mem_filter.mp cm).1).1
      have du := bounds (mem_filter.mp (mem_filter.mp dm).1).1
      have cd : c ≤ d := le_max' _ _ cm
      have between (j : ℕ) (hj : j ∈ Icc c d) :
          (k:ℝ)+η ≤ gap Y j ∧ gap Y j ≤ (k:ℝ)+1-η := by
        obtain ⟨jl,jr⟩ := mem_Icc.mp hj
        have low := mono (ha.trans (cu.1.trans jl)) jr (du.2.trans hb)
        have high := mono (ha.trans cu.1) jl (jr.trans (du.2.trans hb))
        exact ⟨(cellBounds dm).1.trans low, high.trans (cellBounds cm).2⟩
      have eq : S k = Icc c d := by
        ext j
        constructor
        · intro hj
          exact mem_Icc.mpr ⟨min'_le _ _ hj,le_max' _ _ hj⟩
        · intro hj
          exact makeCell (mem_Icc.mpr ⟨cu.1.trans (mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans du.2⟩)
            (between j hj)
      rw [eq]
      exact safe c d cu.1 cd du.2 k between
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simpa using hK
  have decomp : ∑ j ∈ B,F j + ∑ j ∈ G,F j = ∑ j ∈ U,F j :=
    sum_filter_add_sum_filter_not _ _ _
  have partition : ∑ k ∈ C,∑ j ∈ S k,F j = ∑ j ∈ G,F j :=
    Finset.sum_fiberwise_of_maps_to Gmap F
  have bcost : ‖∑ j ∈ B,F j‖ ≤ (resonant Y η M).card := by
    calc _ ≤ ∑ j ∈ B,‖F j‖ := norm_sum_le _ _
         _ ≤ ∑ _j ∈ B,(1:ℝ) := sum_le_sum fun j _ => unit j
         _ = B.card := by simp
         _ ≤ _ := by exact_mod_cast card_le_card badSub
  have gcost : ‖∑ j ∈ G,F j‖ ≤ (C.card:ℝ)*K := by
    rw [← partition]
    calc _ ≤ ∑ k ∈ C,‖∑ j ∈ S k,F j‖ := norm_sum_le _ _
         _ ≤ ∑ _k ∈ C,K := sum_le_sum fun k _ => sumcell k
         _ = _ := by simp
  rw [← decomp]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ((resonant Y η M).card:ℝ)+(C.card:ℝ)*K := add_le_add bcost gcost
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (resonant_card hY hM hη.le hη') (mul_le_mul_of_nonneg_right
        (centers_card hY.le hη.le M) hK)

end ReciprocalSpacing
end
end

-- Source module ReciprocalSecondDerivative
section

/-! A finite second-derivative estimate for the reciprocal phase. The
single-strip Kusmin–Landau inequality and the count of exceptional
increments give the square-root bound, uniformly on each subinterval of
a factor-three interval and for every positive real frequency. -/

noncomputable section
open Finset ReciprocalFirstDerivative
namespace ReciprocalSpacing

/-- A reciprocal phase sum on every subinterval of [M,3M]. The parameter η
balances the total number of near-integer increments and the cost of
cancellation on the remaining intervals. -/
theorem reciprocal_block {Y η : ℝ} {M a b : ℕ} (hY : 0 < Y) (hM : 1 ≤ M)
    (ha : M ≤ a) (hb : b ≤ 3*M) (hη : 0 < η) (hη' : η ≤ 1) :
    ‖∑ j ∈ Icc a b, wave (Y/(j:ℝ))‖ ≤
      (Y/(M:ℝ)^2+η+1)*(1+2*η/step Y M + (1+1/η)) := by
  apply block_of_safe_cells hY hM ha hb hη hη' (by positivity) _ (by simp)
  intro c d ac cd db k band
  let f (j : ℕ) : ℝ := Y/((c+j:ℕ):ℝ)
  have diff (j : ℕ) : f (j+1)-f j = -gap Y (c+j) := by
    have e := phase_sub_phase (Y:=Y) (j:=c+j) (by omega)
    dsimp [f]
    push_cast at *
    rw [← add_assoc]
    linarith
  have inc (j : ℕ) (hj : j < d-c) : f (j+1)-f j ≤ f (j+2)-f (j+1) := by
    rw [diff j,diff (j+1),neg_le_neg_iff]
    have sep := separation hY.le hM (j:=c+j) (k:=c+(j+1)) (by omega) (by omega) (by omega)
    have nonneg : 0 ≤ ((c+(j+1):ℕ):ℝ)-((c+j:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast (show c+j ≤ c+(j+1) by omega))
    linarith [mul_nonneg nonneg (step_pos hY M).le]
  have safe (j : ℕ) (hj : j ≤ d-c) :
      ((-k-1:ℤ):ℝ)+η ≤ f (j+1)-f j ∧ f (j+1)-f j ≤ ((-k-1:ℤ):ℝ)+1-η := by
    have bj := band (c+j) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [diff]
    push_cast
    constructor <;> linarith [bj.1,bj.2]
  have h := first_difference_bound f (d-c) (-k-1) hη safe inc
  rw [← Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,show d+1-c = d-c+1 by omega]
  simpa only [f, Nat.add_comm] using h


/-- The classical square-root exponent-pair bound for every reciprocal
phase, with an explicit absolute constant on a factor-three interval. -/
theorem reciprocal_sqrt_bound {Y : ℝ} {M a b : ℕ} (hY : 0 < Y) (hM : 1 ≤ M)
    (ha : M ≤ a) (hb : b ≤ 3*M) :
    ‖∑ j ∈ Icc a b, wave (Y/(j:ℝ))‖ ≤
      335*(Real.sqrt (Y/M) + (M:ℝ)^2/Y) := by
  let m : ℝ := M
  have m1 : 1 ≤ m := by dsimp [m]; exact_mod_cast hM
  have mp : 0 < m := by linarith
  have wp : 0 < Real.sqrt (Y/m) := Real.sqrt_pos.mpr (div_pos hY mp)
  let W := Real.sqrt (Y/m)
  have ws : W^2*m=Y := by
    rw [show W^2=Y/m from Real.sq_sqrt (div_nonneg hY.le mp.le),div_mul_cancel₀ _ mp.ne']
  change _ ≤ 335*(W+m^2/Y)
  have rp : 0 ≤ m^2/Y := by positivity
  by_cases ab : a ≤ b
  · have posA : 0 < (a:ℝ) := by exact_mod_cast (show 0<a by omega)
    have am : m ≤ a := by dsimp [m]; exact_mod_cast ha
    have bm : (b:ℝ) ≤ 3*m := by dsimp [m]; exact_mod_cast hb
    by_cases low : 2*Y ≤ m^2
    · have aa : m^2 ≤ (a:ℝ)*(a+1) := by rw [sq]; gcongr; linarith
      have h := reciprocal_low_frequency (b-a) posA hY (low.trans aa)
      have castN : ((b-a:ℕ):ℝ) = (b:ℝ)-a := Nat.cast_sub ab
      rw [castN,show (a:ℝ)+(b-a)=b by ring] at h
      rw [← Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,show b+1-a = b-a+1 by omega]
      simp only [Nat.cast_add] 
      apply h.trans
      have prod : (b:ℝ)*(b+1) ≤ 12*m^2 := by
        calc _ ≤ (3*m)*(4*m) := mul_le_mul bm (by linarith) (by positivity) (by positivity)
             _ = _ := by ring
      have one : 1 ≤ m^2/Y := (le_div_iff₀ hY).mpr (by linarith)
      have hh := div_le_div_of_nonneg_right prod hY.le
      rw [show 12*m^2/Y=12*(m^2/Y) by ring] at hh
      linarith [show 0≤W from wp.le]
    · by_cases high : m^3 ≤ Y
      · have ms : m ≤ W := by
          by_contra! eq
          have q := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ eq wp.le (by decide : 2≠0)) mp
          nlinarith
        have len : ((Icc a b).card:ℝ) ≤ 3*m := by
          rw [Nat.card_Icc]
          dsimp only [m]
          exact_mod_cast (show b+1-a ≤3*M by omega)
        calc _ ≤ ∑ j ∈ Icc a b,‖wave (Y/(j:ℝ))‖ := norm_sum_le _ _
             _ = (Icc a b).card := by simp
             _ ≤ 3*m := len
             _ ≤ _ := by linarith
      · let η := W/m
        have ep : 0 < η := div_pos wp mp
        have es : η ≤ 1 := by
          apply (div_le_one mp).mpr
          by_contra! e
          have q := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ e mp.le (by decide : 2≠0)) mp
          nlinarith
        have ee : η^2* m^3 = Y := by
          dsimp only [η]
          rw [← ws]
          field_simp
        have raw := reciprocal_block hY hM ha hb ep es
        have c₁ : Y/m^2+η+1 ≤ 5*(Y/m^2) := by
          have z : (1:ℝ)/2 ≤ Y/m^2 := (le_div_iff₀ (sq_pos_of_pos mp)).mpr (by linarith)
          linarith
        have cap : (3*m+1)^3 ≤ 64*m^3 := by
          calc _ ≤ (4*m)^3 := by gcongr; linarith
               _ = _ := by ring
        have hterm : 2*η/step Y M ≤ 64/η := by
          change 2*η/(2*Y/(3*m+1)^3) ≤ 64/η
          have pp : (0:ℝ)<3*m+1 := by positivity
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left cap (sq_nonneg η)]
        have c₂ : 1+2*η/step Y M+(1+1/η) ≤ 67/η := by
          have one : 1 ≤ 1/η := (one_le_div ep).mpr es
          linarith [show (67:ℝ)/η=1/η+2*(1/η)+64/η by ring]
        have non := step_pos hY M
        have est := mul_le_mul c₁ c₂ (by positivity) (by positivity)
        apply raw.trans (est.trans ?_)
        have alg : 5*(Y/m^2)*(67/η) = 335*W := by
          dsimp only [η]
          rw [← ws]
          field_simp
          ring
        rw [alg]
        linarith
  · rw [Icc_eq_empty ab,sum_empty,norm_zero]
    positivity

end ReciprocalSpacing
end
end

-- Source module ReciprocalPrimeBlock
section

/-! The unconditional square-root exponent-pair case of the factorial sieve.
The final prime block bound is uniform in every admissible integer and both
real endpoints. The constants are explicit. -/
noncomputable section
open Finset Real
namespace FactorialFourier

/-- Unconditional centered sawtooth estimate on a multiplicative interval.
It gives the (1/2,1/2) case of the local estimate in EGIP's Lemma 3. -/
theorem reciprocal_cube_root {x t : ℕ} {u v : ℝ} (hx : 0 < x) (ht : 0 < t)
    (htu : (t:ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ 3*u) :
    |FactorialSieve.remainder u v x t| ≤
      280*((x:ℝ)/t)^(1/3:ℝ) + 1340*u^2/((x:ℝ)*t) := by
  let N : ℝ := ((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (t ∣ ·)).card
  let E := 335*Real.sqrt ((x:ℝ)/u)
  let F := 1340*u^2/((x:ℝ)*t)
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have up := tp.trans_le htu
  have n0 : 0 ≤ N := by dsimp [N]; positivity
  have e0 : 0 ≤ E := by dsimp [E]; positivity
  have f0 : 0 ≤ F := by dsimp [F]; positivity
  have budget (H : ℕ) (hh : 1 ≤ H) :
      |FactorialSieve.remainder u v x t| ≤ N/(2*(H:ℝ)) + 2*E*Real.sqrt H + F := by
    have b := reciprocal_transfer u v x t H hh E F (1/2) e0 f0 (by norm_num) (by norm_num)
      (fun j hj => window_exponential_of_sqrt (@ReciprocalSpacing.reciprocal_sqrt_bound)
        hx ht hj htu huv hv)
    apply b.trans_eq
    rw [← Real.sqrt_eq_rpow]
    dsimp only [N]
    ring
  have opt := optimize_half_power n0 e0 f0 (remainder_le_half_card u v x t) budget
  exact opt.trans (add_le_add (scale_one_third n0 (Nat.cast_nonneg x) tp up
    (multiple_window_card ht htu huv hv)) le_rfl)

/-- A bound for the number of prime-divisor hits in one interval, with no
unproved premise on oscillatory sums. -/
theorem prime_block_sqrt (n h z : ℕ) (u v : ℝ) (hn : 0 < n) (hz : 1 ≤ z)
    (zu : (z:ℝ)^2 ≤ u) (huv : u ≤ v) (hv : v ≤ 3*u) :
    (∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (FactorialSieve.multiplicity n h p:ℝ)) ≤
    (h:ℝ)*log (v/u)/log ((z:ℝ)+1) + 2*h*(z:ℝ)^2/u +
      3150*((n:ℝ)+h)^(1/3:ℝ)*(z:ℝ)^(4/3:ℝ) +
      2680*u^2/(n:ℝ)*(1+log z)^3 := by
  let A := 280*((n:ℝ)+h)^(1/3:ℝ)
  let B := 1340*u^2/(n:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have bounds (x : ℕ) (hx : x ∈ ({n,n+h} : Finset ℕ)) (t : ℕ) (ht : 1 ≤ t) (tz : t ≤ z^2) :
      |FactorialSieve.remainder u v x t| ≤ A*(t:ℝ)^(-(1/3:ℝ)) + B/t := by
    have nx : n ≤ x ∧ x ≤ n+h := by
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> omega
    have xp := hn.trans_le nx.1
    have nr : (0:ℝ) < n := by exact_mod_cast hn
    have xr : (0:ℝ) < x := by exact_mod_cast xp
    have tr : (0:ℝ) < t := by exact_mod_cast ht
    have localBound := reciprocal_cube_root xp ht ((show (t:ℝ) ≤ (z:ℝ)^2 by exact_mod_cast tz).trans zu) huv hv
    refine localBound.trans (add_le_add ?_ ?_)
    · have xx : (x:ℝ)^(1/3:ℝ) ≤ ((n:ℝ)+h)^(1/3:ℝ) := by
        apply Real.rpow_le_rpow xr.le (by exact_mod_cast nx.2) (by norm_num)
      rw [Real.div_rpow xr.le tr.le,Real.rpow_neg tr.le]
      dsimp only [A]
      rw [div_eq_mul_inv,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xx (by norm_num)) (by positivity)
    · rw [← div_div]; dsimp only [B]
      apply div_le_div_of_nonneg_right _ tr.le
      exact div_le_div_of_nonneg_left (by positivity) nr (by exact_mod_cast nx.1)
  have total := FactorialSieve.short_interval_from_local n h z u v A B (1/3) hz zu huv hA hB
    (by norm_num) (by norm_num) bounds
  apply total.trans_eq
  dsimp only [A,B]
  norm_num
  ring

end FactorialFourier
end
end

-- Source module ReciprocalHitCount
section

/-! Counting the project’s prime hits by the prime and the corresponding
multiple. The source set may already have been restricted to a wider band. -/
open Finset
namespace FactorialFourier

theorem hit_card_le (n h : ℕ) (u v : ℝ) (hu : 0 ≤ u)
    (S : Finset ((i : ℕ) × ℕ))
    (hits : ∀ z ∈ S, z.1 < h ∧ z.2.Prime ∧ z.2 ∣ n+z.1+1 ∧ u < (z.2:ℝ) ∧ (z.2:ℝ) ≤ v) :
    (S.card : ℝ) ≤ ∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (FactorialSieve.multiplicity n h p:ℝ) := by
  classical
  let P := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime
  let f (z : (i : ℕ) × ℕ) : (p : ℕ) × ℕ := ⟨z.2,(n+z.1+1)/z.2⟩
  have inj := card_le_card_of_injOn (s:=S) (t:=P.sigma (fun p => Ioc (n/p) ((n+h)/p))) f (by
    intro z hz
    obtain ⟨hi,prime,hd,lo,up⟩ := hits z hz
    have recover :=  Nat.div_mul_cancel hd
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hu).mpr lo,(Nat.le_floor up)⟩,prime⟩,?_⟩
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul prime.pos).mpr (by rw [recover]; omega),
      Nat.div_le_div_right (by omega)⟩) (by
    rintro ⟨i,p⟩ hi ⟨j,q⟩ hj eq
    have pq : p=q := congrArg Sigma.fst eq
    subst q
    have hq : (n+i+1)/p=(n+j+1)/p := congrArg (fun y : (k:ℕ) × ℕ => y.2) eq
    have l := Nat.div_mul_cancel (hits _ hi).2.2.1
    have r := Nat.div_mul_cancel (hits _ hj).2.2.1
    change (n+i+1)/p*p=n+i+1 at l
    change (n+j+1)/p*p=n+j+1 at r
    rw [hq] at l
    have e : i=j := by omega
    subst j; rfl)
  simp only [card_sigma,Nat.card_Ioc] at inj
  dsimp [P] at inj
  change (S.card:ℝ) ≤ ∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (((n+h)/p-n/p:ℕ):ℝ)
  exact_mod_cast inj

end FactorialFourier
end

-- Source module ReciprocalDyadic
section

/-! A clipped dyadic cover for the prime blocks in the four-ninths sieve.
The logarithmic main term telescopes exactly, the reciprocal rounding error
sums from the lower endpoint, and the quadratic error sums from the upper
endpoint. The summand may have either sign. -/

noncomputable section
open Finset Real
namespace FactorialDyadic

/-- An interval sum with the same open-left, closed-right convention as the sieve. -/
def intervalSum (f : ℕ → ℝ) (u v : ℝ) : ℝ := ∑ m ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, f m

private theorem interval_add (f : ℕ → ℝ) {u b v : ℝ} (hub : u ≤ b) (hbv : b ≤ v) :
    intervalSum f u b + intervalSum f b v = intervalSum f u v :=
  sum_Ioc_consecutive f (Nat.floor_mono hub) (Nat.floor_mono hbv)

private theorem covering (f : ℕ → ℝ) (D E F G : ℝ)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) (K : ℕ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (cap : v ≤ u*2^K)
    (block : ∀ a b, u ≤ a → a ≤ b → b ≤ v → b ≤ 2*a →
      intervalSum f a b ≤ D*log (b/a) + E/a + F + G*a^2) :
    intervalSum f u v ≤ D*log (v/u) + E*(2/u-1/v) +
      (K:ℝ)*F + G*((4*v^2-u^2)/3) := by
  have hv := hu.trans_le huv
  induction K generalizing u with
  | zero =>
    have eq : v=u := le_antisymm (by simpa using cap) huv
    subst v
    simp only [intervalSum,Ioc_self,sum_empty,div_self hu.ne',Real.log_one,mul_zero,
      zero_add,Nat.cast_zero,zero_mul,add_zero]
    have h₁ : 0 ≤ E*(2/u-1/u) := by
      apply mul_nonneg hE; rw [← sub_div]; positivity
    have h₂ : 0 ≤ G*((4*u^2-u^2)/3) := by
      apply mul_nonneg hG; nlinarith [sq_nonneg u]
    linarith
  | succ K ih =>
    have up : u ≤ 2*u := by linarith
    by_cases small : v ≤ 2*u
    · apply (block u v le_rfl huv le_rfl small).trans
      have e : 1/v ≤ 1/u := one_div_le_one_div_of_le hu huv
      have e' : E/u ≤ E*(2/u-1/v) := by
        rw [div_eq_mul_one_div]; apply mul_le_mul_of_nonneg_left _ hE
        linarith [show 2/u = 2*(1/u) by ring]
      have g' : G*u^2 ≤ G*((4*v^2-u^2)/3) := by
        apply mul_le_mul_of_nonneg_left _ hG
        nlinarith [sq_le_sq' (by linarith : -v ≤ u) huv]
      rw [Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hF]
    · have split_le : 2*u ≤ v := le_of_not_ge small
      have pos : 0 < 2*u := by positivity
      have upper : v ≤ (2*u)*2^K := by rw [pow_succ] at cap; linarith only [cap,show u*(2^K*2)=(2*u)*2^K by ring]
      have first := block u (2*u) le_rfl up split_le le_rfl
      have rest := ih pos split_le upper
        (fun a b ha hab hb hba => block a b (up.trans ha) hab hb hba)
      rw [← interval_add f up split_le]
      apply (add_le_add first rest).trans
      apply le_of_eq
      rw [Real.log_div hv.ne' hu.ne', Real.log_div pos.ne' hu.ne', Real.log_div hv.ne' pos.ne',
        Nat.cast_succ]
      field_simp
      ring

/-- The exact logarithmic main term survives clipping the last block.
The number of blocks is at most 1+log(v/u)/log 2. The endpoint errors
have bounds 2E/u and (4/3)G v² regardless of the number of blocks. -/
theorem clipped_dyadic_sum (f : ℕ → ℝ) {u v D E F G : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (block : ∀ a b, u ≤ a → a ≤ b → b ≤ v → b ≤ 2*a →
      intervalSum f a b ≤ D*log (b/a) + E/a + F + G*a^2) :
    intervalSum f u v ≤ D*log (v/u) + 2*E/u +
      (1+log (v/u)/log 2)*F + (4/3)*G*v^2 := by
  let q := log (v/u)/log 2
  let K := ⌊q⌋₊+1
  have hv := hu.trans_le huv
  have pos2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hq : 0 ≤ q := div_nonneg (log_nonneg ((le_div_iff₀ hu).mpr (by simpa using huv))) pos2.le
  have k_low : q ≤ (K:ℝ) := by
    dsimp [K]; push_cast; exact (Nat.lt_floor_add_one q).le
  have k_high : (K:ℝ) ≤ 1+q := by
    dsimp [K]; push_cast; linarith [Nat.floor_le hq]
  have cap : v ≤ u*2^K := by
    apply (Real.log_le_log_iff hv (by positivity)).mp
    rw [log_mul hu.ne' (by positivity),log_pow]
    have e := (div_le_iff₀ pos2).mp k_low
    rw [log_div hv.ne' hu.ne'] at e
    linarith
  apply (covering f D E F G hE hF hG K hu huv cap block).trans
  have low : E*(2/u-1/v) ≤ 2*E/u := by
    calc _ ≤ E*(2/u) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hE
         _ = _ := by ring
  have high : G*((4*v^2-u^2)/3) ≤ (4/3)*G*v^2 := by
    nlinarith [mul_nonneg hG (sq_nonneg u)]
  have mid := mul_le_mul_of_nonneg_right k_high hF
  dsimp [q] at mid
  linarith

/-- Transfer the single-modulus bounds on clipped dyadic blocks directly to
a prime count over the whole band. Constants A and B are uniform over the
two endpoints and all subblocks. -/
theorem prime_band_from_local (n h z : ℕ) {u v A B s : ℝ}
    (hz : 1 ≤ z) (hzu : (z:ℝ)^2 ≤ u) (huv : u ≤ v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (local_est : ∀ a b, u ≤ a → a ≤ b → b ≤ v → b ≤ 2*a →
      ∀ x ∈ ({n,n+h} : Finset ℕ), ∀ t : ℕ, 1 ≤ t → t ≤ z^2 →
        |FactorialSieve.remainder a b x t| ≤ A*(t:ℝ)^(-s) + B*a^2/t) :
    (∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (FactorialSieve.multiplicity n h p:ℝ)) ≤
      (h:ℝ)*log (v/u)/log ((z:ℝ)+1) + 4*h*(z:ℝ)^2/u +
      (1+log (v/u)/log 2)*
        (2*A*(((1+1/(1-s))/(1-s)^2)*(z:ℝ)^(2*(1-s)))) +
      (8/3)*B*(1+log z)^3*v^2 := by
  let f (p : ℕ) : ℝ := if p.Prime then FactorialSieve.multiplicity n h p else 0
  let M := (((1+1/(1-s))/(1-s)^2)*(z:ℝ)^(2*(1-s)))
  have hpow : 0 < 1-s := sub_pos.mpr hs1
  have mpos : 0 ≤ M := by dsimp [M]; positivity
  have zpos : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have hu : 0 < u := (sq_pos_of_pos zpos).trans_le hzu
  have lg := Real.log_natCast_nonneg z
  have local_block (a b : ℝ) (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) (tw : b ≤ 2*a) :
      intervalSum f a b ≤ ((h:ℝ)/log ((z:ℝ)+1))*log (b/a) +
        (2*h*(z:ℝ)^2)/a + (2*A*M) + (2*B*(1+log z)^3)*a^2 := by
    have raw := FactorialSieve.short_interval_from_local n h z a b A (B*a^2) s hz
      (hzu.trans ha) hab hA (mul_nonneg hB (sq_nonneg _)) hs0 hs1 (local_est a b ha hab hb tw)
    dsimp only [intervalSum,f]
    rw [← sum_filter]
    apply raw.trans
    apply le_of_eq
    dsimp only [M]
    ring
  have total := clipped_dyadic_sum f hu huv (by positivity : 0 ≤ 2*h*(z:ℝ)^2)
    (by positivity : 0 ≤ 2*A*M) (by positivity : 0 ≤ 2*B*(1+log z)^3) local_block
  dsimp only [intervalSum,f] at total
  rw [← sum_filter] at total
  apply total.trans
  apply le_of_eq
  dsimp only [M]
  ring

/-- Fixed constants for the square-root exponent pair over any whole prime
band. The input is the unconditional single-block theorem with its original
upper limit b ≤ 3a. The cover only needs b ≤ 2a. -/
theorem prime_band_sqrt_of_block (n h z : ℕ) (u v : ℝ) (hn : 0 < n)
    (hz : 1 ≤ z) (zu : (z:ℝ)^2 ≤ u) (huv : u ≤ v)
    (single : ∀ a b : ℝ, (z:ℝ)^2 ≤ a → a ≤ b → b ≤ 3*a →
      (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (FactorialSieve.multiplicity n h p:ℝ)) ≤
      (h:ℝ)*log (b/a)/log ((z:ℝ)+1) + 2*h*(z:ℝ)^2/a +
      3150*((n:ℝ)+h)^(1/3:ℝ)*(z:ℝ)^(4/3:ℝ) + 2680*a^2/(n:ℝ)*(1+log z)^3) :
    (∑ p ∈ (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (FactorialSieve.multiplicity n h p:ℝ)) ≤
      (h:ℝ)*log (v/u)/log ((z:ℝ)+1) + 4*h*(z:ℝ)^2/u +
      (1+log (v/u)/log 2)*(3150*((n:ℝ)+h)^(1/3:ℝ)*(z:ℝ)^(4/3:ℝ)) +
      (10720/3)*v^2/(n:ℝ)*(1+log z)^3 := by
  let f (p : ℕ) : ℝ := if p.Prime then FactorialSieve.multiplicity n h p else 0
  let F := 3150*((n:ℝ)+h)^(1/3:ℝ)*(z:ℝ)^(4/3:ℝ)
  let G := 2680/(n:ℝ)*(1+log z)^3
  have zpos : (0:ℝ) < z := by exact_mod_cast (show 0<z by omega)
  have hu := (sq_pos_of_pos zpos).trans_le zu
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have lg := Real.log_natCast_nonneg z
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have block (a b : ℝ) (ha : u ≤ a) (hab : a ≤ b) (_hb : b ≤ v) (tw : b ≤ 2*a) :
      intervalSum f a b ≤ ((h:ℝ)/log ((z:ℝ)+1))*log (b/a) +
        (2*h*(z:ℝ)^2)/a + F + G*a^2 := by
    dsimp only [intervalSum,f]
    rw [← sum_filter]
    apply (single a b (zu.trans ha) hab (by linarith)).trans_eq
    dsimp only [F,G]
    ring
  have total := clipped_dyadic_sum f hu huv (by positivity : 0 ≤ 2*h*(z:ℝ)^2) hF hG block
  dsimp only [intervalSum,f] at total
  rw [← sum_filter] at total
  apply total.trans_eq
  dsimp only [F,G]
  ring

end FactorialDyadic
end
end

-- Source module ReciprocalBandRates
section

/-! The power savings and allowance in the upper seventeen four-ninths sieve
bands. The sieve level has exponent just below one twelfth. -/

noncomputable section
open Filter Real
namespace ReciprocalBandRates

def c : ℝ := 4/9
def gamma : ℝ := 1/12-1/1000000

def window (n : ℕ) : ℝ := ⌊(n:ℝ)^c⌋₊

def errors (n : ℕ) (a b : ℝ) : ℝ :=
  (1+log n)^4*((n:ℝ)^(c+2*gamma-a)+(n:ℝ)^(1/3+4*gamma/3)+(n:ℝ)^(2*b-1))

theorem gamma_pos : 0 < gamma := by norm_num [gamma]

/-- A logarithmic factor of degree four is absorbed by any strict gap
in exponents, even after rounding the main scale down to an integer. -/
theorem power_rate {p d ε : ℝ} (hpd : p < d) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1+log n)^4*(n:ℝ)^p ≤ ε*(⌊(n:ℝ)^d⌋₊ : ℝ) := by
  have small := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (sub_pos.mpr hpd)).bound
    (show 0 < ε/32 by positivity)
  have hncast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (tendsto_log_atTop.comp hncast).eventually_ge_atTop 1
  have hpwr := ((tendsto_rpow_atTop hd).comp hncast).eventually_ge_atTop 2
  filter_upwards [hncast.eventually small,hlog,hpwr,eventually_ge_atTop 1] with n hs hl hp hn
  change 1 ≤ log (n:ℝ) at hl
  change 2 ≤ (n:ℝ)^d at hp
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have logbound : (log (n:ℝ))^4 ≤ (ε/32)*(n:ℝ)^(d-p) := by
    simpa only [Real.rpow_ofNat,Real.norm_of_nonneg (show 0 ≤ (log (n:ℝ))^4 by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg np.le _)] using hs
  have logfour : (1+log n)^4 ≤ 16*(log n)^4 := by
    calc _ ≤ (2*log n)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
         _ = _ := by ring
  have floorbound : (n:ℝ)^d ≤ 2*(⌊(n:ℝ)^d⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n:ℝ)^d)]
  calc
    _ ≤ (16*((ε/32)*(n:ℝ)^(d-p)))*(n:ℝ)^p := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg np.le _)
      exact logfour.trans (mul_le_mul_of_nonneg_left logbound (by norm_num))
    _ = (ε/2)*(n:ℝ)^d := by
      have eq : (n:ℝ)^(d-p)*(n:ℝ)^p = (n:ℝ)^d := by
        rw [← Real.rpow_add np, sub_add_cancel]
      linear_combination (ε/2)*eq
    _ ≤ ε*(⌊(n:ℝ)^d⌋₊ : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left floorbound he.le]

/-- Each of the three error exponents is strictly below 4/9 throughout
the upper seventeen-band range. -/
theorem rate_gaps_wide (a b : ℝ) (ha : 1/2 ≤ a) (hb : b ≤ 50009/90000) :
    c+2*gamma-a < c ∧ 1/3+4*gamma/3 < c ∧ 2*b-1 < c := by
  unfold c gamma
  constructor
  · linarith
  constructor
  · norm_num
  · linarith

/-- Multiplying the summed dyadic errors by any fixed constant gives
eventually at most ε times the integer window length. -/
theorem eventual_errors_wide (a b C ε : ℝ) (ha : 1/2 ≤ a) (hb : b ≤ 50009/90000)
    (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*errors n a b ≤ ε*window n := by
  have hgap := rate_gaps_wide a b ha hb
  have hc : 0<c := by norm_num [c]
  let η := ε/(3*(C+1))
  have hη : 0<η := by dsimp [η]; positivity
  have cap : 3*C*η ≤ ε := by
    dsimp only [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  filter_upwards [power_rate hgap.1 hc hη,power_rate hgap.2.1 hc hη,power_rate hgap.2.2 hc hη]
    with n h₁ h₂ h₃
  have hwindow : 0 ≤ window n := Nat.cast_nonneg _
  change (1+log n)^4*(n:ℝ)^_ ≤ η*window n at h₁ h₂ h₃
  have together : errors n a b ≤ 3*η*window n := by
    dsimp only [errors]
    simp only [mul_add]
    linarith only [h₁,h₂,h₃]
  calc _ ≤ C*(3*η*window n) := mul_le_mul_of_nonneg_left together hC
       _ = (3*C*η)*window n := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right cap hwindow

theorem rate_gaps (a b : ℝ) (ha : 29/54 ≤ a) (hb : b ≤ 50009/90000) :
    c+2*gamma-a < c ∧ 1/3+4*gamma/3 < c ∧ 2*b-1 < c :=
  rate_gaps_wide a b (by linarith) hb

theorem eventual_errors (a b C ε : ℝ) (ha : 29/54 ≤ a) (hb : b ≤ 50009/90000)
    (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*errors n a b ≤ ε*window n :=
  eventual_errors_wide a b C ε (by linarith) hb hC he

/-- The real endpoint and the floor in the sieve level leave the
expected main coefficient for the complete band. -/
theorem floor_sieve_main (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (hab : a ≤ b) :
    log ((n:ℝ)^b/(n:ℝ)^a) / log ((⌊(n:ℝ)^gamma⌋₊ : ℝ)+1) ≤ (b-a)/gamma := by
  have nr : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have np : 0 < (n:ℝ) := by linarith
  have lp := Real.log_pos nr
  have flo := Nat.lt_floor_add_one ((n:ℝ)^gamma)
  have logfloor := Real.log_le_log (Real.rpow_pos_of_pos np gamma) flo.le
  rw [Real.log_rpow np] at logfloor
  have gp := gamma_pos
  have prod := mul_pos gp lp
  have pos : 0 < log ((⌊(n:ℝ)^gamma⌋₊ : ℝ)+1) := prod.trans_le logfloor
  rw [log_div (Real.rpow_pos_of_pos np _).ne' (Real.rpow_pos_of_pos np _).ne',
      Real.log_rpow np,Real.log_rpow np,div_le_div_iff₀ pos gp]
  nlinarith [mul_le_mul_of_nonneg_left logfloor (sub_nonneg.mpr hab)]

/-- Exact coefficient surplus from choosing a level with a strict power saving. -/
theorem reciprocal_surplus : 1/gamma-12 = 36/249997 := by norm_num [gamma]

/-- The loss from reducing the level exponent from 1/12 to gamma uses
less than half the project's additive band allowance. -/
theorem allowance_margin (w : ℝ) (hw : w ≤ 1/500) :
    w/gamma + 1/2000000 ≤ 12*w + 1/1000000 := by
  norm_num [gamma]
  linarith

/-- An asymptotic block estimate with the three explicit errors gives the
project's exact band allowance at every sufficiently large integer start. -/
theorem band_from_errors (T : ℕ → ℝ) (a b C : ℝ) (ha : 29/54 ≤ a) (hb : b ≤ 50009/90000)
    (hw : b-a ≤ 1/500) (hC : 0 ≤ C)
    (bound : ∀ᶠ n : ℕ in atTop, T n ≤ ((b-a)/gamma)*window n + C*errors n a b) :
    ∀ᶠ n : ℕ in atTop, T n ≤ ((b-a)*12+1/1000000)*window n := by
  filter_upwards [bound,eventual_errors a b C (1/2000000) ha hb hC (by norm_num)] with n h₁ h₂
  have m := allowance_margin (b-a) hw
  have ww : 0 ≤ window n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right m ww]

/-- A band in the middle exponent-pair range ends exactly at the breakpoint,
where its allowance is also 12. Its width fits this wider margin. -/
theorem allowance_margin_wide (w : ℝ) (hw : w ≤ 1/250) :
    w/gamma + 1/4000000 ≤ 12*w + 1/1000000 := by
  norm_num [gamma]
  linarith

theorem band_from_errors_wide (T : ℕ → ℝ) (a b C : ℝ) (ha : 1/2 ≤ a) (hb : b ≤ 50009/90000)
    (hw : b-a ≤ 1/250) (hC : 0 ≤ C)
    (bound : ∀ᶠ n : ℕ in atTop, T n ≤ ((b-a)/gamma)*window n + C*errors n a b) :
    ∀ᶠ n : ℕ in atTop, T n ≤ ((b-a)*12+1/1000000)*window n := by
  filter_upwards [bound,eventual_errors_wide a b C (1/4000000) ha hb hC (by norm_num)] with n h₁ h₂
  have m := allowance_margin_wide (b-a) hw
  have ww : 0 ≤ window n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right m ww]

end ReciprocalBandRates
end
end


section
noncomputable section
open Finset Real Filter
open scoped Classical

set_option maxHeartbeats 800000 in
private lemma erdos420_unit_band_h2 :
    OMA.R_Erdos420_erdos_420_variants_pow_four_ninths_R1_H2_R2_H1_R1.H2 := by
  intro η hη
  let g : ℝ := 1 / (12 + η / 2)
  have hg_pos : 0 < g := by dsimp [g]; positivity
  have hg_lt : g < 1 / 12 := by
    dsimp [g]
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have hg_inv : 1 / g = 12 + η / 2 := by dsimp [g]; rw [one_div_one_div]
  have he1 : (4 / 9 : ℝ) + 2 * g - 29 / 54 < 4 / 9 := by linarith
  have he2 : (1 / 3 : ℝ) + 4 * g / 3 < 4 / 9 := by linarith
  have he3 : 2 * (50009 / 90000 : ℝ) - 1 < 4 / 9 := by norm_num
  have hc49 : (0 : ℝ) < 4 / 9 := by norm_num
  have hε : 0 < η / 38000 := by positivity
  have hp1 := ReciprocalBandRates.power_rate he1 hc49 hε
  have hp2 := ReciprocalBandRates.power_rate he2 hc49 hε
  have hp3 := ReciprocalBandRates.power_rate he3 hc49 hε
  have hlog1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hp1, hp2, hp3, hlog1, eventually_ge_atTop (3 : ℕ)] with n h1 h2 h3 hln hn3
  dsimp only
  intro j hj32 hj48 s hs_lo hs_hi
  have hn_pos : 0 < n := by omega
  have hX1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hXp : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  let h : ℕ := ⌊(n : ℝ) ^ (4 / 9 : ℝ)⌋₊
  let z : ℕ := ⌊(n : ℝ) ^ g⌋₊
  let u : ℝ := Real.exp s
  let v : ℝ := Real.exp (s + 1)
  have hz1 : 1 ≤ z := Nat.floor_pos.mpr (Real.one_le_rpow hX1 hg_pos.le)
  have hz_le : (z : ℝ) ≤ (n : ℝ) ^ g := Nat.floor_le (by positivity)
  have hh_le : (h : ℝ) ≤ (n : ℝ) ^ (4 / 9 : ℝ) := Nat.floor_le (by positivity)
  have hh_le_n : (h : ℝ) ≤ (n : ℝ) :=
    hh_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (4 / 9 : ℝ) ≤ 1))
  have hz_le_n : (z : ℝ) ≤ (n : ℝ) :=
    hz_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : g ≤ 1))
  have hedge_lo : (29 / 54 : ℝ) ≤ ((if j ≤ 16 then 4/9 + j*(77/162-4/9)/16
      else if j ≤ 32 then 77/162 + ((j-16 : ℕ) : ℚ)*(29/54-77/162)/16
      else 29/54 + ((j-32 : ℕ) : ℚ)*(50009/90000-29/54)/16 : ℚ) : ℝ) := by
    have hq : (29 / 54 : ℚ) ≤ (if j ≤ 16 then 4/9 + j*(77/162-4/9)/16
        else if j ≤ 32 then 77/162 + ((j-16 : ℕ) : ℚ)*(29/54-77/162)/16
        else 29/54 + ((j-32 : ℕ) : ℚ)*(50009/90000-29/54)/16 : ℚ) := by
      interval_cases j <;> norm_num
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq
  have hedge_hi : ((if j + 1 ≤ 16 then 4/9 + ((j + 1 : ℕ) : ℚ)*(77/162-4/9)/16
      else if j + 1 ≤ 32 then 77/162 + ((j + 1 - 16 : ℕ) : ℚ)*(29/54-77/162)/16
      else 29/54 + ((j + 1 - 32 : ℕ) : ℚ)*(50009/90000-29/54)/16 : ℚ) : ℝ) ≤ (50009 / 90000 : ℝ) := by
    have hq : (if j + 1 ≤ 16 then 4/9 + ((j + 1 : ℕ) : ℚ)*(77/162-4/9)/16
        else if j + 1 ≤ 32 then 77/162 + ((j + 1 - 16 : ℕ) : ℚ)*(29/54-77/162)/16
        else 29/54 + ((j + 1 - 32 : ℕ) : ℚ)*(50009/90000-29/54)/16 : ℚ) ≤ (50009 / 90000 : ℚ) := by
      interval_cases j <;> norm_num
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq
  have hs_lo' : (29 / 54 : ℝ) * Real.log (n : ℝ) ≤ s :=
    (mul_le_mul_of_nonneg_right hedge_lo hlog_pos.le).trans hs_lo
  have hs_hi' : s ≤ (50009 / 90000 : ℝ) * Real.log (n : ℝ) :=
    hs_hi.trans (mul_le_mul_of_nonneg_right hedge_hi hlog_pos.le)
  have hu_lo : (n : ℝ) ^ (29 / 54 : ℝ) ≤ u := by
    dsimp [u]
    rw [Real.rpow_def_of_pos hXp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hu_hi : u ≤ (n : ℝ) ^ (50009 / 90000 : ℝ) := by
    dsimp [u]
    rw [Real.rpow_def_of_pos hXp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hzu : (z : ℝ) ^ 2 ≤ u := by
    calc (z : ℝ) ^ 2 ≤ ((n : ℝ) ^ g) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le 2
      _ = (n : ℝ) ^ (2 * g) := by rw [← Real.rpow_mul_natCast hXp.le]; ring_nf
      _ ≤ (n : ℝ) ^ (29 / 54 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ ≤ u := hu_lo
  have huv : u ≤ v := Real.exp_le_exp.mpr (by linarith)
  have h3u : v ≤ 3 * u := by
    dsimp [u, v]
    rw [Real.exp_add]
    have he1_lt : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos s]
  have hvu_log : Real.log (v / u) = 1 := by
    dsimp [u, v]
    rw [← Real.exp_sub, show s + 1 - s = 1 by ring, Real.log_exp]
  have hcard := FactorialFourier.hit_card_le n h u v (Real.exp_pos s).le
    (((Finset.range h).sigma (fun i => (n + i + 1).primeFactors.filter (fun p : ℕ =>
      (n : ℝ) ^ (4 / 9 : ℝ) < p ∧ (p : ℝ) ≤ (n : ℝ) ^ (5 / 9 + 1 / 10000 : ℝ)))).filter
      (fun w => s < Real.log (w.2 : ℝ) ∧ Real.log (w.2 : ℝ) ≤ s + 1)) (by
        intro w hw
        obtain ⟨hmem, hlo, hhi⟩ := Finset.mem_filter.mp hw
        obtain ⟨hi, hp⟩ := Finset.mem_sigma.mp hmem
        have hp_pf := (Finset.mem_filter.mp hp).1
        have hp_pr : w.2.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_pos : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast hp_pr.pos
        refine ⟨Finset.mem_range.mp hi, hp_pr, Nat.dvd_of_mem_primeFactors hp_pf, ?_, ?_⟩
        · dsimp [u]; rw [← Real.exp_log hp_pos]; exact Real.exp_lt_exp.mpr hlo
        · dsimp [v]; rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hhi)
  have hblk := FactorialFourier.prime_block_sqrt n h z u v hn_pos hz1 hzu huv h3u
  rw [hvu_log, mul_one] at hblk
  have hmain : (h : ℝ) / Real.log ((z : ℝ) + 1) ≤ (12 + η / 2) * (h : ℝ) / Real.log (n : ℝ) := by
    have hfl : (n : ℝ) ^ g < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlg : g * Real.log (n : ℝ) ≤ Real.log ((z : ℝ) + 1) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hXp g) hfl.le
      rwa [Real.log_rpow hXp] at this
    have hpos_z : 0 < Real.log ((z : ℝ) + 1) := (mul_pos hg_pos hlog_pos).trans_le hlg
    calc (h : ℝ) / Real.log ((z : ℝ) + 1)
        ≤ (h : ℝ) / (g * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hg_pos hlog_pos) hlg
      _ = (1 / g) * (h : ℝ) / Real.log (n : ℝ) := by field_simp [hg_pos.ne', hlog_pos.ne']
      _ = (12 + η / 2) * (h : ℝ) / Real.log (n : ℝ) := by rw [hg_inv]
  have ht1 : 2 * (h : ℝ) * (z : ℝ) ^ 2 / u ≤ 2 * (n : ℝ) ^ ((4 / 9 : ℝ) + 2 * g - 29 / 54) := by
    have hnum : (h : ℝ) * (z : ℝ) ^ 2 ≤ (n : ℝ) ^ (4 / 9 : ℝ) * (n : ℝ) ^ (2 * g) := by
      have hz2 : (z : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * g) := by
        calc (z : ℝ) ^ 2 ≤ ((n : ℝ) ^ g) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le 2
          _ = (n : ℝ) ^ (2 * g) := by rw [← Real.rpow_mul_natCast hXp.le]; ring_nf
      exact mul_le_mul hh_le hz2 (by positivity) (by positivity)
    calc 2 * (h : ℝ) * (z : ℝ) ^ 2 / u
        ≤ 2 * ((n : ℝ) ^ (4 / 9 : ℝ) * (n : ℝ) ^ (2 * g)) / (n : ℝ) ^ (29 / 54 : ℝ) := by
          rw [mul_assoc]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
            (Real.rpow_pos_of_pos hXp _) hu_lo
      _ = 2 * (n : ℝ) ^ ((4 / 9 : ℝ) + 2 * g - 29 / 54) := by
          rw [mul_div_assoc, ← Real.rpow_add hXp, ← Real.rpow_sub hXp]
  have ht2 : 3150 * ((n : ℝ) + (h : ℝ)) ^ (1 / 3 : ℝ) * (z : ℝ) ^ (4 / 3 : ℝ) ≤
      6300 * (n : ℝ) ^ ((1 / 3 : ℝ) + 4 * g / 3) := by
    have hnh : ((n : ℝ) + (h : ℝ)) ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc ((n : ℝ) + (h : ℝ)) ^ (1 / 3 : ℝ)
          ≤ (2 * (n : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hXp.le
        _ ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hzg : (z : ℝ) ^ (4 / 3 : ℝ) ≤ (n : ℝ) ^ (4 * g / 3) := by
      calc (z : ℝ) ^ (4 / 3 : ℝ)
          ≤ ((n : ℝ) ^ g) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hz_le (by norm_num)
        _ = (n : ℝ) ^ (4 * g / 3) := by rw [← Real.rpow_mul hXp.le]; ring_nf
    calc 3150 * ((n : ℝ) + (h : ℝ)) ^ (1 / 3 : ℝ) * (z : ℝ) ^ (4 / 3 : ℝ)
        ≤ 3150 * (2 * (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (4 * g / 3) := by
          gcongr
      _ = 6300 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (4 * g / 3)) := by ring
      _ = 6300 * (n : ℝ) ^ ((1 / 3 : ℝ) + 4 * g / 3) := by rw [← Real.rpow_add hXp]
  have ht3 : 2680 * u ^ 2 / (n : ℝ) * (1 + Real.log (z : ℝ)) ^ 3 ≤
      2680 * (1 + Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (2 * (50009 / 90000 : ℝ) - 1) := by
    have hu2 : u ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (2 * (50009 / 90000 : ℝ) - 1) := by
      calc u ^ 2 / (n : ℝ)
          ≤ ((n : ℝ) ^ (50009 / 90000 : ℝ)) ^ 2 / (n : ℝ) := by
            gcongr
        _ = (n : ℝ) ^ (2 * (50009 / 90000 : ℝ)) / (n : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_mul_natCast hXp.le, Real.rpow_one]; ring_nf
        _ = (n : ℝ) ^ (2 * (50009 / 90000 : ℝ) - 1) := by rw [← Real.rpow_sub hXp]
    have hlogz : 1 + Real.log (z : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
      linarith [Real.log_le_log hz_pos hz_le_n]
    have hlogz0 : 0 ≤ 1 + Real.log (z : ℝ) := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      linarith [Real.log_nonneg this]
    calc 2680 * u ^ 2 / (n : ℝ) * (1 + Real.log (z : ℝ)) ^ 3
        = 2680 * (u ^ 2 / (n : ℝ)) * (1 + Real.log (z : ℝ)) ^ 3 := by ring
      _ ≤ 2680 * (n : ℝ) ^ (2 * (50009 / 90000 : ℝ) - 1) * (1 + Real.log (n : ℝ)) ^ 3 := by
          gcongr
      _ = 2680 * (1 + Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ (2 * (50009 / 90000 : ℝ) - 1) := by ring
  have habsorb : ∀ (A : ℝ) (α : ℝ), 0 ≤ A → A ≤ 6300 →
      (1 + Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ α ≤ (η / 38000) * (h : ℝ) →
      A * (1 + Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ α ≤ (η / 6) * (h : ℝ) / Real.log (n : ℝ) := by
    intro A α hA0 hAle hpr
    rw [le_div_iff₀ hlog_pos]
    have hlog_le : Real.log (n : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
    have h1 : A * (1 + Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ α * Real.log (n : ℝ) ≤
        A * ((1 + Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ α) := by
      have hpow : (1 + Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 4 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hXp.le α)
      have hmul2 := mul_le_mul_of_nonneg_left hmul hA0
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul2
    have h2 : A * ((1 + Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ α) ≤ (η / 6) * (h : ℝ) := by
      calc A * ((1 + Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ α)
          ≤ 6300 * ((η / 38000) * (h : ℝ)) :=
            mul_le_mul hAle hpr (by positivity) (by norm_num)
        _ ≤ (η / 6) * (h : ℝ) := by
            rw [← mul_assoc]
            have : (6300 : ℝ) * (η / 38000) ≤ η / 6 := by linarith
            exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg h)
    exact h1.trans h2
  have h1c : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 3 := one_le_pow₀ h1log
  have he1' : 2 * (h : ℝ) * (z : ℝ) ^ 2 / u ≤ (η / 6) * (h : ℝ) / Real.log (n : ℝ) := by
    have hle : 2 * (n : ℝ) ^ ((4 / 9 : ℝ) + 2 * g - 29 / 54) ≤
        2 * (1 + Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ ((4 / 9 : ℝ) + 2 * g - 29 / 54) := by
      nlinarith [Real.rpow_nonneg hXp.le ((4 / 9 : ℝ) + 2 * g - 29 / 54)]
    exact ht1.trans (hle.trans (habsorb 2 _ (by norm_num) (by norm_num) h1))
  have he2' : 3150 * ((n : ℝ) + (h : ℝ)) ^ (1 / 3 : ℝ) * (z : ℝ) ^ (4 / 3 : ℝ) ≤
      (η / 6) * (h : ℝ) / Real.log (n : ℝ) := by
    have hle : 6300 * (n : ℝ) ^ ((1 / 3 : ℝ) + 4 * g / 3) ≤
        6300 * (1 + Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ ((1 / 3 : ℝ) + 4 * g / 3) := by
      nlinarith [Real.rpow_nonneg hXp.le ((1 / 3 : ℝ) + 4 * g / 3)]
    exact ht2.trans (hle.trans (habsorb 6300 _ (by norm_num) (by norm_num) h2))
  have he3' : 2680 * u ^ 2 / (n : ℝ) * (1 + Real.log (z : ℝ)) ^ 3 ≤
      (η / 6) * (h : ℝ) / Real.log (n : ℝ) :=
    ht3.trans (habsorb 2680 _ (by norm_num) (by norm_num) h3)
  have htot := hcard.trans hblk
  have hsum : (12 + η / 2) * (h : ℝ) / Real.log (n : ℝ) +
      (η / 6) * (h : ℝ) / Real.log (n : ℝ) +
      (η / 6) * (h : ℝ) / Real.log (n : ℝ) +
      (η / 6) * (h : ℝ) / Real.log (n : ℝ) = (12 + η) * (h : ℝ) / Real.log (n : ℝ) := by ring
  linarith

end
end

-- Step extraction from proofs/Erdos420.erdos_420.variants.pow_four_ninths.R1.H2.R2.H1.lean.
theorem OMA.solution :
    OMA.R_Erdos420_erdos_420_variants_pow_four_ninths_R1_H2_R2_H1_R1.H2 :=
  erdos420_unit_band_h2

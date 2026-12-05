import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
For a unitary perfect number coprime to 3, at least 2000 odd primes divide
the number exactly once. Consequently its 2-adic valuation is at least
2000 and the number is greater than 10^7894.

The balance equation bounds how many distinct simple primes q can have
p dividing q+1, for each odd prime p. The finite tables attach integer
weights to these divisibilities. A four-part subdivision
bounds each logarithm using four rational upper sums, and the squared
prime powers beyond each cutoff are bounded by an explicit telescoping sum.
All lists and numerical inequalities are verified by the kernel.

The two remaining hypotheses bound the count of repeated primes, and the
count of simple primes for each fixed repeated-prime count. The fixed
prime-count finiteness theorem of Subbarao and Warren then applies.
-/

namespace NoThreeCount

private def scale : ℕ := 1000000000000
private def upper (y : ℕ) : ℕ := scale / y + 1
private def logCost (y : ℕ) : ℕ :=
  upper (4*y) + upper (4*y+1) + upper (4*y+2) + upper (4*y+3)

theorem upper_spec {y : ℕ} (hy : 0 < y) :
    (scale : ℝ)/(y:ℝ) ≤ upper y := by
  have h := Nat.lt_mul_div_succ scale hy
  unfold upper
  apply (div_le_iff₀ (by exact_mod_cast hy : (0:ℝ)<y)).mpr
  exact_mod_cast (by simpa [Nat.mul_comm] using h.le : scale ≤ (scale / y + 1) * y)

theorem logCost_spec {y : ℕ} (hy : 0 < y) :
    (scale:ℝ) * Real.log (1 + 1/(y:ℝ)) ≤ logCost y := by
  have yp : (0:ℝ) < y := by exact_mod_cast hy
  let t : ℝ := 4 * (y:ℝ)
  have tp : 0 < t := by dsimp [t]; positivity
  have eq : 1+1/(y:ℝ) =
      ((t+1)/t)*((t+2)/(t+1))*((t+3)/(t+2))*((t+4)/(t+3)) := by
    dsimp [t]
    field_simp
    <;> ring
  have step (x : ℝ) (hx : 0<x) : Real.log ((x+1)/x) ≤ 1/x := by
    have h := Real.log_le_sub_one_of_pos (show 0<(x+1)/x by positivity)
    have e : (x+1)/x-1 = 1/x := by field_simp; ring
    linarith
  rw [eq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have h0 := step t tp
  have h1 := step (t+1) (by positivity)
  have h2 := step (t+2) (by positivity)
  have h3 := step (t+3) (by positivity)
  rw [show t+1+1=t+2 by ring] at h1
  rw [show t+2+1=t+3 by ring] at h2
  rw [show t+3+1=t+4 by ring] at h3
  have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h0 h1) h2) h3)
    (show (0:ℝ) ≤ scale by positivity)
  simp only [mul_add, ← div_eq_mul_one_div] at h
  have u0 := upper_spec (y := 4*y) (by omega)
  have u1 := upper_spec (y := 4*y+1) (by omega)
  have u2 := upper_spec (y := 4*y+2) (by omega)
  have u3 := upper_spec (y := 4*y+3) (by omega)
  push_cast at u0 u1 u2 u3
  dsimp [t] at h ⊢
  unfold logCost
  push_cast
  linarith

theorem invSq_tail (s : Finset ℕ) : ∀ X : ℕ, 2 ≤ X → (∀ p ∈ s, X ≤ p) →
    ∑ p ∈ s, (1:ℝ)/(p:ℝ)^2 ≤ 1/((X:ℝ)-1) := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro X hx _
    simp only [Finset.sum_empty]
    positivity [show (1:ℝ) < X by exact_mod_cast (by omega : 1<X)]
  | insert p s hmin ih =>
    intro X hx h
    have xp := h p (Finset.mem_insert_self p s)
    have hs (q) (hq : q ∈ s) : p+1 ≤ q := hmin q hq
    have htail := ih (p+1) (by omega) hs
    push_cast at htail
    rw [add_sub_cancel_right] at htail
    have hp : (1:ℝ) < p := by exact_mod_cast (by omega : 1<p)
    have hX : (1:ℝ) < X := by exact_mod_cast (by omega : 1<X)
    have hstep : 1/(p:ℝ)^2+1/(p:ℝ) ≤ 1/((p:ℝ)-1) := by
      field_simp [show (0:ℝ)<(p:ℝ)-1 by linarith, show (0:ℝ)<p by linarith]
      nlinarith
    have mono : 1/((p:ℝ)-1) ≤ 1/((X:ℝ)-1) :=
      one_div_le_one_div_of_le (by linarith) (sub_le_sub_right (by exact_mod_cast xp) 1)
    rw [Finset.sum_insert (fun mem ↦ lt_irrefl p (hmin p mem))]
    linarith

end NoThreeCount

namespace NoThreeCount

private structure Table where
  depth : ℕ
  blocked : List ℕ
  fourth : List ℕ
  rates : List (ℕ × ℕ × ℕ)
  deriving Repr

private def Table.cut (c : Table) : ℕ := 2 ^ c.depth

private def fees (q : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p,_,w) :: l => (if (q+1)%p=0 then w else 0) + fees q l

private def capacity : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_,k,w) :: l => k*w + capacity l

private def wheel : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

private def candidate (p : ℕ) : Bool :=
  if p ≤ 251 then p.minFac == p else p.gcd wheel == 1

theorem candidate_prime {p : ℕ} (hp : p.Prime) : candidate p = true := by
  unfold candidate
  split
  · simp [hp.minFac_eq]
  next high =>
    have dvd : wheel ∣ (251).factorial := by decide +kernel
    have cop : p.Coprime wheel := hp.coprime_iff_not_dvd.mpr (fun h ↦
      high ((hp.dvd_factorial.mp (h.trans dvd))))
    simpa using cop

private def Table.cost (c : Table) (p : ℕ) : ℕ :=
  if 5 ≤ p ∧ candidate p = true then
    let rep := logCost (if p ∈ c.fourth then p^4 else p^2)
    if p % 3 = 1 ∧ p ∉ c.blocked then
      max rep (logCost p - (upper c.cut + fees p c.rates))
    else rep
  else 0

private def block (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => f lo
  | k+1 => block f lo k + block f (lo+2^k) k

theorem block_spec (f : ℕ → ℕ) (k lo : ℕ) :
    block f lo k = ∑ i ∈ Finset.range (2^k), f (lo+i) := by
  induction k generalizing lo with
  | zero => simp [block]
  | succ k ih =>
    rw [block, pow_succ, Nat.mul_two, Finset.sum_range_add, ih, ih]
    simp only [Nat.add_assoc]

private def Table.budget (c : Table) (a K : ℕ) : ℕ :=
  upper (2^a) + upper (c.cut-1) + block c.cost 0 c.depth + K * upper c.cut + capacity c.rates

end NoThreeCount

namespace NoThreeCount
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 fact2_eq)

private def oddSupport (n : ℕ) := n.primeFactors.erase 2
private def simples (n : ℕ) := (oddSupport n).filter (fun q ↦ n.factorization q = 1)

theorem source_count {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (odd : p≠2) :
    ((simples n).filter (fun q ↦ (q+1)%p=0)).card ≤ n.factorization p := by
  let U := (simples n).filter (fun q ↦ (q+1)%p=0)
  have spec {q} (hq : q ∈ U) : q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ p ∣ q+1 := by
    obtain ⟨mem, d⟩ := Finset.mem_filter.mp hq
    obtain ⟨mem, f⟩ := Finset.mem_filter.mp mem
    exact ⟨Finset.mem_of_mem_erase mem, f, Nat.dvd_of_mod_eq_zero d⟩
  have div : p^U.card ∣ 2*n := by
    rw [← prod_eq_two_mul h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun q hq ↦ ?_)).trans
      (Finset.prod_dvd_prod_of_subset U n.primeFactors (fun q ↦ 1+q^n.factorization q)
        (fun q hq ↦ (spec hq).1))
    simpa [(spec hq).2.1, Nat.add_comm] using (spec hq).2.2
  exact (pp.pow_dvd_iff_le_factorization h.2.ne').mp (((cop2 pp odd).pow_left _).dvd_of_dvd_mul_left div)

theorem sum_fees {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (l : List (ℕ × ℕ × ℕ))
    (hc : ∀ r ∈ l, r.1.Prime ∧ r.1≠2 ∧ n.factorization r.1 ≤ r.2.1) :
    ∑ q ∈ simples n, fees q l ≤ capacity l := by
  induction l with
  | nil => simp [fees,capacity]
  | cons r l ih =>
    obtain ⟨p,k,w⟩ := r
    obtain ⟨pp,odd,bound⟩ := hc _ (List.mem_cons_self)
    have hcap := (source_count h pp odd).trans bound
    have hs := ih (fun x hx ↦ hc _ (List.mem_cons_of_mem _ hx))
    simp only [fees,capacity,Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right w hcap) hs

theorem log_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    Real.log 2 = Real.log (1+1/(2:ℝ)^n.factorization 2) +
      ∑ p ∈ oddSupport n, Real.log (1+1/(p:ℝ)^n.factorization p) := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have nz (p) (hp : p ∈ n.primeFactors) : ((p:ℝ)^n.factorization p) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (nz p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE,hN,mul_div_assoc,div_self (Nat.cast_ne_zero.mpr hn),mul_one]
  apply_fun Real.log at key
  rw [Real.log_prod (fun p _ ↦ by positivity), ← Finset.add_sum_erase _ _ h2pf] at key
  exact key.symm

end NoThreeCount

namespace NoThreeCount

private structure Valid (n : ℕ) (c : Table) : Prop where
  blocked : ∀ p ∈ c.blocked, n.factorization p ≠ 1
  fourth : ∀ p ∈ c.fourth, p ∈ n.primeFactors → 4 ≤ n.factorization p
  rates : ∀ r ∈ c.rates, r.1.Prime ∧ r.1 ≠ 2 ∧ n.factorization r.1 ≤ r.2.1

private def flat (c : Table) (n p : ℕ) :=
  if n.factorization p = 1 then upper c.cut + fees p c.rates else 0

theorem log_inv_mono {p z : ℕ} (hz : 0 < z) (le : z ≤ p) :
    (scale:ℝ)*Real.log (1+1/(p:ℝ)) ≤ logCost z := by
  have inv := one_div_le_one_div_of_le (by exact_mod_cast hz : (0:ℝ) < z)
    (by exact_mod_cast le : (z:ℝ) ≤ p)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)).trans
    (logCost_spec hz)

theorem log_loose {m : ℕ} (hm : 0 < m) :
    (scale:ℝ)*Real.log (1+1/(m:ℝ)) ≤ (scale:ℝ)/(m:ℝ) := by
  have h0 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+1/(m:ℝ) by positivity)
  rw [add_sub_cancel_left] at h0
  simpa only [← div_eq_mul_one_div] using mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ scale by positivity)

theorem point_bound {c : Table} {n p : ℕ} (v : Valid n c)
    (hmem : p ∈ n.primeFactors) (hp : 5 ≤ p) (hmod : n.factorization p = 1 → p%3=1)
    (hX : 2 ≤ c.cut) :
    (scale:ℝ)*Real.log (1+1/(p:ℝ)^n.factorization p) ≤ 
      (if p < c.cut then (c.cost p:ℝ) else 0) + (flat c n p:ℝ) +
        (if c.cut ≤ p then (scale:ℝ)/(p:ℝ)^2 else 0) := by
  let e := n.factorization p
  have he := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hmem
  have pp := Nat.prime_of_mem_primeFactors hmem
  have ppos : 0 < p := by omega
  by_cases low : p < c.cut
  · simp only [if_pos low,if_neg (not_le_of_gt low),add_zero]
    by_cases se : n.factorization p = 1
    · have notblocked : p ∉ c.blocked := fun hb ↦ v.blocked p hb se
      have price : logCost p ≤ c.cost p+flat c n p := by
        simp only [Table.cost,if_pos (And.intro hp (candidate_prime pp)),if_pos (And.intro (hmod se) notblocked),flat,if_pos se]
        omega
      rw [se,pow_one]
      exact (logCost_spec ppos).trans (by exact_mod_cast price)
    · have e2 : 2 ≤ n.factorization p := by omega
      let y := if p ∈ c.fourth then p^4 else p^2
      have yp : 0 < y := by dsimp [y]; split <;> positivity
      have yp_le : y ≤ p^n.factorization p := by
        dsimp [y]
        split
        next yes => exact Nat.pow_le_pow_right ppos (v.fourth p yes hmem)
        next _ => exact Nat.pow_le_pow_right ppos e2
      have price : logCost y ≤ c.cost p := by
        unfold Table.cost
        simp only [if_pos (And.intro hp (candidate_prime pp))]
        split
        · exact le_max_left _ _
        · exact le_rfl
      have small := log_inv_mono yp yp_le
      push_cast at small
      have bound : (logCost y:ℝ) ≤ (c.cost p:ℝ) := by exact_mod_cast price
      exact small.trans (bound.trans (le_add_of_nonneg_right (by positivity)))
  · have large := Nat.le_of_not_gt low
    simp only [if_neg low,if_pos large,zero_add]
    have small := log_loose (pow_pos ppos (n.factorization p))
    push_cast at small
    by_cases se : n.factorization p = 1
    · rw [se,pow_one] at small ⊢
      have rat := div_le_div_of_nonneg_left (show (0:ℝ) ≤ scale by positivity)
        (show (0:ℝ) < c.cut by exact_mod_cast (by omega : 0 < c.cut))
        (by exact_mod_cast large : (c.cut:ℝ) ≤ p)
      have u := upper_spec (y := c.cut) (by omega)
      simp only [flat,if_pos se,Nat.cast_add]
      linarith [show (0:ℝ) ≤ (scale:ℝ)/(p:ℝ)^2 by positivity,
        show (0:ℝ) ≤ fees p c.rates by positivity]
    · have big : p^2 ≤ p^n.factorization p := Nat.pow_le_pow_right ppos (by omega)
      have rat := div_le_div_of_nonneg_left (show (0:ℝ) ≤ scale by positivity)
        (show (0:ℝ) < (p:ℝ)^2 by positivity) (by exact_mod_cast big : (p:ℝ)^2 ≤ (p:ℝ)^n.factorization p)
      simp only [flat,if_neg se,Nat.cast_zero,zero_add]
      exact small.trans rat

end NoThreeCount

namespace NoThreeCount

theorem aggregate {c : Table} {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (valid : Valid n c)
    (h3 : ¬ 3 ∣ n) (mod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p=1 → p%3=1)
    (cut : 2 ≤ c.cut) :
    ∑ p ∈ oddSupport n, (scale:ℝ)*Real.log (1+1/(p:ℝ)^n.factorization p) ≤ 
      (block c.cost 0 c.depth:ℝ) + ((simples n).card * upper c.cut + capacity c.rates : ℕ) +
        (upper (c.cut-1):ℝ) := by
  let O := oddSupport n
  have per (p) (hp : p ∈ O) := by
    have mem := Finset.mem_of_mem_erase hp
    have prm := Nat.prime_of_mem_primeFactors mem
    have odd := Finset.ne_of_mem_erase hp
    have neq : p ≠ 3 := fun eq ↦ h3 (eq ▸ Nat.dvd_of_mem_primeFactors mem)
    have min5 : 5 ≤ p := by
      by_contra! lt
      interval_cases p <;> norm_num at *
    exact point_bound valid mem min5 (mod3 p mem odd) cut
  have all := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib] at all
  have low : (∑ p ∈ O, if p < c.cut then (c.cost p:ℝ) else 0) ≤ block c.cost 0 c.depth := by
    rw [← Finset.sum_filter, block_spec]
    simp only [Nat.zero_add]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro _ _ _
      positivity
  have payment : ∑ p ∈ O, flat c n p = (simples n).card * upper c.cut + ∑ p ∈ simples n, fees p c.rates := by
    simp only [flat,← Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    rfl
  have flatbound : ∑ p ∈ O, (flat c n p:ℝ) ≤ 
      ((simples n).card * upper c.cut + capacity c.rates : ℕ) := by
    exact_mod_cast (payment.le.trans (Nat.add_le_add_left (sum_fees h c.rates valid.rates) _))
  have tail : (∑ p ∈ O, if c.cut ≤ p then (scale:ℝ)/(p:ℝ)^2 else 0) ≤ upper (c.cut-1) := by
    rw [← Finset.sum_filter]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    have total := invSq_tail (O.filter (fun p ↦ c.cut ≤ p)) c.cut cut (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    simp only [one_div] at total
    have ub := upper_spec (y := c.cut-1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ c.cut),Nat.cast_one] at ub
    exact (mul_le_mul_of_nonneg_left total (by positivity)).trans (by simpa [div_eq_mul_inv] using ub)
  exact all.trans (add_le_add (add_le_add low flatbound) tail)

theorem certify {c : Table} {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (v : Valid n c)
    (h3 : ¬ 3 ∣ n) (mod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p=1 → p%3=1)
    (cut : 2 ≤ c.cut) (ha : a ≤ n.factorization 2) (budget : c.budget a K ≤ 693147180300) :
    K < (simples n).card := by
  by_contra! hc
  have bound := aggregate h v h3 mod3 cut
  have oddlog := log_balance h
  have identity := congrArg (fun x : ℝ ↦ (scale:ℝ)*x) oddlog
  rw [mul_add,Finset.mul_sum] at identity
  have t := log_loose (pow_pos (by decide : 0 < 2) (n.factorization 2))
  push_cast at t
  have expo : (2:ℝ)^a ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha
  have inv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ scale by positivity) (show (0:ℝ) < 2^a by positivity) expo
  have fee := upper_spec (y := 2^a) (by positivity)
  push_cast at fee
  have hc' := Nat.mul_le_mul_right (upper c.cut) hc
  unfold Table.budget at budget
  have ib : (scale:ℝ)*Real.log 2 ≤ 693147180300 := by
    push_cast at bound
    have b : ((upper (2^a) + upper (c.cut-1) + block c.cost 0 c.depth + K * upper c.cut + capacity c.rates : ℕ) : ℝ)
 ≤ 693147180300 := by exact_mod_cast budget
    have cmp : ((simples n).card:ℝ)*upper c.cut ≤ (K:ℝ)*upper c.cut := by exact_mod_cast hc'
    push_cast at b
    linarith
  norm_num [scale] at ib
  linarith [Real.log_two_gt_d9]

end NoThreeCount

namespace NoThreeCount
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq branch_none)

theorem repeated_spec {n : ℕ} (hn : n≠0) :
    ∀ p, p ∈ (n.primeFactors.filter (fun p ↦ p≠2 ∧ p^2 ∣ n)) ↔
      p.Prime ∧ p≠2 ∧ p^2 ∣ n := by
  intro p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨mem,ne,sq⟩
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne,sq⟩
  · rintro ⟨hp,ne,sq⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn⟩,ne,sq⟩

theorem count_le_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (simples n).card ≤ n.factorization 2+1 := by
  have all := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
  rw [Finset.filter_ne', ← fact2_eq] at all
  exact (Finset.card_filter_le ..).trans all

theorem spread {P : Finset ℕ} : ∀ y : ℕ, y%6=1 → (∀ p ∈ P, y ≤ p ∧ p%6=1) →
    ∏ i ∈ Finset.range P.card, (y+6*i) ≤ ∏ p ∈ P,p := by
  induction P using Finset.induction_on_min with
  | empty => simp
  | insert p s min ih =>
    intro y rem mem
    have yp := mem p (Finset.mem_insert_self p s)
    have gap q (hq : q ∈ s) : y+6 ≤ q ∧ q%6=1 := by
      have a := mem q (Finset.mem_insert_of_mem hq)
      have b := min q hq
      omega
    have step := ih (y+6) (by omega) gap
    have ne : p ∉ s := fun h ↦ lt_irrefl p (min p h)
    rw [Finset.card_insert_of_notMem ne,Finset.prod_range_succ',Finset.prod_insert ne]
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [Nat.mul_comm _ y]
    apply Nat.mul_le_mul yp.1
    have eq (i : ℕ) : y+6*(i+1) = y+6+6*i := by ring
    simpa only [eq] using step


private def progressionProduct (y : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => progressionProduct y k * (y+6*k)

private theorem progression_eq (y k : ℕ) :
    ∏ i ∈ Finset.range k, (y+6*i) = progressionProduct y k := by
  induction k with
  | zero => simp [progressionProduct]
  | succ k ih => rw [Finset.prod_range_succ,ih,progressionProduct]

set_option maxRecDepth 10000 in
private theorem digits : 10^7894 < 2^2000 * progressionProduct 7 2000 := by decide +kernel

set_option maxRecDepth 10000 in
theorem size_from_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (count : 2000 ≤ (simples n).card) : 2000 ≤ n.factorization 2 ∧ 10^7894 < n := by
  obtain ⟨even,_,mod3,_⟩ := branch_none h (repeated_spec h.2.ne') h3
  rw [← fact2_eq] at even
  have hc := count_le_two h
  have a : 2000 ≤ n.factorization 2 := by omega
  have mem {p} (hm : p ∈ simples n) : p ∈ n.primeFactors ∧ p≠2 ∧ n.factorization p=1 :=
    ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1,
      Finset.ne_of_mem_erase (Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2⟩
  have inside p (hp : p ∈ simples n) : 7 ≤ p ∧ p%6=1 := by
    obtain ⟨m,ne,e⟩ := mem hp
    have pp := Nat.prime_of_mem_primeFactors m
    have zr := mod3 p m ne e
    have od := pp.odd_of_ne_two ne
    have : p%2=1 := Nat.odd_iff.mp od
    have := pp.two_le
    omega
  have packing := spread 7 (by decide) inside
  have pre : (∏ i ∈ Finset.range 2000, (7+6*i)) ≤ ∏ i ∈ Finset.range (simples n).card, (7+6*i) := by
    apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono count)
    · exact fun _ _ ↦ Nat.zero_le _
    · exact fun _ _ _ ↦ by omega
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have ident := prod_primeFactors_pow_self h.2.ne'
  rw [← Finset.mul_prod_erase _ _ two] at ident
  have dvd : (∏ p ∈ simples n, p) ∣ ∏ p ∈ oddSupport n, p^n.factorization p := by
    have same : (∏ p ∈ simples n, p) = ∏ p ∈ simples n,p^n.factorization p :=
      Finset.prod_congr rfl (fun p hp ↦ by rw [(mem hp).2.2,pow_one])
    rw [same]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have nonzero : 0 < ∏ p ∈ oddSupport n,p^n.factorization p := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
  have size : 2^2000 * (∏ i ∈ Finset.range 2000,(7+6*i)) ≤ n := by
    rw [← ident]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a)
      ((pre.trans packing).trans (Nat.le_of_dvd nonzero dvd))
  refine ⟨a,lt_of_lt_of_le ?_ size⟩
  rw [progression_eq]
  exact digits

end NoThreeCount

namespace NoThreeCount

/-- A single segmented sieve is shared by every capacity calculation. -/
private def pool (lo : ℕ) : ℕ → List ℕ
  | 0 => if 5 ≤ lo ∧ candidate lo = true then [lo] else []
  | k+1 => pool lo k ++ pool (lo+2^k) k

private def Table.weight (c : Table) (p : ℕ) : ℕ :=
  let rep := logCost (if p ∈ c.fourth then p^4 else p^2)
  if p%3=1 ∧ p ∉ c.blocked then
    max rep (logCost p - (upper c.cut + fees p c.rates))
  else rep

theorem block_pool (c : Table) (lo k : ℕ) :
    block c.cost lo k = ((pool lo k).map c.weight).sum := by
  induction k generalizing lo with
  | zero =>
    by_cases p : 5 ≤ lo ∧ candidate lo = true <;> simp [block,pool,Table.cost,Table.weight,p]
  | succ k ih =>
    rw [block, pool, List.map_append,List.sum_append,ih,ih]

end NoThreeCount

namespace NoThreeCount

private def primes0 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039]
set_option maxRecDepth 5000 in
theorem pool0 : pool 0 11 = primes0 := by decide +kernel

private def primes1 : List ℕ := [2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093]
set_option maxRecDepth 5000 in
theorem pool1 : pool 2048 11 = primes1 := by decide +kernel

private def primes2 : List ℕ := [4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143]
set_option maxRecDepth 5000 in
theorem pool2 : pool 4096 11 = primes2 := by decide +kernel

private def primes3 : List ℕ := [6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191]
set_option maxRecDepth 5000 in
theorem pool3 : pool 6144 11 = primes3 := by decide +kernel

private def primes4 : List ℕ := [8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223]
set_option maxRecDepth 5000 in
theorem pool4 : pool 8192 11 = primes4 := by decide +kernel

private def primes5 : List ℕ := [10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281]
set_option maxRecDepth 5000 in
theorem pool5 : pool 10240 11 = primes5 := by decide +kernel

private def primes6 : List ℕ := [12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327]
set_option maxRecDepth 5000 in
theorem pool6 : pool 12288 11 = primes6 := by decide +kernel

private def primes7 : List ℕ := [14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381]
set_option maxRecDepth 5000 in
theorem pool7 : pool 14336 11 = primes7 := by decide +kernel

private def primes8 : List ℕ := [16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427]
set_option maxRecDepth 5000 in
theorem pool8 : pool 16384 11 = primes8 := by decide +kernel

private def primes9 : List ℕ := [18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479]
set_option maxRecDepth 5000 in
theorem pool9 : pool 18432 11 = primes9 := by decide +kernel

private def primes10 : List ℕ := [20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511]
set_option maxRecDepth 5000 in
theorem pool10 : pool 20480 11 = primes10 := by decide +kernel

private def primes11 : List ℕ := [22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571]
set_option maxRecDepth 5000 in
theorem pool11 : pool 22528 11 = primes11 := by decide +kernel

private def primes12 : List ℕ := [24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597]
set_option maxRecDepth 5000 in
theorem pool12 : pool 24576 11 = primes12 := by decide +kernel

private def primes13 : List ℕ := [26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669]
set_option maxRecDepth 5000 in
theorem pool13 : pool 26624 11 = primes13 := by decide +kernel

private def primes14 : List ℕ := [28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713]
set_option maxRecDepth 5000 in
theorem pool14 : pool 28672 11 = primes14 := by decide +kernel

private def primes15 : List ℕ := [30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091,31121,31123,31139,31147,31151,31153,31159,31177,31181,31183,31189,31193,31219,31223,31231,31237,31247,31249,31253,31259,31267,31271,31277,31307,31319,31321,31327,31333,31337,31357,31379,31387,31391,31393,31397,31469,31477,31481,31489,31511,31513,31517,31531,31541,31543,31547,31567,31573,31583,31601,31607,31627,31643,31649,31657,31663,31667,31687,31699,31721,31723,31727,31729,31741,31751,31769,31771,31793,31799,31817,31847,31849,31859,31873,31883,31891,31907,31957,31963,31973,31981,31991,32003,32009,32027,32029,32051,32057,32059,32063,32069,32077,32083,32089,32099,32117,32119,32141,32143,32159,32173,32183,32189,32191,32203,32213,32233,32237,32251,32257,32261,32297,32299,32303,32309,32321,32323,32327,32341,32353,32359,32363,32369,32371,32377,32381,32401,32411,32413,32423,32429,32441,32443,32467,32479,32491,32497,32503,32507,32531,32533,32537,32561,32563,32569,32573,32579,32587,32603,32609,32611,32621,32633,32647,32653,32687,32693,32707,32713,32717,32719,32749]
set_option maxRecDepth 5000 in
theorem pool15 : pool 30720 11 = primes15 := by decide +kernel

private def primes16 : List ℕ := [32771,32779,32783,32789,32797,32801,32803,32831,32833,32839,32843,32869,32887,32909,32911,32917,32933,32939,32941,32957,32969,32971,32983,32987,32993,32999,33013,33023,33029,33037,33049,33053,33071,33073,33083,33091,33107,33113,33119,33149,33151,33161,33179,33181,33191,33199,33203,33211,33223,33247,33287,33289,33301,33311,33317,33329,33331,33343,33347,33349,33353,33359,33377,33391,33403,33409,33413,33427,33457,33461,33469,33479,33487,33493,33503,33521,33529,33533,33547,33563,33569,33577,33581,33587,33589,33599,33601,33613,33617,33619,33623,33629,33637,33641,33647,33679,33703,33713,33721,33739,33749,33751,33757,33767,33769,33773,33791,33797,33809,33811,33827,33829,33851,33857,33863,33871,33889,33893,33911,33923,33931,33937,33941,33961,33967,33997,34019,34031,34033,34039,34057,34061,34123,34127,34129,34141,34147,34157,34159,34171,34183,34211,34213,34217,34231,34253,34259,34261,34267,34273,34283,34297,34301,34303,34313,34319,34327,34337,34351,34361,34367,34369,34381,34403,34421,34429,34439,34457,34469,34471,34483,34487,34499,34501,34511,34513,34519,34537,34543,34549,34583,34589,34591,34603,34607,34613,34631,34649,34651,34667,34673,34679,34687,34693,34703,34721,34729,34739,34747,34757,34759,34763,34781,34807]
set_option maxRecDepth 5000 in
theorem pool16 : pool 32768 11 = primes16 := by decide +kernel

private def primes17 : List ℕ := [34819,34841,34843,34847,34849,34871,34877,34883,34897,34913,34919,34939,34949,34961,34963,34981,35023,35027,35051,35053,35059,35069,35081,35083,35089,35099,35107,35111,35117,35129,35141,35149,35153,35159,35171,35201,35221,35227,35251,35257,35267,35279,35281,35291,35311,35317,35323,35327,35339,35353,35363,35381,35393,35401,35407,35419,35423,35437,35447,35449,35461,35491,35507,35509,35521,35527,35531,35533,35537,35543,35569,35573,35591,35593,35597,35603,35617,35671,35677,35729,35731,35747,35753,35759,35771,35797,35801,35803,35809,35831,35837,35839,35851,35863,35869,35879,35897,35899,35911,35923,35933,35951,35963,35969,35977,35983,35993,35999,36007,36011,36013,36017,36037,36061,36067,36073,36083,36097,36107,36109,36131,36137,36151,36161,36187,36191,36209,36217,36229,36241,36251,36263,36269,36277,36293,36299,36307,36313,36319,36341,36343,36353,36373,36383,36389,36433,36451,36457,36467,36469,36473,36479,36493,36497,36523,36527,36529,36541,36551,36559,36563,36571,36583,36587,36599,36607,36629,36637,36643,36653,36671,36677,36683,36691,36697,36709,36713,36721,36739,36749,36761,36767,36779,36781,36787,36791,36793,36809,36821,36833,36847,36857]
set_option maxRecDepth 5000 in
theorem pool17 : pool 34816 11 = primes17 := by decide +kernel

private def primes18 : List ℕ := [36871,36877,36887,36899,36901,36913,36919,36923,36929,36931,36943,36947,36973,36979,36997,37003,37013,37019,37021,37039,37049,37057,37061,37087,37097,37117,37123,37139,37159,37171,37181,37189,37199,37201,37217,37223,37243,37253,37273,37277,37307,37309,37313,37321,37337,37339,37357,37361,37363,37369,37379,37397,37409,37423,37441,37447,37463,37483,37489,37493,37501,37507,37511,37517,37529,37537,37547,37549,37561,37567,37571,37573,37579,37589,37591,37607,37619,37633,37643,37649,37657,37663,37691,37693,37699,37717,37747,37781,37783,37799,37811,37813,37831,37847,37853,37861,37871,37879,37889,37897,37907,37951,37957,37963,37967,37987,37991,37993,37997,38011,38039,38047,38053,38069,38083,38113,38119,38149,38153,38167,38177,38183,38189,38197,38201,38219,38231,38237,38239,38261,38273,38281,38287,38299,38303,38317,38321,38327,38329,38333,38351,38371,38377,38393,38431,38447,38449,38453,38459,38461,38501,38543,38557,38561,38567,38569,38593,38603,38609,38611,38629,38639,38651,38653,38669,38671,38677,38693,38699,38707,38711,38713,38723,38729,38737,38747,38749,38767,38783,38791,38803,38821,38833,38839,38851,38861,38867,38873,38891,38903]
set_option maxRecDepth 5000 in
theorem pool18 : pool 36864 11 = primes18 := by decide +kernel

private def primes19 : List ℕ := [38917,38921,38923,38933,38953,38959,38971,38977,38993,39019,39023,39041,39043,39047,39079,39089,39097,39103,39107,39113,39119,39133,39139,39157,39161,39163,39181,39191,39199,39209,39217,39227,39229,39233,39239,39241,39251,39293,39301,39313,39317,39323,39341,39343,39359,39367,39371,39373,39383,39397,39409,39419,39439,39443,39451,39461,39499,39503,39509,39511,39521,39541,39551,39563,39569,39581,39607,39619,39623,39631,39659,39667,39671,39679,39703,39709,39719,39727,39733,39749,39761,39769,39779,39791,39799,39821,39827,39829,39839,39841,39847,39857,39863,39869,39877,39883,39887,39901,39929,39937,39953,39971,39979,39983,39989,40009,40013,40031,40037,40039,40063,40087,40093,40099,40111,40123,40127,40129,40151,40153,40163,40169,40177,40189,40193,40213,40231,40237,40241,40253,40277,40283,40289,40343,40351,40357,40361,40387,40423,40427,40429,40433,40459,40471,40483,40487,40493,40499,40507,40519,40529,40531,40543,40559,40577,40583,40591,40597,40609,40627,40637,40639,40693,40697,40699,40709,40739,40751,40759,40763,40771,40787,40801,40813,40819,40823,40829,40841,40847,40849,40853,40867,40879,40883,40897,40903,40927,40933,40939,40949]
set_option maxRecDepth 5000 in
theorem pool19 : pool 38912 11 = primes19 := by decide +kernel

private def primes20 : List ℕ := [40961,40973,40993,41011,41017,41023,41039,41047,41051,41057,41077,41081,41113,41117,41131,41141,41143,41149,41161,41177,41179,41183,41189,41201,41203,41213,41221,41227,41231,41233,41243,41257,41263,41269,41281,41299,41333,41341,41351,41357,41381,41387,41389,41399,41411,41413,41443,41453,41467,41479,41491,41507,41513,41519,41521,41539,41543,41549,41579,41593,41597,41603,41609,41611,41617,41621,41627,41641,41647,41651,41659,41669,41681,41687,41719,41729,41737,41759,41761,41771,41777,41801,41809,41813,41843,41849,41851,41863,41879,41887,41893,41897,41903,41911,41927,41941,41947,41953,41957,41959,41969,41981,41983,41999,42013,42017,42019,42023,42043,42061,42071,42073,42083,42089,42101,42131,42139,42157,42169,42179,42181,42187,42193,42197,42209,42221,42223,42227,42239,42257,42281,42283,42293,42299,42307,42323,42331,42337,42349,42359,42373,42379,42391,42397,42403,42407,42409,42433,42437,42443,42451,42457,42461,42463,42467,42473,42487,42491,42499,42509,42533,42557,42569,42571,42577,42589,42611,42641,42643,42649,42667,42677,42683,42689,42697,42701,42703,42709,42719,42727,42737,42743,42751,42767,42773,42787,42793,42797,42821,42829,42839,42841,42853,42859,42863,42899,42901,42923,42929,42937,42943,42953,42961,42967,42979,42989,43003]
set_option maxRecDepth 5000 in
theorem pool20 : pool 40960 11 = primes20 := by decide +kernel

private def primes21 : List ℕ := [43013,43019,43037,43049,43051,43063,43067,43093,43103,43117,43133,43151,43159,43177,43189,43201,43207,43223,43237,43261,43271,43283,43291,43313,43319,43321,43331,43391,43397,43399,43403,43411,43427,43441,43451,43457,43481,43487,43499,43517,43541,43543,43573,43577,43579,43591,43597,43607,43609,43613,43627,43633,43649,43651,43661,43669,43691,43711,43717,43721,43753,43759,43777,43781,43783,43787,43789,43793,43801,43853,43867,43889,43891,43913,43933,43943,43951,43961,43963,43969,43973,43987,43991,43997,44017,44021,44027,44029,44041,44053,44059,44071,44087,44089,44101,44111,44119,44123,44129,44131,44159,44171,44179,44189,44201,44203,44207,44221,44249,44257,44263,44267,44269,44273,44279,44281,44293,44351,44357,44371,44381,44383,44389,44417,44449,44453,44483,44491,44497,44501,44507,44519,44531,44533,44537,44543,44549,44563,44579,44587,44617,44621,44623,44633,44641,44647,44651,44657,44683,44687,44699,44701,44711,44729,44741,44753,44771,44773,44777,44789,44797,44809,44819,44839,44843,44851,44867,44879,44887,44893,44909,44917,44927,44939,44953,44959,44963,44971,44983,44987,45007,45013,45053]
set_option maxRecDepth 5000 in
theorem pool21 : pool 43008 11 = primes21 := by decide +kernel

private def primes22 : List ℕ := [45061,45077,45083,45119,45121,45127,45131,45137,45139,45161,45179,45181,45191,45197,45233,45247,45259,45263,45281,45289,45293,45307,45317,45319,45329,45337,45341,45343,45361,45377,45389,45403,45413,45427,45433,45439,45481,45491,45497,45503,45523,45533,45541,45553,45557,45569,45587,45589,45599,45613,45631,45641,45659,45667,45673,45677,45691,45697,45707,45737,45751,45757,45763,45767,45779,45817,45821,45823,45827,45833,45841,45853,45863,45869,45887,45893,45943,45949,45953,45959,45971,45979,45989,46021,46027,46049,46051,46061,46073,46091,46093,46099,46103,46133,46141,46147,46153,46171,46181,46183,46187,46199,46219,46229,46237,46261,46271,46273,46279,46301,46307,46309,46327,46337,46349,46351,46381,46399,46411,46439,46441,46447,46451,46457,46471,46477,46489,46499,46507,46511,46523,46549,46559,46567,46573,46589,46591,46601,46619,46633,46639,46643,46649,46663,46679,46681,46687,46691,46703,46723,46727,46747,46751,46757,46769,46771,46807,46811,46817,46819,46829,46831,46853,46861,46867,46877,46889,46901,46919,46933,46957,46993,46997,47017,47041,47051,47057,47059,47087,47093]
set_option maxRecDepth 5000 in
theorem pool22 : pool 45056 11 = primes22 := by decide +kernel

private def primes23 : List ℕ := [47111,47119,47123,47129,47137,47143,47147,47149,47161,47189,47207,47221,47237,47251,47269,47279,47287,47293,47297,47303,47309,47317,47339,47351,47353,47363,47381,47387,47389,47407,47417,47419,47431,47441,47459,47491,47497,47501,47507,47513,47521,47527,47533,47543,47563,47569,47581,47591,47599,47609,47623,47629,47639,47653,47657,47659,47681,47699,47701,47711,47713,47717,47737,47741,47743,47777,47779,47791,47797,47807,47809,47819,47837,47843,47857,47869,47881,47903,47911,47917,47933,47939,47947,47951,47963,47969,47977,47981,48017,48023,48029,48049,48073,48079,48091,48109,48119,48121,48131,48157,48163,48179,48187,48193,48197,48221,48239,48247,48259,48271,48281,48299,48311,48313,48337,48341,48353,48371,48383,48397,48407,48409,48413,48437,48449,48463,48473,48479,48481,48487,48491,48497,48523,48527,48533,48539,48541,48563,48571,48589,48593,48611,48619,48623,48647,48649,48661,48673,48677,48679,48731,48733,48751,48757,48761,48767,48779,48781,48787,48799,48809,48817,48821,48823,48847,48857,48859,48869,48871,48883,48889,48907,48947,48953,48973,48989,48991,49003,49009,49019,49031,49033,49037,49043,49057,49069,49081,49103,49109,49117,49121,49123,49139]
set_option maxRecDepth 5000 in
theorem pool23 : pool 47104 11 = primes23 := by decide +kernel

private def primes24 : List ℕ := [49157,49169,49171,49177,49193,49199,49201,49207,49211,49223,49253,49261,49277,49279,49297,49307,49331,49333,49339,49363,49367,49369,49391,49393,49409,49411,49417,49429,49433,49451,49459,49463,49477,49481,49499,49523,49529,49531,49537,49547,49549,49559,49597,49603,49613,49627,49633,49639,49663,49667,49669,49681,49697,49711,49727,49739,49741,49747,49757,49783,49787,49789,49801,49807,49811,49823,49831,49843,49853,49871,49877,49891,49919,49921,49927,49937,49939,49943,49957,49991,49993,49999,50021,50023,50033,50047,50051,50053,50069,50077,50087,50093,50101,50111,50119,50123,50129,50131,50147,50153,50159,50177,50207,50221,50227,50231,50261,50263,50273,50287,50291,50311,50321,50329,50333,50341,50359,50363,50377,50383,50387,50411,50417,50423,50441,50459,50461,50497,50503,50513,50527,50539,50543,50549,50551,50581,50587,50591,50593,50599,50627,50647,50651,50671,50683,50707,50723,50741,50753,50767,50773,50777,50789,50821,50833,50839,50849,50857,50867,50873,50891,50893,50909,50923,50929,50951,50957,50969,50971,50989,50993,51001,51031,51043,51047,51059,51061,51071,51109,51131,51133,51137,51151,51157,51169,51193,51197,51199]
set_option maxRecDepth 5000 in
theorem pool24 : pool 49152 11 = primes24 := by decide +kernel

private def primes25 : List ℕ := [51203,51217,51229,51239,51241,51257,51263,51283,51287,51307,51329,51341,51343,51347,51349,51361,51383,51407,51413,51419,51421,51427,51431,51437,51439,51449,51461,51473,51479,51481,51487,51503,51511,51517,51521,51539,51551,51563,51577,51581,51593,51599,51607,51613,51631,51637,51647,51659,51673,51679,51683,51691,51713,51719,51721,51749,51767,51769,51787,51797,51803,51817,51827,51829,51839,51853,51859,51869,51871,51893,51899,51907,51913,51929,51941,51949,51971,51973,51977,51991,52009,52021,52027,52051,52057,52067,52069,52081,52103,52121,52127,52147,52153,52163,52177,52181,52183,52189,52201,52223,52237,52249,52253,52259,52267,52289,52291,52301,52313,52321,52361,52363,52369,52379,52387,52391,52433,52453,52457,52489,52501,52511,52517,52529,52541,52543,52553,52561,52567,52571,52579,52583,52609,52627,52631,52639,52667,52673,52691,52697,52709,52711,52721,52727,52733,52747,52757,52769,52783,52807,52813,52817,52837,52859,52861,52879,52883,52889,52901,52903,52919,52937,52951,52957,52963,52967,52973,52981,52999,53003,53017,53047,53051,53069,53077,53087,53089,53093,53101,53113,53117,53129,53147,53149,53161,53171,53173,53189,53197,53201,53231,53233,53239]
set_option maxRecDepth 5000 in
theorem pool25 : pool 51200 11 = primes25 := by decide +kernel

private def primes26 : List ℕ := [53267,53269,53279,53281,53299,53309,53323,53327,53353,53359,53377,53381,53401,53407,53411,53419,53437,53441,53453,53479,53503,53507,53527,53549,53551,53569,53591,53593,53597,53609,53611,53617,53623,53629,53633,53639,53653,53657,53681,53693,53699,53717,53719,53731,53759,53773,53777,53783,53791,53813,53819,53831,53849,53857,53861,53881,53887,53891,53897,53899,53917,53923,53927,53939,53951,53959,53987,53993,54001,54011,54013,54037,54049,54059,54083,54091,54101,54121,54133,54139,54151,54163,54167,54181,54193,54217,54251,54269,54277,54287,54293,54311,54319,54323,54331,54347,54361,54367,54371,54377,54401,54403,54409,54413,54419,54421,54437,54443,54449,54469,54493,54497,54499,54503,54517,54521,54539,54541,54547,54559,54563,54577,54581,54583,54601,54617,54623,54629,54631,54647,54667,54673,54679,54709,54713,54721,54727,54751,54767,54773,54779,54787,54799,54829,54833,54851,54869,54877,54881,54907,54917,54919,54941,54949,54959,54973,54979,54983,55001,55009,55021,55049,55051,55057,55061,55073,55079,55103,55109,55117,55127,55147,55163,55171,55201,55207,55213,55217,55219,55229,55243,55249,55259,55291]
set_option maxRecDepth 5000 in
theorem pool26 : pool 53248 11 = primes26 := by decide +kernel

private def primes27 : List ℕ := [55313,55331,55333,55337,55339,55343,55351,55373,55381,55399,55411,55439,55441,55457,55469,55487,55501,55511,55529,55541,55547,55579,55589,55603,55609,55619,55621,55631,55633,55639,55661,55663,55667,55673,55681,55691,55697,55711,55717,55721,55733,55763,55787,55793,55799,55807,55813,55817,55819,55823,55829,55837,55843,55849,55871,55889,55897,55901,55903,55921,55927,55931,55933,55949,55967,55987,55997,56003,56009,56039,56041,56053,56081,56087,56093,56099,56101,56113,56123,56131,56149,56167,56171,56179,56197,56207,56209,56237,56239,56249,56263,56267,56269,56299,56311,56333,56359,56369,56377,56383,56393,56401,56417,56431,56437,56443,56453,56467,56473,56477,56479,56489,56501,56503,56509,56519,56527,56531,56533,56543,56569,56591,56597,56599,56611,56629,56633,56659,56663,56671,56681,56687,56701,56711,56713,56731,56737,56747,56767,56773,56779,56783,56807,56809,56813,56821,56827,56843,56857,56873,56891,56893,56897,56909,56911,56921,56923,56929,56941,56951,56957,56963,56983,56989,56993,56999,57037,57041,57047,57059,57073,57077,57089,57097,57107,57119,57131,57139,57143,57149,57163,57173,57179,57191,57193,57203,57221,57223,57241,57251,57259,57269,57271,57283,57287,57301,57329,57331]
set_option maxRecDepth 5000 in
theorem pool27 : pool 55296 11 = primes27 := by decide +kernel

private def primes28 : List ℕ := [57347,57349,57367,57373,57383,57389,57397,57413,57427,57457,57467,57487,57493,57503,57527,57529,57557,57559,57571,57587,57593,57601,57637,57641,57649,57653,57667,57679,57689,57697,57709,57713,57719,57727,57731,57737,57751,57773,57781,57787,57791,57793,57803,57809,57829,57839,57847,57853,57859,57881,57899,57901,57917,57923,57943,57947,57973,57977,57991,58013,58027,58031,58043,58049,58057,58061,58067,58073,58099,58109,58111,58129,58147,58151,58153,58169,58171,58189,58193,58199,58207,58211,58217,58229,58231,58237,58243,58271,58309,58313,58321,58337,58363,58367,58369,58379,58391,58393,58403,58411,58417,58427,58439,58441,58451,58453,58477,58481,58511,58537,58543,58549,58567,58573,58579,58601,58603,58613,58631,58657,58661,58679,58687,58693,58699,58711,58727,58733,58741,58757,58763,58771,58787,58789,58831,58889,58897,58901,58907,58909,58913,58921,58937,58943,58963,58967,58979,58991,58997,59009,59011,59021,59023,59029,59051,59053,59063,59069,59077,59083,59093,59107,59113,59119,59123,59141,59149,59159,59167,59183,59197,59207,59209,59219,59221,59233,59239,59243,59263,59273,59281,59333,59341,59351,59357,59359,59369,59377,59387]
set_option maxRecDepth 5000 in
theorem pool28 : pool 57344 11 = primes28 := by decide +kernel

private def primes29 : List ℕ := [59393,59399,59407,59417,59419,59441,59443,59447,59453,59467,59471,59473,59497,59509,59513,59539,59557,59561,59567,59581,59611,59617,59621,59627,59629,59651,59659,59663,59669,59671,59693,59699,59707,59723,59729,59743,59747,59753,59771,59779,59791,59797,59809,59833,59863,59879,59887,59921,59929,59951,59957,59971,59981,59999,60013,60017,60029,60037,60041,60077,60083,60089,60091,60101,60103,60107,60127,60133,60139,60149,60161,60167,60169,60209,60217,60223,60251,60257,60259,60271,60289,60293,60317,60331,60337,60343,60353,60373,60383,60397,60413,60427,60443,60449,60457,60493,60497,60509,60521,60527,60539,60589,60601,60607,60611,60617,60623,60631,60637,60647,60649,60659,60661,60679,60689,60703,60719,60727,60733,60737,60757,60761,60763,60773,60779,60793,60811,60821,60859,60869,60887,60889,60899,60901,60913,60917,60919,60923,60937,60943,60953,60961,61001,61007,61027,61031,61043,61051,61057,61091,61099,61121,61129,61141,61151,61153,61169,61211,61223,61231,61253,61261,61283,61291,61297,61331,61333,61339,61343,61357,61363,61379,61381,61403,61409,61417]
set_option maxRecDepth 5000 in
theorem pool29 : pool 59392 11 = primes29 := by decide +kernel

private def primes30 : List ℕ := [61441,61463,61469,61471,61483,61487,61493,61507,61511,61519,61543,61547,61553,61559,61561,61583,61603,61609,61613,61627,61631,61637,61643,61651,61657,61667,61673,61681,61687,61703,61717,61723,61729,61751,61757,61781,61813,61819,61837,61843,61861,61871,61879,61909,61927,61933,61949,61961,61967,61979,61981,61987,61991,62003,62011,62017,62039,62047,62053,62057,62071,62081,62099,62119,62129,62131,62137,62141,62143,62171,62189,62191,62201,62207,62213,62219,62233,62273,62297,62299,62303,62311,62323,62327,62347,62351,62383,62401,62417,62423,62459,62467,62473,62477,62483,62497,62501,62507,62533,62539,62549,62563,62581,62591,62597,62603,62617,62627,62633,62639,62653,62659,62683,62687,62701,62723,62731,62743,62753,62761,62773,62791,62801,62819,62827,62851,62861,62869,62873,62897,62903,62921,62927,62929,62939,62969,62971,62981,62983,62987,62989,63029,63031,63059,63067,63073,63079,63097,63103,63113,63127,63131,63149,63179,63197,63199,63211,63241,63247,63277,63281,63299,63311,63313,63317,63331,63337,63347,63353,63361,63367,63377,63389,63391,63397,63409,63419,63421,63439,63443,63463,63467,63473,63487]
set_option maxRecDepth 5000 in
theorem pool30 : pool 61440 11 = primes30 := by decide +kernel

private def primes31 : List ℕ := [63493,63499,63521,63527,63533,63541,63559,63577,63587,63589,63599,63601,63607,63611,63617,63629,63647,63649,63659,63667,63671,63689,63691,63697,63703,63709,63719,63727,63737,63743,63761,63773,63781,63793,63799,63803,63809,63823,63839,63841,63853,63857,63863,63901,63907,63913,63929,63949,63977,63997,64007,64013,64019,64033,64037,64063,64067,64081,64091,64109,64123,64151,64153,64157,64171,64187,64189,64217,64223,64231,64237,64271,64279,64283,64301,64303,64319,64327,64333,64373,64381,64399,64403,64433,64439,64451,64453,64483,64489,64499,64513,64553,64567,64577,64579,64591,64601,64609,64613,64621,64627,64633,64661,64663,64667,64679,64693,64709,64717,64747,64763,64781,64783,64793,64811,64817,64849,64853,64871,64877,64879,64891,64901,64919,64921,64927,64937,64951,64969,64997,65003,65011,65027,65029,65033,65053,65063,65071,65089,65099,65101,65111,65119,65123,65129,65141,65147,65167,65171,65173,65179,65183,65203,65213,65239,65257,65267,65269,65287,65293,65309,65323,65327,65353,65357,65371,65381,65393,65407,65413,65419,65423,65437,65447,65449,65479,65497,65519,65521]
set_option maxRecDepth 5000 in
theorem pool31 : pool 63488 11 = primes31 := by decide +kernel

end NoThreeCount

namespace NoThreeCount

private theorem budgetFromTable {c : Table} {a K d v : ℕ} (depth : c.depth = d)
    (sum : block c.cost 0 d = v)
    (bound : upper (2^a) + upper (c.cut-1) + v + K * upper c.cut + capacity c.rates ≤ 693147180300) :
    c.budget a K ≤ 693147180300 := by
  unfold Table.budget
  rw [depth,sum]
  exact bound

private theorem joinBlocks {f : ℕ → ℕ} {lo k a b : ℕ}
    (left : block f lo k = a) (right : block f (lo+2^k) k = b) :
    block f lo (k+1) = a+b := by rw [block,left,right]

private def case0 : Table := ⟨14, [7,13], [5], []⟩


set_option maxRecDepth 5000 in
private theorem b0_0 : block case0.cost 0 11 = 475795880348 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b0_1 : block case0.cost 2048 11 = 34958949331 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b0_2 : block case0.cost 4096 11 = 15913547153 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b0_3 : block case0.cost 6144 11 = 8973660511 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b0_4 : block case0.cost 8192 11 = 5578307724 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b0_5 : block case0.cost 10240 11 = 2935094220 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b0_6 : block case0.cost 12288 11 = 1552243618 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b0_7 : block case0.cost 14336 11 = 462042261 := by
  rw [block_pool,pool7]
  decide +kernel

private theorem total0 : block case0.cost 0 14 = 546169725166 :=
  (joinBlocks (joinBlocks (joinBlocks b0_0 b0_1) (joinBlocks b0_2 b0_3)) (joinBlocks (joinBlocks b0_4 b0_5) (joinBlocks b0_6 b0_7)))

theorem cert0 : case0.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case0) (a := 50) (K := 1999) (d := 14) (v := 546169725166)
    rfl total0 (by decide +kernel)

private def case1 : Table := ⟨15, [7], [5], [(13,1,5452410772)]⟩


set_option maxRecDepth 5000 in
private theorem b1_0 : block case1.cost 0 11 = 527642049268 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_1 : block case1.cost 2048 11 = 34475894637 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_2 : block case1.cost 4096 11 = 18113140163 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_3 : block case1.cost 6144 11 = 11492287233 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_4 : block case1.cost 8192 11 = 8305390094 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_5 : block case1.cost 10240 11 = 5437989879 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_6 : block case1.cost 12288 11 = 4434983065 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_7 : block case1.cost 14336 11 = 3511485489 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_8 : block case1.cost 16384 11 = 2713220734 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_9 : block case1.cost 18432 11 = 1897035202 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_10 : block case1.cost 20480 11 = 1504634601 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_11 : block case1.cost 22528 11 = 1111595713 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_12 : block case1.cost 24576 11 = 779918201 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_13 : block case1.cost 26624 11 = 515824859 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_14 : block case1.cost 28672 11 = 298771413 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b1_15 : block case1.cost 30720 11 = 90513834 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total1 : block case1.cost 0 15 = 622324734385 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b1_0 b1_1) (joinBlocks b1_2 b1_3)) (joinBlocks (joinBlocks b1_4 b1_5) (joinBlocks b1_6 b1_7))) (joinBlocks (joinBlocks (joinBlocks b1_8 b1_9) (joinBlocks b1_10 b1_11)) (joinBlocks (joinBlocks b1_12 b1_13) (joinBlocks b1_14 b1_15))))

theorem cert1 : case1.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case1) (a := 50) (K := 1999) (d := 15) (v := 622324734385)
    rfl total1 (by decide +kernel)

private def case2 : Table := ⟨16, [13], [5,11], [(7,1,7107901808)]⟩


set_option maxRecDepth 5000 in
private theorem b2_0 : block case2.cost 0 11 = 540366793460 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_1 : block case2.cost 2048 11 = 34275163647 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_2 : block case2.cost 4096 11 = 17820752967 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_3 : block case2.cost 6144 11 = 11727375831 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_4 : block case2.cost 8192 11 = 9070108878 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_5 : block case2.cost 10240 11 = 6505724212 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_6 : block case2.cost 12288 11 = 5268598858 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_7 : block case2.cost 14336 11 = 4499694061 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_8 : block case2.cost 16384 11 = 3865530493 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_9 : block case2.cost 18432 11 = 2990827090 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_10 : block case2.cost 20480 11 = 2502463365 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_11 : block case2.cost 22528 11 = 2335710967 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_12 : block case2.cost 24576 11 = 1860051739 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_13 : block case2.cost 26624 11 = 1648272820 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_14 : block case2.cost 28672 11 = 1623349504 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_15 : block case2.cost 30720 11 = 1333365021 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_16 : block case2.cost 32768 11 = 1220004698 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_17 : block case2.cost 34816 11 = 999010581 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_18 : block case2.cost 36864 11 = 963359300 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_19 : block case2.cost 38912 11 = 811732440 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_20 : block case2.cost 40960 11 = 684609689 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_21 : block case2.cost 43008 11 = 528203061 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_22 : block case2.cost 45056 11 = 489081856 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_23 : block case2.cost 47104 11 = 436484773 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_24 : block case2.cost 49152 11 = 370529919 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_25 : block case2.cost 51200 11 = 319218562 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_26 : block case2.cost 53248 11 = 240347679 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_27 : block case2.cost 55296 11 = 201585554 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_28 : block case2.cost 57344 11 = 143218895 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_29 : block case2.cost 59392 11 = 98994424 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_30 : block case2.cost 61440 11 = 59216677 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b2_31 : block case2.cost 63488 11 = 17887999 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total2 : block case2.cost 0 16 = 655277269020 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b2_0 b2_1) (joinBlocks b2_2 b2_3)) (joinBlocks (joinBlocks b2_4 b2_5) (joinBlocks b2_6 b2_7))) (joinBlocks (joinBlocks (joinBlocks b2_8 b2_9) (joinBlocks b2_10 b2_11)) (joinBlocks (joinBlocks b2_12 b2_13) (joinBlocks b2_14 b2_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b2_16 b2_17) (joinBlocks b2_18 b2_19)) (joinBlocks (joinBlocks b2_20 b2_21) (joinBlocks b2_22 b2_23))) (joinBlocks (joinBlocks (joinBlocks b2_24 b2_25) (joinBlocks b2_26 b2_27)) (joinBlocks (joinBlocks b2_28 b2_29) (joinBlocks b2_30 b2_31)))))

theorem cert2 : case2.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case2) (a := 50) (K := 1999) (d := 16) (v := 655277269020)
    rfl total2 (by decide +kernel)

private def case3 : Table := ⟨15, [13], [5], [(7,1,7092643019),(11,2,4095201877)]⟩


set_option maxRecDepth 5000 in
private theorem b3_0 : block case3.cost 0 11 = 523294572529 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_1 : block case3.cost 2048 11 = 29369268501 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_2 : block case3.cost 4096 11 = 14600096984 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_3 : block case3.cost 6144 11 = 9270983054 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_4 : block case3.cost 8192 11 = 6747732647 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_5 : block case3.cost 10240 11 = 4642427746 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_6 : block case3.cost 12288 11 = 3571210636 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_7 : block case3.cost 14336 11 = 2911483716 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_8 : block case3.cost 16384 11 = 2218888054 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_9 : block case3.cost 18432 11 = 1510204443 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_10 : block case3.cost 20480 11 = 1184603812 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_11 : block case3.cost 22528 11 = 913601657 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_12 : block case3.cost 24576 11 = 599936042 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_13 : block case3.cost 26624 11 = 403645659 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_14 : block case3.cost 28672 11 = 251375348 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b3_15 : block case3.cost 30720 11 = 73699194 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total3 : block case3.cost 0 15 = 601563730022 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b3_0 b3_1) (joinBlocks b3_2 b3_3)) (joinBlocks (joinBlocks b3_4 b3_5) (joinBlocks b3_6 b3_7))) (joinBlocks (joinBlocks (joinBlocks b3_8 b3_9) (joinBlocks b3_10 b3_11)) (joinBlocks (joinBlocks b3_12 b3_13) (joinBlocks b3_14 b3_15))))

theorem cert3 : case3.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case3) (a := 50) (K := 1999) (d := 15) (v := 601563730022)
    rfl total3 (by decide +kernel)

private def case4 : Table := ⟨15, [19], [5,11], [(7,1,10132866432),(13,1,2924740028)]⟩


set_option maxRecDepth 5000 in
private theorem b4_0 : block case4.cost 0 11 = 533097221763 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_1 : block case4.cost 2048 11 = 28822566058 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_2 : block case4.cost 4096 11 = 15320902862 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_3 : block case4.cost 6144 11 = 9526940736 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_4 : block case4.cost 8192 11 = 6967346612 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_5 : block case4.cost 10240 11 = 4492018327 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_6 : block case4.cost 12288 11 = 3678710027 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_7 : block case4.cost 14336 11 = 2885917179 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_8 : block case4.cost 16384 11 = 2303294989 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_9 : block case4.cost 18432 11 = 1517245496 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_10 : block case4.cost 20480 11 = 1184378483 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_11 : block case4.cost 22528 11 = 944853951 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_12 : block case4.cost 24576 11 = 625862835 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_13 : block case4.cost 26624 11 = 419079043 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_14 : block case4.cost 28672 11 = 263734730 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b4_15 : block case4.cost 30720 11 = 77227898 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total4 : block case4.cost 0 15 = 612127300989 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b4_0 b4_1) (joinBlocks b4_2 b4_3)) (joinBlocks (joinBlocks b4_4 b4_5) (joinBlocks b4_6 b4_7))) (joinBlocks (joinBlocks (joinBlocks b4_8 b4_9) (joinBlocks b4_10 b4_11)) (joinBlocks (joinBlocks b4_12 b4_13) (joinBlocks b4_14 b4_15))))

theorem cert4 : case4.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case4) (a := 50) (K := 1999) (d := 15) (v := 612127300989)
    rfl total4 (by decide +kernel)

private def case5 : Table := ⟨15, [31], [5,11,17], [(7,1,10132866432),(13,1,2924740028),(19,1,6531758592)]⟩


set_option maxRecDepth 5000 in
private theorem b5_0 : block case5.cost 0 11 = 529115199006 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_1 : block case5.cost 2048 11 = 26318659858 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_2 : block case5.cost 4096 11 = 14194741725 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_3 : block case5.cost 6144 11 = 8789565680 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_4 : block case5.cost 8192 11 = 6664937788 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_5 : block case5.cost 10240 11 = 4266378793 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_6 : block case5.cost 12288 11 = 3497276811 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_7 : block case5.cost 14336 11 = 2715681804 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_8 : block case5.cost 16384 11 = 2164533270 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_9 : block case5.cost 18432 11 = 1458942607 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_10 : block case5.cost 20480 11 = 1123415669 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_11 : block case5.cost 22528 11 = 900048399 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_12 : block case5.cost 24576 11 = 591610362 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_13 : block case5.cost 26624 11 = 380842039 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_14 : block case5.cost 28672 11 = 253872876 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b5_15 : block case5.cost 30720 11 = 69366001 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total5 : block case5.cost 0 15 = 602505072688 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b5_0 b5_1) (joinBlocks b5_2 b5_3)) (joinBlocks (joinBlocks b5_4 b5_5) (joinBlocks b5_6 b5_7))) (joinBlocks (joinBlocks (joinBlocks b5_8 b5_9) (joinBlocks b5_10 b5_11)) (joinBlocks (joinBlocks b5_12 b5_13) (joinBlocks b5_14 b5_15))))

theorem cert5 : case5.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case5) (a := 50) (K := 1999) (d := 15) (v := 602505072688)
    rfl total5 (by decide +kernel)

private def case6 : Table := ⟨15, [37], [5,11,17], [(7,1,10132866432),(13,1,2924740028),(19,1,2598436401),(31,1,1581403662)]⟩


set_option maxRecDepth 5000 in
private theorem b6_0 : block case6.cost 0 11 = 539633594666 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_1 : block case6.cost 2048 11 = 25371786937 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_2 : block case6.cost 4096 11 = 13843492406 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_3 : block case6.cost 6144 11 = 8231415251 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_4 : block case6.cost 8192 11 = 6421591357 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_5 : block case6.cost 10240 11 = 4147395087 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_6 : block case6.cost 12288 11 = 3371666287 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_7 : block case6.cost 14336 11 = 2715681804 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_8 : block case6.cost 16384 11 = 2112031083 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_9 : block case6.cost 18432 11 = 1417389374 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_10 : block case6.cost 20480 11 = 1087433884 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_11 : block case6.cost 22528 11 = 875631752 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_12 : block case6.cost 24576 11 = 572888844 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_13 : block case6.cost 26624 11 = 369122176 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_14 : block case6.cost 28672 11 = 253872876 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b6_15 : block case6.cost 30720 11 = 65804058 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total6 : block case6.cost 0 15 = 610490797842 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b6_0 b6_1) (joinBlocks b6_2 b6_3)) (joinBlocks (joinBlocks b6_4 b6_5) (joinBlocks b6_6 b6_7))) (joinBlocks (joinBlocks (joinBlocks b6_8 b6_9) (joinBlocks b6_10 b6_11)) (joinBlocks (joinBlocks b6_12 b6_13) (joinBlocks b6_14 b6_15))))

theorem cert6 : case6.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case6) (a := 50) (K := 1999) (d := 15) (v := 610490797842)
    rfl total6 (by decide +kernel)

private def case7 : Table := ⟨15, [43], [5,11,17], [(7,1,10132866432),(13,1,2924740028),(19,1,6531758592),(31,1,1581403662),(37,1,1320145179)]⟩


set_option maxRecDepth 5000 in
private theorem b7_0 : block case7.cost 0 11 = 529456732291 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_1 : block case7.cost 2048 11 = 25088073844 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_2 : block case7.cost 4096 11 = 13347062835 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_3 : block case7.cost 6144 11 = 8021950419 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_4 : block case7.cost 8192 11 = 6261708766 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_5 : block case7.cost 10240 11 = 3916254215 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_6 : block case7.cost 12288 11 = 3286768626 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_7 : block case7.cost 14336 11 = 2679302482 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_8 : block case7.cost 16384 11 = 2057316539 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_9 : block case7.cost 18432 11 = 1375853821 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_10 : block case7.cost 20480 11 = 1072604875 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_11 : block case7.cost 22528 11 = 862132098 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_12 : block case7.cost 24576 11 = 564350598 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_13 : block case7.cost 26624 11 = 363700042 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_14 : block case7.cost 28672 11 = 242253102 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b7_15 : block case7.cost 30720 11 = 64223416 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total7 : block case7.cost 0 15 = 598660287969 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b7_0 b7_1) (joinBlocks b7_2 b7_3)) (joinBlocks (joinBlocks b7_4 b7_5) (joinBlocks b7_6 b7_7))) (joinBlocks (joinBlocks (joinBlocks b7_8 b7_9) (joinBlocks b7_10 b7_11)) (joinBlocks (joinBlocks b7_12 b7_13) (joinBlocks b7_14 b7_15))))

theorem cert7 : case7.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case7) (a := 50) (K := 1999) (d := 15) (v := 598660287969)
    rfl total7 (by decide +kernel)

private def case8 : Table := ⟨16, [], [5,11,17,23,29,53], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198)]⟩


set_option maxRecDepth 5000 in
private theorem b8_0 : block case8.cost 0 11 = 549814081805 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_1 : block case8.cost 2048 11 = 26068905555 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_2 : block case8.cost 4096 11 = 14020002882 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_3 : block case8.cost 6144 11 = 8723110268 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_4 : block case8.cost 8192 11 = 7366137888 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_5 : block case8.cost 10240 11 = 4803575121 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_6 : block case8.cost 12288 11 = 4327987787 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_7 : block case8.cost 14336 11 = 3756229445 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_8 : block case8.cost 16384 11 = 3232243292 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_9 : block case8.cost 18432 11 = 2345339610 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_10 : block case8.cost 20480 11 = 2000595472 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_11 : block case8.cost 22528 11 = 1878636374 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_12 : block case8.cost 24576 11 = 1546868457 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_13 : block case8.cost 26624 11 = 1355521327 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_14 : block case8.cost 28672 11 = 1344296327 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_15 : block case8.cost 30720 11 = 1055388629 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_16 : block case8.cost 32768 11 = 978806118 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_17 : block case8.cost 34816 11 = 821525221 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_18 : block case8.cost 36864 11 = 750414697 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_19 : block case8.cost 38912 11 = 597321837 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_20 : block case8.cost 40960 11 = 531846523 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_21 : block case8.cost 43008 11 = 410646252 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_22 : block case8.cost 45056 11 = 372627908 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_23 : block case8.cost 47104 11 = 337471173 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_24 : block case8.cost 49152 11 = 291028025 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_25 : block case8.cost 51200 11 = 260264806 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_26 : block case8.cost 53248 11 = 192145558 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_27 : block case8.cost 55296 11 = 168603317 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_28 : block case8.cost 57344 11 = 121885189 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_29 : block case8.cost 59392 11 = 72749585 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_30 : block case8.cost 61440 11 = 45245620 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b8_31 : block case8.cost 63488 11 = 15876599 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total8 : block case8.cost 0 16 = 639607378667 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b8_0 b8_1) (joinBlocks b8_2 b8_3)) (joinBlocks (joinBlocks b8_4 b8_5) (joinBlocks b8_6 b8_7))) (joinBlocks (joinBlocks (joinBlocks b8_8 b8_9) (joinBlocks b8_10 b8_11)) (joinBlocks (joinBlocks b8_12 b8_13) (joinBlocks b8_14 b8_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b8_16 b8_17) (joinBlocks b8_18 b8_19)) (joinBlocks (joinBlocks b8_20 b8_21) (joinBlocks b8_22 b8_23))) (joinBlocks (joinBlocks (joinBlocks b8_24 b8_25) (joinBlocks b8_26 b8_27)) (joinBlocks (joinBlocks b8_28 b8_29) (joinBlocks b8_30 b8_31)))))

theorem cert8 : case8.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case8) (a := 50) (K := 1999) (d := 16) (v := 639607378667)
    rfl total8 (by decide +kernel)

private def case9 : Table := ⟨16, [], [5,11,17,23,29], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198),(53,2,394850288)]⟩


set_option maxRecDepth 5000 in
private theorem b9_0 : block case9.cost 0 11 = 549380205555 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_1 : block case9.cost 2048 11 = 25394535368 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_2 : block case9.cost 4096 11 = 13820870692 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_3 : block case9.cost 6144 11 = 8599641542 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_4 : block case9.cost 8192 11 = 7275401317 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_5 : block case9.cost 10240 11 = 4803575121 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_6 : block case9.cost 12288 11 = 4209335015 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_7 : block case9.cost 14336 11 = 3756229445 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_8 : block case9.cost 16384 11 = 3145530670 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_9 : block case9.cost 18432 11 = 2272974826 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_10 : block case9.cost 20480 11 = 1967226478 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_11 : block case9.cost 22528 11 = 1826578697 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_12 : block case9.cost 24576 11 = 1521638752 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_13 : block case9.cost 26624 11 = 1314261357 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_14 : block case9.cost 28672 11 = 1326337351 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_15 : block case9.cost 30720 11 = 1055388629 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_16 : block case9.cost 32768 11 = 964305107 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_17 : block case9.cost 34816 11 = 796695083 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_18 : block case9.cost 36864 11 = 728593673 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_19 : block case9.cost 38912 11 = 587949099 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_20 : block case9.cost 40960 11 = 514409282 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_21 : block case9.cost 43008 11 = 410646252 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_22 : block case9.cost 45056 11 = 360409380 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_23 : block case9.cost 47104 11 = 331858527 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_24 : block case9.cost 49152 11 = 286591839 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_25 : block case9.cost 51200 11 = 256655807 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_26 : block case9.cost 53248 11 = 192145558 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_27 : block case9.cost 55296 11 = 166062298 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_28 : block case9.cost 57344 11 = 121885189 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_29 : block case9.cost 59392 11 = 72749585 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_30 : block case9.cost 61440 11 = 44514738 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b9_31 : block case9.cost 63488 11 = 15385965 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total9 : block case9.cost 0 16 = 637520588197 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b9_0 b9_1) (joinBlocks b9_2 b9_3)) (joinBlocks (joinBlocks b9_4 b9_5) (joinBlocks b9_6 b9_7))) (joinBlocks (joinBlocks (joinBlocks b9_8 b9_9) (joinBlocks b9_10 b9_11)) (joinBlocks (joinBlocks b9_12 b9_13) (joinBlocks b9_14 b9_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b9_16 b9_17) (joinBlocks b9_18 b9_19)) (joinBlocks (joinBlocks b9_20 b9_21) (joinBlocks b9_22 b9_23))) (joinBlocks (joinBlocks (joinBlocks b9_24 b9_25) (joinBlocks b9_26 b9_27)) (joinBlocks (joinBlocks b9_28 b9_29) (joinBlocks b9_30 b9_31)))))

theorem cert9 : case9.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case9) (a := 50) (K := 1999) (d := 16) (v := 637520588197)
    rfl total9 (by decide +kernel)

private def case10 : Table := ⟨16, [], [5,11,17,23], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198),(29,2,376533069)]⟩


set_option maxRecDepth 5000 in
private theorem b10_0 : block case10.cost 0 11 = 550980490008 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_1 : block case10.cost 2048 11 = 25077572646 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_2 : block case10.cost 4096 11 = 13471872387 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_3 : block case10.cost 6144 11 = 8444327410 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_4 : block case10.cost 8192 11 = 6986835478 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_5 : block case10.cost 10240 11 = 4653516266 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_6 : block case10.cost 12288 11 = 4151753777 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_7 : block case10.cost 14336 11 = 3601346308 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_8 : block case10.cost 16384 11 = 3149010150 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_9 : block case10.cost 18432 11 = 2309132590 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_10 : block case10.cost 20480 11 = 1968618442 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_11 : block case10.cost 22528 11 = 1851219166 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_12 : block case10.cost 24576 11 = 1476669605 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_13 : block case10.cost 26624 11 = 1292100623 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_14 : block case10.cost 28672 11 = 1288819615 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_15 : block case10.cost 30720 11 = 1040023651 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_16 : block case10.cost 32768 11 = 949816442 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_17 : block case10.cost 34816 11 = 796003104 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_18 : block case10.cost 36864 11 = 727626113 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_19 : block case10.cost 38912 11 = 567347788 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_20 : block case10.cost 40960 11 = 514591280 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_21 : block case10.cost 43008 11 = 380676684 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_22 : block case10.cost 45056 11 = 353667286 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_23 : block case10.cost 47104 11 = 320619045 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_24 : block case10.cost 49152 11 = 277280097 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_25 : block case10.cost 51200 11 = 252805634 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_26 : block case10.cost 53248 11 = 179294951 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_27 : block case10.cost 55296 11 = 168603317 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_28 : block case10.cost 57344 11 = 116090511 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_29 : block case10.cost 59392 11 = 68832647 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_30 : block case10.cost 61440 11 = 44113250 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b10_31 : block case10.cost 63488 11 = 15461500 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total10 : block case10.cost 0 16 = 637476137771 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b10_0 b10_1) (joinBlocks b10_2 b10_3)) (joinBlocks (joinBlocks b10_4 b10_5) (joinBlocks b10_6 b10_7))) (joinBlocks (joinBlocks (joinBlocks b10_8 b10_9) (joinBlocks b10_10 b10_11)) (joinBlocks (joinBlocks b10_12 b10_13) (joinBlocks b10_14 b10_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b10_16 b10_17) (joinBlocks b10_18 b10_19)) (joinBlocks (joinBlocks b10_20 b10_21) (joinBlocks b10_22 b10_23))) (joinBlocks (joinBlocks (joinBlocks b10_24 b10_25) (joinBlocks b10_26 b10_27)) (joinBlocks (joinBlocks b10_28 b10_29) (joinBlocks b10_30 b10_31)))))

theorem cert10 : case10.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case10) (a := 50) (K := 1999) (d := 16) (v := 637476137771)
    rfl total10 (by decide +kernel)

private def case11 : Table := ⟨16, [], [5,11,17], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(31,1,1596662451),(37,1,1335403968),(43,1,255130198),(23,2,1071252710)]⟩


set_option maxRecDepth 5000 in
private theorem b11_0 : block case11.cost 0 11 = 549364796604 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_1 : block case11.cost 2048 11 = 24644730982 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_2 : block case11.cost 4096 11 = 13280880822 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_3 : block case11.cost 6144 11 = 8317825783 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_4 : block case11.cost 8192 11 = 6969358389 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_5 : block case11.cost 10240 11 = 4516585492 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_6 : block case11.cost 12288 11 = 3961836198 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_7 : block case11.cost 14336 11 = 3706010535 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_8 : block case11.cost 16384 11 = 3021634130 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_9 : block case11.cost 18432 11 = 2196871161 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_10 : block case11.cost 20480 11 = 1877968518 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_11 : block case11.cost 22528 11 = 1799698667 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_12 : block case11.cost 24576 11 = 1500551000 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_13 : block case11.cost 26624 11 = 1312155816 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_14 : block case11.cost 28672 11 = 1270436525 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_15 : block case11.cost 30720 11 = 1038104207 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_16 : block case11.cost 32768 11 = 921920374 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_17 : block case11.cost 34816 11 = 796970953 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_18 : block case11.cost 36864 11 = 728348251 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_19 : block case11.cost 38912 11 = 559733296 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_20 : block case11.cost 40960 11 = 514478895 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_21 : block case11.cost 43008 11 = 403377635 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_22 : block case11.cost 45056 11 = 366234355 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_23 : block case11.cost 47104 11 = 309048167 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_24 : block case11.cost 49152 11 = 272953636 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_25 : block case11.cost 51200 11 = 260264806 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_26 : block case11.cost 53248 11 = 176575736 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_27 : block case11.cost 55296 11 = 161309361 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_28 : block case11.cost 57344 11 = 118194309 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_29 : block case11.cost 59392 11 = 67701901 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_30 : block case11.cost 61440 11 = 45245620 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b11_31 : block case11.cost 63488 11 = 14861886 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total11 : block case11.cost 0 16 = 634496664010 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b11_0 b11_1) (joinBlocks b11_2 b11_3)) (joinBlocks (joinBlocks b11_4 b11_5) (joinBlocks b11_6 b11_7))) (joinBlocks (joinBlocks (joinBlocks b11_8 b11_9) (joinBlocks b11_10 b11_11)) (joinBlocks (joinBlocks b11_12 b11_13) (joinBlocks b11_14 b11_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b11_16 b11_17) (joinBlocks b11_18 b11_19)) (joinBlocks (joinBlocks b11_20 b11_21) (joinBlocks b11_22 b11_23))) (joinBlocks (joinBlocks (joinBlocks b11_24 b11_25) (joinBlocks b11_26 b11_27)) (joinBlocks (joinBlocks b11_28 b11_29) (joinBlocks b11_30 b11_31)))))

theorem cert11 : case11.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case11) (a := 50) (K := 1999) (d := 16) (v := 634496664010)
    rfl total11 (by decide +kernel)

private def case12 : Table := ⟨15, [31], [5,11], [(7,1,10132866432),(13,1,2924740028),(19,1,6531758592),(17,2,2640568881)]⟩


set_option maxRecDepth 5000 in
private theorem b12_0 : block case12.cost 0 11 = 520373497555 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_1 : block case12.cost 2048 11 = 24614813265 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_2 : block case12.cost 4096 11 = 13728628843 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_3 : block case12.cost 6144 11 = 8371646127 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_4 : block case12.cost 8192 11 = 6264306680 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_5 : block case12.cost 10240 11 = 3960099262 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_6 : block case12.cost 12288 11 = 3354986904 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_7 : block case12.cost 14336 11 = 2493564981 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_8 : block case12.cost 16384 11 = 2006917537 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_9 : block case12.cost 18432 11 = 1418140314 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_10 : block case12.cost 20480 11 = 1045874857 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_11 : block case12.cost 22528 11 = 863882956 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_12 : block case12.cost 24576 11 = 556739790 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_13 : block case12.cost 26624 11 = 371511427 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_14 : block case12.cost 28672 11 = 237073769 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b12_15 : block case12.cost 30720 11 = 65860560 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total12 : block case12.cost 0 15 = 589727544827 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b12_0 b12_1) (joinBlocks b12_2 b12_3)) (joinBlocks (joinBlocks b12_4 b12_5) (joinBlocks b12_6 b12_7))) (joinBlocks (joinBlocks (joinBlocks b12_8 b12_9) (joinBlocks b12_10 b12_11)) (joinBlocks (joinBlocks b12_12 b12_13) (joinBlocks b12_14 b12_15))))

theorem cert12 : case12.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case12) (a := 50) (K := 1999) (d := 15) (v := 589727544827)
    rfl total12 (by decide +kernel)

private def case13 : Table := ⟨15, [37], [5,11], [(7,1,10132866432),(13,1,2924740028),(19,1,2598436401),(17,2,2640568881),(31,1,1581403662)]⟩


set_option maxRecDepth 5000 in
private theorem b13_0 : block case13.cost 0 11 = 530891893215 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_1 : block case13.cost 2048 11 = 23667940344 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_2 : block case13.cost 4096 11 = 13377379524 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_3 : block case13.cost 6144 11 = 7813495698 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_4 : block case13.cost 8192 11 = 6109033217 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_5 : block case13.cost 10240 11 = 3896846695 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_6 : block case13.cost 12288 11 = 3229376380 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_7 : block case13.cost 14336 11 = 2493564981 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_8 : block case13.cost 16384 11 = 1954415350 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_9 : block case13.cost 18432 11 = 1376587081 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_10 : block case13.cost 20480 11 = 1009893072 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_11 : block case13.cost 22528 11 = 839466309 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_12 : block case13.cost 24576 11 = 538018272 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_13 : block case13.cost 26624 11 = 359791564 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_14 : block case13.cost 28672 11 = 237073769 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b13_15 : block case13.cost 30720 11 = 62298617 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total13 : block case13.cost 0 15 = 597857074088 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b13_0 b13_1) (joinBlocks b13_2 b13_3)) (joinBlocks (joinBlocks b13_4 b13_5) (joinBlocks b13_6 b13_7))) (joinBlocks (joinBlocks (joinBlocks b13_8 b13_9) (joinBlocks b13_10 b13_11)) (joinBlocks (joinBlocks b13_12 b13_13) (joinBlocks b13_14 b13_15))))

theorem cert13 : case13.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case13) (a := 50) (K := 1999) (d := 15) (v := 597857074088)
    rfl total13 (by decide +kernel)

private def case14 : Table := ⟨16, [], [5,11], [(7,1,10148125221),(13,1,2939998817),(19,1,6547017381),(17,2,2655827670),(31,1,1596662451),(37,1,1335403968)]⟩


set_option maxRecDepth 5000 in
private theorem b14_0 : block case14.cost 0 11 = 544633828657 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_1 : block case14.cost 2048 11 = 24528636426 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_2 : block case14.cost 4096 11 = 14055876706 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_3 : block case14.cost 6144 11 = 8641628518 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_4 : block case14.cost 8192 11 = 7093559801 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_5 : block case14.cost 10240 11 = 4627009530 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_6 : block case14.cost 12288 11 = 4197335160 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_7 : block case14.cost 14336 11 = 3540559678 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_8 : block case14.cost 16384 11 = 2983074825 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_9 : block case14.cost 18432 11 = 2311614024 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_10 : block case14.cost 20480 11 = 1941108981 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_11 : block case14.cost 22528 11 = 1878823096 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_12 : block case14.cost 24576 11 = 1475524944 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_13 : block case14.cost 26624 11 = 1315673137 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_14 : block case14.cost 28672 11 = 1343388981 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_15 : block case14.cost 30720 11 = 1006762893 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_16 : block case14.cost 32768 11 = 920478962 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_17 : block case14.cost 34816 11 = 720332407 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_18 : block case14.cost 36864 11 = 750791089 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_19 : block case14.cost 38912 11 = 558604950 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_20 : block case14.cost 40960 11 = 498128049 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_21 : block case14.cost 43008 11 = 410609347 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_22 : block case14.cost 45056 11 = 353263676 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_23 : block case14.cost 47104 11 = 325756693 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_24 : block case14.cost 49152 11 = 271605335 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_25 : block case14.cost 51200 11 = 256278771 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_26 : block case14.cost 53248 11 = 182768883 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_27 : block case14.cost 55296 11 = 161657339 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_28 : block case14.cost 57344 11 = 117676317 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_29 : block case14.cost 59392 11 = 70305147 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_30 : block case14.cost 61440 11 = 42262644 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b14_31 : block case14.cost 63488 11 = 15429473 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total14 : block case14.cost 0 16 = 631230354439 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b14_0 b14_1) (joinBlocks b14_2 b14_3)) (joinBlocks (joinBlocks b14_4 b14_5) (joinBlocks b14_6 b14_7))) (joinBlocks (joinBlocks (joinBlocks b14_8 b14_9) (joinBlocks b14_10 b14_11)) (joinBlocks (joinBlocks b14_12 b14_13) (joinBlocks b14_14 b14_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b14_16 b14_17) (joinBlocks b14_18 b14_19)) (joinBlocks (joinBlocks b14_20 b14_21) (joinBlocks b14_22 b14_23))) (joinBlocks (joinBlocks (joinBlocks b14_24 b14_25) (joinBlocks b14_26 b14_27)) (joinBlocks (joinBlocks b14_28 b14_29) (joinBlocks b14_30 b14_31)))))

theorem cert14 : case14.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case14) (a := 50) (K := 1999) (d := 16) (v := 631230354439)
    rfl total14 (by decide +kernel)

private def case15 : Table := ⟨15, [19], [5], [(7,1,10132866432),(13,1,2924740028),(11,2,4095201877)]⟩


set_option maxRecDepth 5000 in
private theorem b15_0 : block case15.cost 0 11 = 520302269704 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_1 : block case15.cost 2048 11 = 25925317355 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_2 : block case15.cost 4096 11 = 13770751420 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_3 : block case15.cost 6144 11 = 8611110976 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_4 : block case15.cost 8192 11 = 6278603853 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_5 : block case15.cost 10240 11 = 4032987790 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_6 : block case15.cost 12288 11 = 3401656527 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_7 : block case15.cost 14336 11 = 2670997844 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_8 : block case15.cost 16384 11 = 2060461138 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_9 : block case15.cost 18432 11 = 1324002933 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_10 : block case15.cost 20480 11 = 1103953679 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_11 : block case15.cost 22528 11 = 835000495 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_12 : block case15.cost 24576 11 = 564701079 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_13 : block case15.cost 26624 11 = 379896213 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_14 : block case15.cost 28672 11 = 234534006 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b15_15 : block case15.cost 30720 11 = 68782769 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total15 : block case15.cost 0 15 = 591565027781 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b15_0 b15_1) (joinBlocks b15_2 b15_3)) (joinBlocks (joinBlocks b15_4 b15_5) (joinBlocks b15_6 b15_7))) (joinBlocks (joinBlocks (joinBlocks b15_8 b15_9) (joinBlocks b15_10 b15_11)) (joinBlocks (joinBlocks b15_12 b15_13) (joinBlocks b15_14 b15_15))))

theorem cert15 : case15.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case15) (a := 50) (K := 1999) (d := 15) (v := 591565027781)
    rfl total15 (by decide +kernel)

private def case16 : Table := ⟨15, [31], [5,17], [(7,1,10132866432),(13,1,2924740028),(11,2,4095201877),(19,1,6531758592)]⟩


set_option maxRecDepth 5000 in
private theorem b16_0 : block case16.cost 0 11 = 516320246947 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_1 : block case16.cost 2048 11 = 24137768365 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_2 : block case16.cost 4096 11 = 12831540814 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_3 : block case16.cost 6144 11 = 7873735920 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_4 : block case16.cost 8192 11 = 6049688368 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_5 : block case16.cost 10240 11 = 3807348256 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_6 : block case16.cost 12288 11 = 3220223311 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_7 : block case16.cost 14336 11 = 2500762469 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_8 : block case16.cost 16384 11 = 1949530428 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_9 : block case16.cost 18432 11 = 1265700044 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_10 : block case16.cost 20480 11 = 1074939548 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_11 : block case16.cost 22528 11 = 790194943 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_12 : block case16.cost 24576 11 = 530448606 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_13 : block case16.cost 26624 11 = 341659209 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_14 : block case16.cost 28672 11 = 224672152 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b16_15 : block case16.cost 30720 11 = 62731880 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total16 : block case16.cost 0 15 = 582981191260 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b16_0 b16_1) (joinBlocks b16_2 b16_3)) (joinBlocks (joinBlocks b16_4 b16_5) (joinBlocks b16_6 b16_7))) (joinBlocks (joinBlocks (joinBlocks b16_8 b16_9) (joinBlocks b16_10 b16_11)) (joinBlocks (joinBlocks b16_12 b16_13) (joinBlocks b16_14 b16_15))))

theorem cert16 : case16.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case16) (a := 50) (K := 1999) (d := 15) (v := 582981191260)
    rfl total16 (by decide +kernel)

private def case17 : Table := ⟨16, [], [5,17], [(7,1,10148125221),(13,1,2939998817),(11,2,4110460666),(19,1,6547017381),(31,1,1596662451)]⟩


set_option maxRecDepth 5000 in
private theorem b17_0 : block case17.cost 0 11 = 543819718389 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_1 : block case17.cost 2048 11 = 24335304619 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_2 : block case17.cost 4096 11 = 13624700670 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_3 : block case17.cost 6144 11 = 8322665565 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_4 : block case17.cost 8192 11 = 6920233534 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_5 : block case17.cost 10240 11 = 4720658185 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_6 : block case17.cost 12288 11 = 4132210439 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_7 : block case17.cost 14336 11 = 3599395277 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_8 : block case17.cost 16384 11 = 2980402260 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_9 : block case17.cost 18432 11 = 2159716841 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_10 : block case17.cost 20480 11 = 2030779048 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_11 : block case17.cost 22528 11 = 1742340792 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_12 : block case17.cost 24576 11 = 1427254428 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_13 : block case17.cost 26624 11 = 1250711450 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_14 : block case17.cost 28672 11 = 1308046171 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_15 : block case17.cost 30720 11 = 974697277 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_16 : block case17.cost 32768 11 = 891691145 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_17 : block case17.cost 34816 11 = 719628051 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_18 : block case17.cost 36864 11 = 717428465 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_19 : block case17.cost 38912 11 = 597165263 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_20 : block case17.cost 40960 11 = 514022860 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_21 : block case17.cost 43008 11 = 372145392 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_22 : block case17.cost 45056 11 = 367103381 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_23 : block case17.cost 47104 11 = 315327526 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_24 : block case17.cost 49152 11 = 272378957 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_25 : block case17.cost 51200 11 = 241218681 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_26 : block case17.cost 53248 11 = 176675954 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_27 : block case17.cost 55296 11 = 158905421 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_28 : block case17.cost 57344 11 = 110004764 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_29 : block case17.cost 59392 11 = 67105031 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_30 : block case17.cost 61440 11 = 43062918 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b17_31 : block case17.cost 63488 11 = 14413053 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total17 : block case17.cost 0 16 = 628927111807 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b17_0 b17_1) (joinBlocks b17_2 b17_3)) (joinBlocks (joinBlocks b17_4 b17_5) (joinBlocks b17_6 b17_7))) (joinBlocks (joinBlocks (joinBlocks b17_8 b17_9) (joinBlocks b17_10 b17_11)) (joinBlocks (joinBlocks b17_12 b17_13) (joinBlocks b17_14 b17_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b17_16 b17_17) (joinBlocks b17_18 b17_19)) (joinBlocks (joinBlocks b17_20 b17_21) (joinBlocks b17_22 b17_23))) (joinBlocks (joinBlocks (joinBlocks b17_24 b17_25) (joinBlocks b17_26 b17_27)) (joinBlocks (joinBlocks b17_28 b17_29) (joinBlocks b17_30 b17_31)))))

theorem cert17 : case17.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case17) (a := 50) (K := 1999) (d := 16) (v := 628927111807)
    rfl total17 (by decide +kernel)

private def case18 : Table := ⟨16, [], [5], [(7,1,10148125221),(13,1,2939998817),(11,2,4110460666),(19,1,6547017381),(17,2,1713714594)]⟩


set_option maxRecDepth 5000 in
private theorem b18_0 : block case18.cost 0 11 = 544311494435 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_1 : block case18.cost 2048 11 = 23784648631 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_2 : block case18.cost 4096 11 = 13494578318 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_3 : block case18.cost 6144 11 = 8478155230 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_4 : block case18.cost 8192 11 = 6824120067 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_5 : block case18.cost 10240 11 = 4487585993 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_6 : block case18.cost 12288 11 = 4115531056 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_7 : block case18.cost 14336 11 = 3285725720 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_8 : block case18.cost 16384 11 = 2857119519 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_9 : block case18.cost 18432 11 = 2125166302 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_10 : block case18.cost 20480 11 = 1943443654 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_11 : block case18.cost 22528 11 = 1715333207 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_12 : block case18.cost 24576 11 = 1405235822 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_13 : block case18.cost 26624 11 = 1232597148 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_14 : block case18.cost 28672 11 = 1214953119 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_15 : block case18.cost 30720 11 = 959494990 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_16 : block case18.cost 32768 11 = 863439053 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_17 : block case18.cost 34816 11 = 657169229 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_18 : block case18.cost 36864 11 = 750124540 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_19 : block case18.cost 38912 11 = 557320747 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_20 : block case18.cost 40960 11 = 488874131 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_21 : block case18.cost 43008 11 = 379164084 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_22 : block case18.cost 45056 11 = 367845640 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_23 : block case18.cost 47104 11 = 310223392 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_24 : block case18.cost 49152 11 = 257366885 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_25 : block case18.cost 51200 11 = 229737249 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_26 : block case18.cost 53248 11 = 170686640 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_27 : block case18.cost 55296 11 = 153984681 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_28 : block case18.cost 57344 11 = 106245642 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_29 : block case18.cost 59392 11 = 67626590 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_30 : block case18.cost 61440 11 = 42507364 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b18_31 : block case18.cost 63488 11 = 13864292 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total18 : block case18.cost 0 16 = 627651363370 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b18_0 b18_1) (joinBlocks b18_2 b18_3)) (joinBlocks (joinBlocks b18_4 b18_5) (joinBlocks b18_6 b18_7))) (joinBlocks (joinBlocks (joinBlocks b18_8 b18_9) (joinBlocks b18_10 b18_11)) (joinBlocks (joinBlocks b18_12 b18_13) (joinBlocks b18_14 b18_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b18_16 b18_17) (joinBlocks b18_18 b18_19)) (joinBlocks (joinBlocks b18_20 b18_21) (joinBlocks b18_22 b18_23))) (joinBlocks (joinBlocks (joinBlocks b18_24 b18_25) (joinBlocks b18_26 b18_27)) (joinBlocks (joinBlocks b18_28 b18_29) (joinBlocks b18_30 b18_31)))))

theorem cert18 : case18.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case18) (a := 50) (K := 1999) (d := 16) (v := 627651363370)
    rfl total18 (by decide +kernel)

private def case19 : Table := ⟨15, [7], [], [(5,2,9028233930)]⟩


set_option maxRecDepth 5000 in
private theorem b19_0 : block case19.cost 0 11 = 509384911119 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_1 : block case19.cost 2048 11 = 30523461802 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_2 : block case19.cost 4096 11 = 14540213470 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_3 : block case19.cost 6144 11 = 9230913062 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_4 : block case19.cost 8192 11 = 6580865098 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_5 : block case19.cost 10240 11 = 4808236019 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_6 : block case19.cost 12288 11 = 3561547280 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_7 : block case19.cost 14336 11 = 2821576975 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_8 : block case19.cost 16384 11 = 2184135716 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_9 : block case19.cost 18432 11 = 1627688689 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_10 : block case19.cost 20480 11 = 1182536792 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_11 : block case19.cost 22528 11 = 897387360 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_12 : block case19.cost 24576 11 = 610198059 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_13 : block case19.cost 26624 11 = 458442178 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_14 : block case19.cost 28672 11 = 241431746 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b19_15 : block case19.cost 30720 11 = 75106253 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total19 : block case19.cost 0 15 = 588728651618 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b19_0 b19_1) (joinBlocks b19_2 b19_3)) (joinBlocks (joinBlocks b19_4 b19_5) (joinBlocks b19_6 b19_7))) (joinBlocks (joinBlocks (joinBlocks b19_8 b19_9) (joinBlocks b19_10 b19_11)) (joinBlocks (joinBlocks b19_12 b19_13) (joinBlocks b19_14 b19_15))))

theorem cert19 : case19.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case19) (a := 50) (K := 1999) (d := 15) (v := 588728651618)
    rfl total19 (by decide +kernel)

private def case20 : Table := ⟨15, [13], [], [(5,2,9028233930),(7,1,5452410772)]⟩


set_option maxRecDepth 5000 in
private theorem b20_0 : block case20.cost 0 11 = 521382835599 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_1 : block case20.cost 2048 11 = 26166334934 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_2 : block case20.cost 4096 11 = 12525474819 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_3 : block case20.cost 6144 11 = 7590829602 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_4 : block case20.cost 8192 11 = 5343778145 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_5 : block case20.cost 10240 11 = 4158059177 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_6 : block case20.cost 12288 11 = 2891871599 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_7 : block case20.cost 14336 11 = 2336865491 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_8 : block case20.cost 16384 11 = 1854233054 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_9 : block case20.cost 18432 11 = 1288585943 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_10 : block case20.cost 20480 11 = 945459083 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_11 : block case20.cost 22528 11 = 751430198 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_12 : block case20.cost 24576 11 = 500938877 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_13 : block case20.cost 26624 11 = 356137423 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_14 : block case20.cost 28672 11 = 213373056 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b20_15 : block case20.cost 30720 11 = 62283029 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total20 : block case20.cost 0 15 = 588368490029 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b20_0 b20_1) (joinBlocks b20_2 b20_3)) (joinBlocks (joinBlocks b20_4 b20_5) (joinBlocks b20_6 b20_7))) (joinBlocks (joinBlocks (joinBlocks b20_8 b20_9) (joinBlocks b20_10 b20_11)) (joinBlocks (joinBlocks b20_12 b20_13) (joinBlocks b20_14 b20_15))))

theorem cert20 : case20.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case20) (a := 50) (K := 1999) (d := 15) (v := 588368490029)
    rfl total20 (by decide +kernel)

private def case21 : Table := ⟨15, [19], [11], [(5,2,4959914612),(7,1,10132866432),(13,1,2924740028)]⟩


set_option maxRecDepth 5000 in
private theorem b21_0 : block case21.cost 0 11 = 524958593043 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_1 : block case21.cost 2048 11 = 22550618190 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_2 : block case21.cost 4096 11 = 11730831380 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_3 : block case21.cost 6144 11 = 7002862149 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_4 : block case21.cost 8192 11 = 4861887889 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_5 : block case21.cost 10240 11 = 3668008967 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_6 : block case21.cost 12288 11 = 2629497411 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_7 : block case21.cost 14336 11 = 2159931714 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_8 : block case21.cost 16384 11 = 1750893640 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_9 : block case21.cost 18432 11 = 1142850290 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_10 : block case21.cost 20480 11 = 864463230 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_11 : block case21.cost 22528 11 = 706744688 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_12 : block case21.cost 24576 11 = 482540916 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_13 : block case21.cost 26624 11 = 332387977 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_14 : block case21.cost 28672 11 = 200820504 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b21_15 : block case21.cost 30720 11 = 59034026 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total21 : block case21.cost 0 15 = 585101966014 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b21_0 b21_1) (joinBlocks b21_2 b21_3)) (joinBlocks (joinBlocks b21_4 b21_5) (joinBlocks b21_6 b21_7))) (joinBlocks (joinBlocks (joinBlocks b21_8 b21_9) (joinBlocks b21_10 b21_11)) (joinBlocks (joinBlocks b21_12 b21_13) (joinBlocks b21_14 b21_15))))

theorem cert21 : case21.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case21) (a := 50) (K := 1999) (d := 15) (v := 585101966014)
    rfl total21 (by decide +kernel)

private def case22 : Table := ⟨16, [], [11], [(5,2,9043492719),(7,1,10148125221),(13,1,2939998817),(19,1,6547017381)]⟩


set_option maxRecDepth 5000 in
private theorem b22_0 : block case22.cost 0 11 = 541878936342 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_1 : block case22.cost 2048 11 = 21795960111 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_2 : block case22.cost 4096 11 = 11715178691 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_3 : block case22.cost 6144 11 = 7356322177 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_4 : block case22.cost 8192 11 = 5609991006 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_5 : block case22.cost 10240 11 = 4412266136 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_6 : block case22.cost 12288 11 = 3334177146 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_7 : block case22.cost 14336 11 = 2955915686 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_8 : block case22.cost 16384 11 = 2567800982 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_9 : block case22.cost 18432 11 = 1878004429 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_10 : block case22.cost 20480 11 = 1629139596 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_11 : block case22.cost 22528 11 = 1501172531 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_12 : block case22.cost 24576 11 = 1289820724 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_13 : block case22.cost 26624 11 = 1128461702 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_14 : block case22.cost 28672 11 = 1125852790 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_15 : block case22.cost 30720 11 = 893419762 := by
  rw [block_pool,pool15]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_16 : block case22.cost 32768 11 = 776467718 := by
  rw [block_pool,pool16]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_17 : block case22.cost 34816 11 = 644011579 := by
  rw [block_pool,pool17]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_18 : block case22.cost 36864 11 = 628081780 := by
  rw [block_pool,pool18]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_19 : block case22.cost 38912 11 = 489837490 := by
  rw [block_pool,pool19]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_20 : block case22.cost 40960 11 = 437437356 := by
  rw [block_pool,pool20]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_21 : block case22.cost 43008 11 = 343100299 := by
  rw [block_pool,pool21]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_22 : block case22.cost 45056 11 = 346704988 := by
  rw [block_pool,pool22]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_23 : block case22.cost 47104 11 = 281331630 := by
  rw [block_pool,pool23]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_24 : block case22.cost 49152 11 = 238845941 := by
  rw [block_pool,pool24]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_25 : block case22.cost 51200 11 = 210424161 := by
  rw [block_pool,pool25]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_26 : block case22.cost 53248 11 = 142108777 := by
  rw [block_pool,pool26]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_27 : block case22.cost 55296 11 = 128792827 := by
  rw [block_pool,pool27]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_28 : block case22.cost 57344 11 = 101153539 := by
  rw [block_pool,pool28]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_29 : block case22.cost 59392 11 = 61155253 := by
  rw [block_pool,pool29]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_30 : block case22.cost 61440 11 = 41399970 := by
  rw [block_pool,pool30]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b22_31 : block case22.cost 63488 11 = 12568661 := by
  rw [block_pool,pool31]
  decide +kernel

private theorem total22 : block case22.cost 0 16 = 615955841780 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks b22_0 b22_1) (joinBlocks b22_2 b22_3)) (joinBlocks (joinBlocks b22_4 b22_5) (joinBlocks b22_6 b22_7))) (joinBlocks (joinBlocks (joinBlocks b22_8 b22_9) (joinBlocks b22_10 b22_11)) (joinBlocks (joinBlocks b22_12 b22_13) (joinBlocks b22_14 b22_15)))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks b22_16 b22_17) (joinBlocks b22_18 b22_19)) (joinBlocks (joinBlocks b22_20 b22_21) (joinBlocks b22_22 b22_23))) (joinBlocks (joinBlocks (joinBlocks b22_24 b22_25) (joinBlocks b22_26 b22_27)) (joinBlocks (joinBlocks b22_28 b22_29) (joinBlocks b22_30 b22_31)))))

theorem cert22 : case22.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case22) (a := 50) (K := 1999) (d := 16) (v := 615955841780)
    rfl total22 (by decide +kernel)

private def case23 : Table := ⟨15, [19], [], [(5,2,4959914612),(7,1,10132866432),(13,1,2924740028),(11,2,4068319318)]⟩


set_option maxRecDepth 5000 in
private theorem b23_0 : block case23.cost 0 11 = 515022086233 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_1 : block case23.cost 2048 11 = 20671139180 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_2 : block case23.cost 4096 11 = 10528658295 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_3 : block case23.cost 6144 11 = 6548431817 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_4 : block case23.cost 8192 11 = 4406911583 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_5 : block case23.cost 10240 11 = 3266719185 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_6 : block case23.cost 12288 11 = 2443577489 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_7 : block case23.cost 14336 11 = 2013396790 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_8 : block case23.cost 16384 11 = 1559612883 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_9 : block case23.cost 18432 11 = 971943223 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_10 : block case23.cost 20480 11 = 801366877 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_11 : block case23.cost 22528 11 = 635248043 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_12 : block case23.cost 24576 11 = 448432934 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_13 : block case23.cost 26624 11 = 299944870 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_14 : block case23.cost 28672 11 = 176581469 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b23_15 : block case23.cost 30720 11 = 51204204 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total23 : block case23.cost 0 15 = 569845255075 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b23_0 b23_1) (joinBlocks b23_2 b23_3)) (joinBlocks (joinBlocks b23_4 b23_5) (joinBlocks b23_6 b23_7))) (joinBlocks (joinBlocks (joinBlocks b23_8 b23_9) (joinBlocks b23_10 b23_11)) (joinBlocks (joinBlocks b23_12 b23_13) (joinBlocks b23_14 b23_15))))

theorem cert23 : case23.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case23) (a := 50) (K := 1999) (d := 15) (v := 569845255075)
    rfl total23 (by decide +kernel)

private def case24 : Table := ⟨15, [], [], [(5,2,6387665049),(7,1,10132866432),(13,1,2924740028),(11,2,2640568881),(19,1,6531758592)]⟩


set_option maxRecDepth 5000 in
private theorem b24_0 : block case24.cost 0 11 = 542926684366 := by
  rw [block_pool,pool0]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_1 : block case24.cost 2048 11 = 19162634143 := by
  rw [block_pool,pool1]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_2 : block case24.cost 4096 11 = 9723393641 := by
  rw [block_pool,pool2]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_3 : block case24.cost 6144 11 = 6016882083 := by
  rw [block_pool,pool3]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_4 : block case24.cost 8192 11 = 4328239488 := by
  rw [block_pool,pool4]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_5 : block case24.cost 10240 11 = 3095449014 := by
  rw [block_pool,pool5]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_6 : block case24.cost 12288 11 = 2309023829 := by
  rw [block_pool,pool6]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_7 : block case24.cost 14336 11 = 1909112211 := by
  rw [block_pool,pool7]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_8 : block case24.cost 16384 11 = 1473565105 := by
  rw [block_pool,pool8]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_9 : block case24.cost 18432 11 = 913640334 := by
  rw [block_pool,pool9]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_10 : block case24.cost 20480 11 = 787206447 := by
  rw [block_pool,pool10]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_11 : block case24.cost 22528 11 = 590442491 := by
  rw [block_pool,pool11]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_12 : block case24.cost 24576 11 = 431738136 := by
  rw [block_pool,pool12]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_13 : block case24.cost 26624 11 = 272043989 := by
  rw [block_pool,pool13]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_14 : block case24.cost 28672 11 = 170827626 := by
  rw [block_pool,pool14]
  decide +kernel
set_option maxRecDepth 5000 in
private theorem b24_15 : block case24.cost 30720 11 = 48167553 := by
  rw [block_pool,pool15]
  decide +kernel

private theorem total24 : block case24.cost 0 15 = 594159050456 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks b24_0 b24_1) (joinBlocks b24_2 b24_3)) (joinBlocks (joinBlocks b24_4 b24_5) (joinBlocks b24_6 b24_7))) (joinBlocks (joinBlocks (joinBlocks b24_8 b24_9) (joinBlocks b24_10 b24_11)) (joinBlocks (joinBlocks b24_12 b24_13) (joinBlocks b24_14 b24_15))))

theorem cert24 : case24.budget 50 1999 ≤ 693147180300 :=
  budgetFromTable (c := case24) (a := 50) (K := 1999) (d := 15) (v := 594159050456)
    rfl total24 (by decide +kernel)

end NoThreeCount

namespace NoThreeCount
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none fact2_eq)

private theorem fifty {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (mod3 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1)
    (two : 2 ≤ n.factorization 2) : 50 ≤ n.factorization 2 := by
  have lim := count_le_two h
  let small : Table := ⟨5, [], [], []⟩
  let mid : Table := ⟨8, [], [], []⟩
  have valid (d : ℕ) : Valid n ⟨d,[],[],[]⟩ := by
    constructor <;> simp
  have early := certify h (c := small) (valid 5) h3 mod3 (by decide) two
    (K := 5) (by decide +kernel)
  have four : 4 ≤ n.factorization 2 := by omega
  have midCount := certify h (c := small) (valid 5) h3 mod3 (by decide) four
    (K := 10) (by decide +kernel)
  have ten : 10 ≤ n.factorization 2 := by omega
  have large := certify h (c := mid) (valid 8) h3 mod3 (by decide) ten
    (K := 50) (by decide +kernel)
  omega

theorem many_simple {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    2000 ≤ (simples n).card := by
  obtain ⟨_,two,mod3,even,_⟩ := branch_none h (repeated_spec h.2.ne') h3
  rw [← fact2_eq] at two
  have big := fifty h h3 mod3 two
  by_cases e5 : n.factorization 5 ≤ 2
  · by_cases e7 : n.factorization 7 = 1
    · by_cases e13 : n.factorization 13 = 1
      · by_cases e11 : n.factorization 11 ≤ 2
        · by_cases e19 : n.factorization 19 = 1
          · apply certify h (c := case24) (K := 1999) _ h3 mod3 (by decide) big cert24
            constructor
            · intro p hp
              simp only [case24,List.mem_nil_iff] at hp
            · intro p hp
              simp only [case24,List.mem_nil_iff] at hp
            · intro r hr
              simp only [case24,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e11⟩
              · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case23) (K := 1999) _ h3 mod3 (by decide) big cert23
            constructor
            · intro p hp
              simp only [case23,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case23,List.mem_nil_iff] at hp
            · intro r hr
              simp only [case23,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e11⟩
        · by_cases e19 : n.factorization 19 = 1
          · apply certify h (c := case22) (K := 1999) _ h3 mod3 (by decide) big cert22
            constructor
            · intro p hp
              simp only [case22,List.mem_nil_iff] at hp
            · intro p hp
              simp only [case22,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              intro hm
              have parity := even 11 hm (by decide)
              omega
            · intro r hr
              simp only [case22,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case21) (K := 1999) _ h3 mod3 (by decide) big cert21
            constructor
            · intro p hp
              simp only [case21,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case21,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              intro hm
              have parity := even 11 hm (by decide)
              omega
            · intro r hr
              simp only [case21,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e5⟩
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
      · apply certify h (c := case20) (K := 1999) _ h3 mod3 (by decide) big cert20
        constructor
        · intro p hp
          simp only [case20,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          exact e13
        · intro p hp
          simp only [case20,List.mem_nil_iff] at hp
        · intro r hr
          simp only [case20,List.mem_cons,List.mem_nil_iff,or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨by norm_num, by decide, e5⟩
          · exact ⟨by norm_num, by decide, e7.le⟩
    · apply certify h (c := case19) (K := 1999) _ h3 mod3 (by decide) big cert19
      constructor
      · intro p hp
        simp only [case19,List.mem_cons,List.mem_nil_iff,or_false] at hp
        rcases hp with rfl
        exact e7
      · intro p hp
        simp only [case19,List.mem_nil_iff] at hp
      · intro r hr
        simp only [case19,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with rfl
        exact ⟨by norm_num, by decide, e5⟩
  · by_cases e7 : n.factorization 7 = 1
    · by_cases e13 : n.factorization 13 = 1
      · by_cases e11 : n.factorization 11 ≤ 2
        · by_cases e19 : n.factorization 19 = 1
          · by_cases e17 : n.factorization 17 ≤ 2
            · apply certify h (c := case18) (K := 1999) _ h3 mod3 (by decide) big cert18
              constructor
              · intro p hp
                simp only [case18,List.mem_nil_iff] at hp
              · intro p hp
                simp only [case18,List.mem_cons,List.mem_nil_iff,or_false] at hp
                rcases hp with rfl
                intro hm
                have parity := even 5 hm (by decide)
                omega
              · intro r hr
                simp only [case18,List.mem_cons,List.mem_nil_iff,or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl
                · exact ⟨by norm_num, by decide, e7.le⟩
                · exact ⟨by norm_num, by decide, e13.le⟩
                · exact ⟨by norm_num, by decide, e11⟩
                · exact ⟨by norm_num, by decide, e19.le⟩
                · exact ⟨by norm_num, by decide, e17⟩
            · by_cases e31 : n.factorization 31 = 1
              · apply certify h (c := case17) (K := 1999) _ h3 mod3 (by decide) big cert17
                constructor
                · intro p hp
                  simp only [case17,List.mem_nil_iff] at hp
                · intro p hp
                  simp only [case17,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 17 hm (by decide)
                    omega
                · intro r hr
                  simp only [case17,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e11⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
                  · exact ⟨by norm_num, by decide, e31.le⟩
              · apply certify h (c := case16) (K := 1999) _ h3 mod3 (by decide) big cert16
                constructor
                · intro p hp
                  simp only [case16,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl
                  exact e31
                · intro p hp
                  simp only [case16,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 17 hm (by decide)
                    omega
                · intro r hr
                  simp only [case16,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e11⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case15) (K := 1999) _ h3 mod3 (by decide) big cert15
            constructor
            · intro p hp
              simp only [case15,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case15,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              intro hm
              have parity := even 5 hm (by decide)
              omega
            · intro r hr
              simp only [case15,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
              · exact ⟨by norm_num, by decide, e11⟩
        · by_cases e19 : n.factorization 19 = 1
          · by_cases e17 : n.factorization 17 ≤ 2
            · by_cases e31 : n.factorization 31 = 1
              · by_cases e37 : n.factorization 37 = 1
                · apply certify h (c := case14) (K := 1999) _ h3 mod3 (by decide) big cert14
                  constructor
                  · intro p hp
                    simp only [case14,List.mem_nil_iff] at hp
                  · intro p hp
                    simp only [case14,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl | rfl
                    · intro hm
                      have parity := even 5 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 11 hm (by decide)
                      omega
                  · intro r hr
                    simp only [case14,List.mem_cons,List.mem_nil_iff,or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨by norm_num, by decide, e7.le⟩
                    · exact ⟨by norm_num, by decide, e13.le⟩
                    · exact ⟨by norm_num, by decide, e19.le⟩
                    · exact ⟨by norm_num, by decide, e17⟩
                    · exact ⟨by norm_num, by decide, e31.le⟩
                    · exact ⟨by norm_num, by decide, e37.le⟩
                · apply certify h (c := case13) (K := 1999) _ h3 mod3 (by decide) big cert13
                  constructor
                  · intro p hp
                    simp only [case13,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl
                    exact e37
                  · intro p hp
                    simp only [case13,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl | rfl
                    · intro hm
                      have parity := even 5 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 11 hm (by decide)
                      omega
                  · intro r hr
                    simp only [case13,List.mem_cons,List.mem_nil_iff,or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨by norm_num, by decide, e7.le⟩
                    · exact ⟨by norm_num, by decide, e13.le⟩
                    · exact ⟨by norm_num, by decide, e19.le⟩
                    · exact ⟨by norm_num, by decide, e17⟩
                    · exact ⟨by norm_num, by decide, e31.le⟩
              · apply certify h (c := case12) (K := 1999) _ h3 mod3 (by decide) big cert12
                constructor
                · intro p hp
                  simp only [case12,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl
                  exact e31
                · intro p hp
                  simp only [case12,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 11 hm (by decide)
                    omega
                · intro r hr
                  simp only [case12,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
                  · exact ⟨by norm_num, by decide, e17⟩
            · by_cases e31 : n.factorization 31 = 1
              · by_cases e37 : n.factorization 37 = 1
                · by_cases e43 : n.factorization 43 = 1
                  · by_cases e23 : n.factorization 23 ≤ 2
                    · apply certify h (c := case11) (K := 1999) _ h3 mod3 (by decide) big cert11
                      constructor
                      · intro p hp
                        simp only [case11,List.mem_nil_iff] at hp
                      · intro p hp
                        simp only [case11,List.mem_cons,List.mem_nil_iff,or_false] at hp
                        rcases hp with rfl | rfl | rfl
                        · intro hm
                          have parity := even 5 hm (by decide)
                          omega
                        · intro hm
                          have parity := even 11 hm (by decide)
                          omega
                        · intro hm
                          have parity := even 17 hm (by decide)
                          omega
                      · intro r hr
                        simp only [case11,List.mem_cons,List.mem_nil_iff,or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ⟨by norm_num, by decide, e7.le⟩
                        · exact ⟨by norm_num, by decide, e13.le⟩
                        · exact ⟨by norm_num, by decide, e19.le⟩
                        · exact ⟨by norm_num, by decide, e31.le⟩
                        · exact ⟨by norm_num, by decide, e37.le⟩
                        · exact ⟨by norm_num, by decide, e43.le⟩
                        · exact ⟨by norm_num, by decide, e23⟩
                    · by_cases e29 : n.factorization 29 ≤ 2
                      · apply certify h (c := case10) (K := 1999) _ h3 mod3 (by decide) big cert10
                        constructor
                        · intro p hp
                          simp only [case10,List.mem_nil_iff] at hp
                        · intro p hp
                          simp only [case10,List.mem_cons,List.mem_nil_iff,or_false] at hp
                          rcases hp with rfl | rfl | rfl | rfl
                          · intro hm
                            have parity := even 5 hm (by decide)
                            omega
                          · intro hm
                            have parity := even 11 hm (by decide)
                            omega
                          · intro hm
                            have parity := even 17 hm (by decide)
                            omega
                          · intro hm
                            have parity := even 23 hm (by decide)
                            omega
                        · intro r hr
                          simp only [case10,List.mem_cons,List.mem_nil_iff,or_false] at hr
                          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact ⟨by norm_num, by decide, e7.le⟩
                          · exact ⟨by norm_num, by decide, e13.le⟩
                          · exact ⟨by norm_num, by decide, e19.le⟩
                          · exact ⟨by norm_num, by decide, e31.le⟩
                          · exact ⟨by norm_num, by decide, e37.le⟩
                          · exact ⟨by norm_num, by decide, e43.le⟩
                          · exact ⟨by norm_num, by decide, e29⟩
                      · by_cases e53 : n.factorization 53 ≤ 2
                        · apply certify h (c := case9) (K := 1999) _ h3 mod3 (by decide) big cert9
                          constructor
                          · intro p hp
                            simp only [case9,List.mem_nil_iff] at hp
                          · intro p hp
                            simp only [case9,List.mem_cons,List.mem_nil_iff,or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl
                            · intro hm
                              have parity := even 5 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 11 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 17 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 23 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 29 hm (by decide)
                              omega
                          · intro r hr
                            simp only [case9,List.mem_cons,List.mem_nil_iff,or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · exact ⟨by norm_num, by decide, e7.le⟩
                            · exact ⟨by norm_num, by decide, e13.le⟩
                            · exact ⟨by norm_num, by decide, e19.le⟩
                            · exact ⟨by norm_num, by decide, e31.le⟩
                            · exact ⟨by norm_num, by decide, e37.le⟩
                            · exact ⟨by norm_num, by decide, e43.le⟩
                            · exact ⟨by norm_num, by decide, e53⟩
                        · apply certify h (c := case8) (K := 1999) _ h3 mod3 (by decide) big cert8
                          constructor
                          · intro p hp
                            simp only [case8,List.mem_nil_iff] at hp
                          · intro p hp
                            simp only [case8,List.mem_cons,List.mem_nil_iff,or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
                            · intro hm
                              have parity := even 5 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 11 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 17 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 23 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 29 hm (by decide)
                              omega
                            · intro hm
                              have parity := even 53 hm (by decide)
                              omega
                          · intro r hr
                            simp only [case8,List.mem_cons,List.mem_nil_iff,or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                            · exact ⟨by norm_num, by decide, e7.le⟩
                            · exact ⟨by norm_num, by decide, e13.le⟩
                            · exact ⟨by norm_num, by decide, e19.le⟩
                            · exact ⟨by norm_num, by decide, e31.le⟩
                            · exact ⟨by norm_num, by decide, e37.le⟩
                            · exact ⟨by norm_num, by decide, e43.le⟩
                  · apply certify h (c := case7) (K := 1999) _ h3 mod3 (by decide) big cert7
                    constructor
                    · intro p hp
                      simp only [case7,List.mem_cons,List.mem_nil_iff,or_false] at hp
                      rcases hp with rfl
                      exact e43
                    · intro p hp
                      simp only [case7,List.mem_cons,List.mem_nil_iff,or_false] at hp
                      rcases hp with rfl | rfl | rfl
                      · intro hm
                        have parity := even 5 hm (by decide)
                        omega
                      · intro hm
                        have parity := even 11 hm (by decide)
                        omega
                      · intro hm
                        have parity := even 17 hm (by decide)
                        omega
                    · intro r hr
                      simp only [case7,List.mem_cons,List.mem_nil_iff,or_false] at hr
                      rcases hr with rfl | rfl | rfl | rfl | rfl
                      · exact ⟨by norm_num, by decide, e7.le⟩
                      · exact ⟨by norm_num, by decide, e13.le⟩
                      · exact ⟨by norm_num, by decide, e19.le⟩
                      · exact ⟨by norm_num, by decide, e31.le⟩
                      · exact ⟨by norm_num, by decide, e37.le⟩
                · apply certify h (c := case6) (K := 1999) _ h3 mod3 (by decide) big cert6
                  constructor
                  · intro p hp
                    simp only [case6,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl
                    exact e37
                  · intro p hp
                    simp only [case6,List.mem_cons,List.mem_nil_iff,or_false] at hp
                    rcases hp with rfl | rfl | rfl
                    · intro hm
                      have parity := even 5 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 11 hm (by decide)
                      omega
                    · intro hm
                      have parity := even 17 hm (by decide)
                      omega
                  · intro r hr
                    simp only [case6,List.mem_cons,List.mem_nil_iff,or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl
                    · exact ⟨by norm_num, by decide, e7.le⟩
                    · exact ⟨by norm_num, by decide, e13.le⟩
                    · exact ⟨by norm_num, by decide, e19.le⟩
                    · exact ⟨by norm_num, by decide, e31.le⟩
              · apply certify h (c := case5) (K := 1999) _ h3 mod3 (by decide) big cert5
                constructor
                · intro p hp
                  simp only [case5,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl
                  exact e31
                · intro p hp
                  simp only [case5,List.mem_cons,List.mem_nil_iff,or_false] at hp
                  rcases hp with rfl | rfl | rfl
                  · intro hm
                    have parity := even 5 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 11 hm (by decide)
                    omega
                  · intro hm
                    have parity := even 17 hm (by decide)
                    omega
                · intro r hr
                  simp only [case5,List.mem_cons,List.mem_nil_iff,or_false] at hr
                  rcases hr with rfl | rfl | rfl
                  · exact ⟨by norm_num, by decide, e7.le⟩
                  · exact ⟨by norm_num, by decide, e13.le⟩
                  · exact ⟨by norm_num, by decide, e19.le⟩
          · apply certify h (c := case4) (K := 1999) _ h3 mod3 (by decide) big cert4
            constructor
            · intro p hp
              simp only [case4,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl
              exact e19
            · intro p hp
              simp only [case4,List.mem_cons,List.mem_nil_iff,or_false] at hp
              rcases hp with rfl | rfl
              · intro hm
                have parity := even 5 hm (by decide)
                omega
              · intro hm
                have parity := even 11 hm (by decide)
                omega
            · intro r hr
              simp only [case4,List.mem_cons,List.mem_nil_iff,or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨by norm_num, by decide, e7.le⟩
              · exact ⟨by norm_num, by decide, e13.le⟩
      · by_cases e11 : n.factorization 11 ≤ 2
        · apply certify h (c := case3) (K := 1999) _ h3 mod3 (by decide) big cert3
          constructor
          · intro p hp
            simp only [case3,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl
            exact e13
          · intro p hp
            simp only [case3,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl
            intro hm
            have parity := even 5 hm (by decide)
            omega
          · intro r hr
            simp only [case3,List.mem_cons,List.mem_nil_iff,or_false] at hr
            rcases hr with rfl | rfl
            · exact ⟨by norm_num, by decide, e7.le⟩
            · exact ⟨by norm_num, by decide, e11⟩
        · apply certify h (c := case2) (K := 1999) _ h3 mod3 (by decide) big cert2
          constructor
          · intro p hp
            simp only [case2,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl
            exact e13
          · intro p hp
            simp only [case2,List.mem_cons,List.mem_nil_iff,or_false] at hp
            rcases hp with rfl | rfl
            · intro hm
              have parity := even 5 hm (by decide)
              omega
            · intro hm
              have parity := even 11 hm (by decide)
              omega
          · intro r hr
            simp only [case2,List.mem_cons,List.mem_nil_iff,or_false] at hr
            rcases hr with rfl
            exact ⟨by norm_num, by decide, e7.le⟩
    · by_cases e13 : n.factorization 13 = 1
      · apply certify h (c := case1) (K := 1999) _ h3 mod3 (by decide) big cert1
        constructor
        · intro p hp
          simp only [case1,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          exact e7
        · intro p hp
          simp only [case1,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          intro hm
          have parity := even 5 hm (by decide)
          omega
        · intro r hr
          simp only [case1,List.mem_cons,List.mem_nil_iff,or_false] at hr
          rcases hr with rfl
          exact ⟨by norm_num, by decide, e13.le⟩
      · apply certify h (c := case0) (K := 1999) _ h3 mod3 (by decide) big cert0
        constructor
        · intro p hp
          simp only [case0,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl | rfl
          · exact e7
          · exact e13
        · intro p hp
          simp only [case0,List.mem_cons,List.mem_nil_iff,or_false] at hp
          rcases hp with rfl
          intro hm
          have parity := even 5 hm (by decide)
          omega
        · intro r hr
          simp only [case0,List.mem_nil_iff] at hr

end NoThreeCount

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4
open NoThreeCount

/-- Bound the number of repeated odd primes on the non-admissible 3-free support. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    S.card ≤ B

/-- For each fixed number of repeated odd primes, bound the number of simple odd primes. -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ f S.card

/-- Every 3-free unitary perfect number has at least 2000 distinct odd primes occurring once. -/
theorem simple_prime_lower_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) :
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p=1)).card := many_simple h h3

/-- The same hypothesis gives both a valuation bound and a size bound. -/
theorem valuation_and_size_lower_bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) :
    2000 ≤ padicValNat 2 n ∧ 10^7894 < n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  exact size_from_count h h3 (many_simple h h3)

private theorem cover_count {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (s : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) :
    n.primeFactors.card ≤ 1 + (simples n).card + S.card := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have partition := Finset.card_filter_add_card_filter_not (s := oddSupport n)
    (fun p ↦ n.factorization p = 1)
  have sub : (oddSupport n).filter (fun p ↦ ¬n.factorization p=1) ⊆ S := by
    intro p hp
    obtain ⟨mem,rep⟩ := Finset.mem_filter.mp hp
    have pf := Finset.mem_of_mem_erase mem
    have prime := Nat.prime_of_mem_primeFactors pf
    have pos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
    exact (s p).mpr ⟨prime,Finset.ne_of_mem_erase mem,
      (prime.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  have one : (oddSupport n).card + 1 = n.primeFactors.card := Finset.card_erase_add_one two
  have smaller := Finset.card_le_card sub
  unfold simples
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H4 := by
  classical
  rintro ⟨B,boundB⟩ ⟨f,boundF⟩
  let C := (Finset.range (B+1)).sup f
  let W := 1+C+B
  have fin := (Set.finite_Iic W).biUnion fun k _ ↦
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,cap⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A,?_⟩
  intro n hn S hs two inad no3 _ _ _ _ _ _ _ _ _ _
  have many := many_simple hn no3
  obtain ⟨large,size⟩ := size_from_count hn no3 many
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq] at large
  have repeated := boundB n S hn no3 hs two inad many large size
  have once := boundF n S hn no3 hs two inad many large size
  have fcap : f S.card ≤ C := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  have tot := cover_count hn hs
  change (simples n).card ≤ f S.card at once
  have range : n.primeFactors.card ≤ W := by dsimp [W]; omega
  apply cap
  exact ⟨n,Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr range) ⟨hn,rfl⟩,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4

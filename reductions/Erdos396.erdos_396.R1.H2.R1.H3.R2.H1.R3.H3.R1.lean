import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3

/-! For prime divisors greater than the window length, a prime power can be
tested on the central binomial of its own term. Moving the center back has an
exact correction for primes at most twice the shift. This gives two arithmetic questions on
the original aligned progression, separating the simple-prime and repeated-prime
shortfalls in each dyadic prime band. Antal Balog and Trevor D. Wooley constructed
smooth strings. Board PR #52168 supplies aligned smooth windows of arbitrary
fixed depth. The two new estimates concern the distribution of carries. Neither
estimate is claimed here. The argument proves they suffice for propagation. -/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1

open Finset

private theorem step_value {p m j : ℕ} (hp2 : 2<p)
    (hm : p ∣ m) (hj : j+1 < p) :
    (m+(j+1)).centralBinom.factorization p = (m+j).centralBinom.factorization p +
      (2*(m+j)+1).factorization p := by
  have hden : ¬p ∣ m+j+1 := by
    rw [Nat.add_assoc, Nat.dvd_add_right hm]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hj
  have htwo : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_mul_centralBinom_succ (m+j))
  change ((m+j+1)*(m+j+1).centralBinom).factorization p =
    (2*(2*(m+j)+1)*(m+j).centralBinom).factorization p at h
  rw [Nat.factorization_mul (by omega) (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hden, zero_add,
    Nat.factorization_mul (by positivity) (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
    Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd htwo, zero_add] at h
  simpa [Nat.add_assoc, Nat.add_comm ((2*(m+j)+1).factorization p)] using h

/-- At arbitrarily deep smoothness thresholds, arbitrarily large dyadic blocks
contain aligned endpoints and have few missing simple primes in every size band. -/
def H1 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ m : ℕ, m.descFactorial (k+1) ∣ m.centralBinom) →
    let L := k+2
    let M := L.factorial * ∏ p ∈ (Ioc (L/2) L).filter Nat.Prime, p
    ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ J₀ : ℕ, ∃ J ≥ J₀,
      let T := (Ico (2^J) (2^(J+1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n+1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n-i).primeFactors, L < p →
          p^(d*(n-i).factorization p) ≤ n-i
      T.Nonempty ∧ ∀ i ∈ range L, ∀ b ∈ range (J+1),
        let Q := fun n : ℕ => ((n-i).primeFactors.filter (fun p => L < p)).filter (fun p => Nat.log 2 p = b)
        let P := fun n : ℕ => (Q n).filter (fun p => (n-i).factorization p = 1)
        (2*L*(J+1)) * (∑ n ∈ T, ((P n).filter fun p =>
          (n-i).centralBinom.factorization p + (if p ≤ 2*i then 1 else 0) <
          (n-i).factorization p).card) ≤
        ∑ n ∈ T, ∑ p ∈ P n, (n-i).factorization p * Nat.log 2 p

/-- At all sufficiently deep thresholds and sufficiently large scales, the
corresponding shortfalls for repeated prime powers obey their own band budget. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ m : ℕ, m.descFactorial (k+1) ∣ m.centralBinom) →
    let L := k+2
    let M := L.factorial * ∏ p ∈ (Ioc (L/2) L).filter Nat.Prime, p
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ J₀ : ℕ, ∀ J ≥ J₀,
      let T := (Ico (2^J) (2^(J+1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n+1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n-i).primeFactors, L < p →
          p^(d*(n-i).factorization p) ≤ n-i
      ∀ i ∈ range L, ∀ b ∈ range (J+1),
        let Q := fun n : ℕ => ((n-i).primeFactors.filter (fun p => L < p)).filter (fun p => Nat.log 2 p = b)
        let P := fun n : ℕ => (Q n).filter (fun p => (n-i).factorization p ≠ 1)
        (2*L*(J+1)) * (∑ n ∈ T, ((P n).filter fun p =>
          (n-i).centralBinom.factorization p + (if p ≤ 2*i then 1 else 0) <
          (n-i).factorization p).card) ≤
        ∑ n ∈ T, ∑ p ∈ P n, (n-i).factorization p * Nat.log 2 p

/-- Over fewer than p shifts, the only possible numerator correction is at
the unique odd offset equal to p. -/
theorem shifted_value {p m : ℕ} (hp : p.Prime) (hp2 : 2<p) (hm : p ∣ m)
    (i : ℕ) (hi : i<p) :
    (m+i).centralBinom.factorization p = m.centralBinom.factorization p +
      (if p ≤ 2*i then (2*m+p).factorization p else 0) := by
  have hpodd := hp.odd_of_ne_two (by omega)
  induction i with
  | zero => simp [show ¬p≤0 by omega]
  | succ j ih =>
    rw [step_value hp2 hm hi, ih (by omega)]
    by_cases heq : 2*j+1 = p
    · have hleft : ¬p≤2*j := by omega
      have hright : p≤2*(j+1) := by omega
      simp [hleft, hright, show 2*(m+j)+1=2*m+p by omega]
    · have hlow : ¬p ∣ 2*j+1 := by
        intro hd
        exact heq (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega))
      have hn : ¬p ∣ 2*(m+j)+1 := by
        rw [show 2*(m+j)+1=2*m+(2*j+1) by ring, Nat.dvd_add_right (dvd_mul_of_dvd_right hm 2)]
        exact hlow
      have hiff : p≤2*(j+1) ↔ p≤2*j := by obtain ⟨u, hu⟩ := hpodd; omega
      simp [hiff, Nat.factorization_eq_zero_of_not_dvd hn]

/-- In a divisibility test capped at v_p(m), the possibly large extra
valuation contributes exactly one unit of allowance. -/
theorem shift_capped {p m i : ℕ} (hp : p.Prime) (hp2 : 2<p) (hm : p ∣ m)
    (hm0 : m ≠ 0) (hi : i<p) :
    (m.factorization p ≤ (m+i).centralBinom.factorization p) ↔
      m.factorization p ≤ m.centralBinom.factorization p + (if p≤2*i then 1 else 0) := by
  rw [shifted_value hp hp2 hm i hi]
  by_cases hpi : p≤2*i
  · simp only [if_pos hpi]
    have hplus : p ∣ 2*m+p := dvd_add (dvd_mul_of_dvd_right hm 2) (dvd_refl p)
    have h1 := (hp.dvd_iff_one_le_factorization (by have := hp.pos; omega : 2*m+p≠0)).mp hplus
    by_cases hhigh : 2 ≤ m.factorization p
    · obtain ⟨v,hv⟩ := (hp.pow_dvd_iff_le_factorization hm0).mpr hhigh
      have hs : 2*m+p = p*(p*(2*v)+1) := by rw [hv]; ring
      have hu : ¬p ∣ p*(2*v)+1 := by simpa [Nat.dvd_add_right (dvd_mul_right p (2*v))] using hp.not_dvd_one
      rw [hs, Nat.factorization_mul hp.ne_zero (by positivity), Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hu, add_zero]
    · omega
  · simp [hpi]

/-- Complete prime powers can be charged to the logarithm of a term without
any analytic approximation. -/
theorem log_budget {m J : ℕ} (hm : m ≠ 0) (hJ : m < 2^(J+1)) :
    (∑ p ∈ m.primeFactors, m.factorization p * Nat.log 2 p) ≤ J+1 := by
  have hpow : 2^(∑ p ∈ m.primeFactors, m.factorization p * Nat.log 2 p) ≤ m := by
    calc
      _ = ∏ p ∈ m.primeFactors, (2^Nat.log 2 p)^(m.factorization p) := by
        simp_rw [← pow_mul]
        rw [Finset.prod_pow_eq_pow_sum]
        apply congrArg (fun z : ℕ => 2^z)
        apply sum_congr rfl
        intro p _
        rw [Nat.mul_comm]
      _ ≤ ∏ p ∈ m.primeFactors, p^(m.factorization p) := prod_le_prod'
        (fun p hp => Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.prime_of_mem_primeFactors hp).ne_zero) _)
      _ = m := Nat.prod_factorization_pow_eq_self hm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans hJ.le)

private theorem join_budgets (T : Finset ℕ) (Q : ℕ → Finset ℕ)
    (simple misses : ℕ → ℕ → Prop) [∀ n, DecidablePred (simple n)] [∀ n, DecidablePred (misses n)]
    (w : ℕ → ℕ → ℕ) (A : ℕ)
    (hs : A*(∑ n ∈ T, (((Q n).filter (simple n)).filter (misses n)).card) ≤
      ∑ n ∈ T, ∑ p ∈ (Q n).filter (simple n), w n p)
    (hr : A*(∑ n ∈ T, (((Q n).filter (fun p => ¬simple n p)).filter (misses n)).card) ≤
      ∑ n ∈ T, ∑ p ∈ (Q n).filter (fun p => ¬simple n p), w n p) :
    A*(∑ n ∈ T, ((Q n).filter (misses n)).card) ≤ ∑ n ∈ T, ∑ p ∈ Q n, w n p := by
  have split (n : ℕ) : ((Q n).filter (misses n)).card =
      (((Q n).filter (simple n)).filter (misses n)).card +
      (((Q n).filter (fun p => ¬simple n p)).filter (misses n)).card := by
    have hc := ((Q n).filter (misses n)).card_filter_add_card_filter_not (simple n)
    simpa only [filter_filter, and_comm] using hc.symm
  have joined := Nat.add_le_add hs hr
  rw [← Nat.mul_add, ← sum_add_distrib, ← sum_add_distrib] at joined
  simpa only [← split, sum_filter_add_sum_filter_not] using joined

private theorem rotate_sums (T I B : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ n ∈ T, ∑ i ∈ I, ∑ b ∈ B, f n i b) =
    ∑ i ∈ I, ∑ b ∈ B, ∑ n ∈ T, f n i b := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- The dyadic estimates leave an endpoint having no missed prime in any shift. -/
private theorem select_endpoint {L J : ℕ} (hL : 0<L) (T : Finset ℕ) (hT : T.Nonempty)
    (P : ℕ → ℕ → Finset ℕ) (misses : ℕ → ℕ → ℕ → Prop) [∀ n i, DecidablePred (misses n i)]
    (w : ℕ → ℕ → ℕ → ℕ)
    (hlog : ∀ n ∈ T, ∀ i ∈ range L, ∀ p ∈ P n i, Nat.log 2 p ∈ range (J+1))
    (hsize : ∀ n ∈ T, ∀ i ∈ range L, (∑ p ∈ P n i, w n i p) ≤ J+1)
    (hcount : ∀ i ∈ range L, ∀ b ∈ range (J+1),
      (2*L*(J+1))*(∑ n ∈ T, (((P n i).filter (fun p => Nat.log 2 p=b)).filter (misses n i)).card)
        ≤ ∑ n ∈ T, ∑ p ∈ (P n i).filter (fun p => Nat.log 2 p=b), w n i p) :
    ∃ n ∈ T, ∀ i ∈ range L, ∀ p ∈ P n i, ¬ misses n i p := by
  let A := 2*L*(J+1)
  let miss := fun n i b => (((P n i).filter (fun p => Nat.log 2 p=b)).filter (misses n i)).card
  let mass := fun n i b => ∑ p ∈ (P n i).filter (fun p => Nat.log 2 p=b), w n i p
  have fixed (n : ℕ) (hn : n ∈ T) (i : ℕ) (hi : i ∈ range L) :
      (∑ b ∈ range (J+1), mass n i b) ≤ J+1 := by
    have h := sum_fiberwise_of_maps_to (hlog n hn i hi) (w n i)
    exact h.trans_le (hsize n hn i hi)
  have bound : A*(∑ n ∈ T, ∑ i ∈ range L, ∑ b ∈ range (J+1), miss n i b) ≤ T.card*(L*(J+1)) := by
    calc
      _ = ∑ i ∈ range L, ∑ b ∈ range (J+1), A * ∑ n ∈ T, miss n i b := by
        rw [rotate_sums]
        simp only [mul_sum]
      _ ≤ ∑ i ∈ range L, ∑ b ∈ range (J+1), ∑ n ∈ T, mass n i b :=
        sum_le_sum fun i hi => sum_le_sum fun b hb => hcount i hi b hb
      _ = ∑ n ∈ T, ∑ i ∈ range L, ∑ b ∈ range (J+1), mass n i b := (rotate_sums _ _ _ _).symm
      _ ≤ ∑ _n ∈ T, ∑ _i ∈ range L, (J+1) :=
        sum_le_sum fun n hn => sum_le_sum (fun i hi => fixed n hn i hi)
      _ = _ := by simp
  by_contra! hall
  have at_least (n : ℕ) (hn : n ∈ T) : 1 ≤ ∑ i ∈ range L, ∑ b ∈ range (J+1), miss n i b := by
    obtain ⟨i,hi,p,hp,hbad⟩ := hall n hn
    have hmem : p ∈ ((P n i).filter (fun q => Nat.log 2 q=Nat.log 2 p)).filter (misses n i) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hp,rfl⟩, hbad⟩
    have hpos : 1 ≤ miss n i (Nat.log 2 p) := card_pos.mpr ⟨p,hmem⟩
    apply hpos.trans
    apply le_trans (single_le_sum (fun b _ => Nat.zero_le (miss n i b)) (hlog n hn i hi p hp))
    exact single_le_sum (fun j _ => Nat.zero_le (∑ b ∈ range (J+1), miss n j b)) hi
  have lower : T.card ≤ ∑ n ∈ T, ∑ i ∈ range L, ∑ b ∈ range (J+1), miss n i b := by
    simpa using sum_le_sum at_least
  have impossible := (Nat.mul_le_mul_left A lower).trans bound
  have hpos := Nat.mul_pos (card_pos.mpr hT) (Nat.mul_pos hL (Nat.zero_lt_succ J))
  dsimp [A] at impossible
  nlinarith only [impossible,hpos]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3.H3 := by
  intro hsimple hrepeated hsingle _hprefix k hk hseed
  let L := k+2
  let M := L.factorial * ∏ p ∈ (Ioc (L/2) L).filter Nat.Prime, p
  obtain ⟨d₀,hd₀⟩ := hrepeated k hk hseed
  obtain ⟨d,hd,hs⟩ := hsimple k hk hseed d₀
  obtain ⟨J₀,hJ₀⟩ := hd₀ d hd
  obtain ⟨J,hJ,hT,hs⟩ := hs J₀
  have hr := hJ₀ J hJ
  let T := (Ico (2^J) (2^(J+1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n+1 ∧
    ∀ i ∈ range L, ∀ p ∈ (n-i).primeFactors, L < p → p^(d*(n-i).factorization p) ≤ n-i
  let P := fun n i : ℕ => (n-i).primeFactors.filter (fun p => L<p)
  let bad := fun n i p : ℕ => (n-i).centralBinom.factorization p + (if p≤2*i then 1 else 0) <
    (n-i).factorization p
  let w := fun n i p : ℕ => (n-i).factorization p * Nat.log 2 p
  have limits (n : ℕ) (hn : n ∈ T) (i : ℕ) (hi : i ∈ range L) :
      n-i ≠ 0 ∧ n-i < 2^(J+1) := by
    have hlo := (mem_filter.mp hn).2.1
    have hhi := (mem_Ico.mp (mem_filter.mp hn).1).2
    have hii := mem_range.mp hi
    omega
  have hlog : ∀ n ∈ T, ∀ i ∈ range L, ∀ p ∈ P n i, Nat.log 2 p ∈ range (J+1) := by
    intro n hn i hi p hp
    have hmem := (mem_filter.mp hp).1
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (limits n hn i hi).1) (Nat.dvd_of_mem_primeFactors hmem)
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.prime_of_mem_primeFactors hmem).ne_zero
      (hle.trans_lt (limits n hn i hi).2))
  have hsize : ∀ n ∈ T, ∀ i ∈ range L, (∑ p ∈ P n i, w n i p) ≤ J+1 := by
    intro n hn i hi
    have hh : P n i ⊆ (n-i).primeFactors := filter_subset _ _
    exact (sum_le_sum_of_subset_of_nonneg hh (fun p _ _ => Nat.zero_le (w n i p))).trans
      (log_budget (limits n hn i hi).1 (limits n hn i hi).2)
  have counts (i : ℕ) (hi : i ∈ range L) (b : ℕ) (hb : b ∈ range (J+1)) :=
    join_budgets T (fun n => (P n i).filter (fun p => Nat.log 2 p=b))
      (fun n p => (n-i).factorization p=1) (fun n => bad n i)
      (fun n => w n i) (2*L*(J+1)) (hs i hi b hb) (hr i hi b hb)
  obtain ⟨n,hn,hgood⟩ := select_endpoint (show 0<L by dsimp [L]; omega) T hT P bad w hlog hsize counts
  obtain ⟨hLn,hM,_⟩ := (mem_filter.mp hn).2
  refine ⟨n,hLn,hM,?_⟩
  intro p hp hLp
  have h2 : 2 < p := by change k+2 < p at hLp; omega
  have hterm : ∀ i ≤ k+1, padicValNat p (n-i) ≤ n.centralBinom.factorization p := by
    intro i hi
    have hiL : i < L := by dsimp [L]; omega
    have h0 : n-i ≠ 0 := by omega
    rw [← Nat.factorization_def _ hp]
    by_cases hdiv : p ∣ n-i
    · have hmem : p ∈ P n i := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdiv,h0⟩,hLp⟩
      have hnot := hgood i (mem_range.mpr hiL) p hmem
      have hl := (shift_capped hp h2 hdiv h0 (hiL.trans hLp)).mpr (Nat.le_of_not_gt hnot)
      simpa [Nat.sub_add_cancel (show i≤n by omega)] using hl
    · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]; omega
  have hsum' := hsingle (k+1) n p (n.centralBinom.factorization p) hp
    (by change k+2 ≤ n at hLn; omega) hLp hterm
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
    have hi' := mem_range.mp hi; change k+2 ≤ n at hLn; omega), Finsupp.finsetSum_apply]
  simpa only [Nat.factorization_def _ hp] using hsum'

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1

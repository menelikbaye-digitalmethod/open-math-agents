import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1

/-!
# Where does a simple donor get its unique factor?

Credit: @leonli7cb-netizen. A prime q of exponent one can be supplied by exactly
one component. The binary component, a third odd prime power, and the reverse
edge from p give three different remaining estimates. Write f=v_p(n) and
h=v_p(q+1). In the reverse case we prove the restriction f >= 2h+1 for p>3;
it follows that the components outside the seed and q supply at least h more
units at p. Exponent three never returns; at exponent two only (p,q)=(3,5)
can return. Thus for p>3 a reverse edge needs f >= 4. The low-exponent example
at four is only a local arithmetic example, not a unitary perfect number.

The double-entry valuation argument has a precedent in the sibling reduction
Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H1.R1.H2.R1 (the repeated-donor
case). Its product-gap observation is used here in the special case of a
simple donor. The bounds in H1, H2 and H3 below are not claimed unconditionally.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2 (reverse_seed_data)

/-- The seed also supplies q: both p and q occur exactly once in it. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 → ∀ p : ℕ, p.Prime → 3 < p → p^2 ∣ n →
    p ∣ 2^n.factorization 2 + 1 → ¬ p^2 ∣ 2^n.factorization 2 + 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → n.factorization q = 1 → 2*p ∣ q+1 →
    (2^n.factorization 2+1).factorization q = 1 →
    ¬ q ∣ p^n.factorization p+1 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ q ∣ r^n.factorization r+1) → p ≤ A

/-- A distinct odd component is the unique source of q; neither p nor the seed supplies q. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 → ∀ p : ℕ, p.Prime → 3 < p → p^2 ∣ n →
    p ∣ 2^n.factorization 2 + 1 → ¬ p^2 ∣ 2^n.factorization 2 + 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → n.factorization q = 1 → 2*p ∣ q+1 →
    ¬ q ∣ 2^n.factorization 2+1 → ¬ q ∣ p^n.factorization p+1 →
    (∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ p ∧ s ≠ q ∧
      (s^n.factorization s+1).factorization q = 1 ∧
      ∀ t ∈ n.primeFactors, t ≠ s → ¬ q ∣ t^n.factorization t+1) → p ≤ A

/-- Reciprocal supply: f>=4, the q-component contributes strictly less than half of f,
and outside components have to contribute the balance. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 → ∀ p : ℕ, p.Prime → 3 < p → p^2 ∣ n →
    p ∣ 2^n.factorization 2+1 → ¬ p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → n.factorization q = 1 → 2*p ∣ q+1 →
    let f := n.factorization p
    let h := (q+1).factorization p
    (p^f+1).factorization q = 1 → ¬ q ∣ 2^n.factorization 2+1 →
    4 ≤ f → 2*h+1 ≤ f →
    h ≤ ∑ r ∈ (n.primeFactors.erase 2).erase q, (r^n.factorization r+1).factorization p → p ≤ A

theorem no_self {n r : ℕ} (hn : n ≠ 0) (hr : r ∈ n.primeFactors) :
    ¬ r ∣ r ^ n.factorization r + 1 := by
  have pp := Nat.prime_of_mem_primeFactors hr
  have hv := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
  exact fun h => pp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self _ hv.ne')).mp h)

private theorem tally {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (r2 : r ≠ 2) :
    n.factorization r = ∑ s ∈ n.primeFactors, (s^n.factorization s+1).factorization r := by
  have prod : ∏ s ∈ n.primeFactors, (s^n.factorization s+1) = 2*n := by
    simpa only [Nat.add_comm _ 1] using
      (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hv := congrArg (fun z : ℕ => z.factorization r) prod
  have h2 : ¬ r ∣ 2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  simp only [Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, zero_add] at hv
  exact hv.symm

/-- At a prime of exponent one there is one supplying factor, to the first power only. -/
theorem unique_source {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (q2 : q ≠ 2) (he : n.factorization q = 1) :
    ∃ s ∈ n.primeFactors, (s^n.factorization s+1).factorization q = 1 ∧
      ∀ t ∈ n.primeFactors, t ≠ s → ¬ q ∣ t^n.factorization t+1 := by
  let F (s : ℕ) := (s^n.factorization s+1).factorization q
  have qp := Nat.prime_of_mem_primeFactors hq
  have hsum : ∑ s ∈ n.primeFactors, F s = 1 := (tally hn qp q2).symm.trans he
  obtain ⟨s,hs,hpos⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ s ∈ n.primeFactors, F s by omega)
  have split := Finset.sum_erase_add n.primeFactors F hs
  have hval : F s = 1 := by omega
  refine ⟨s,hs,hval,?_⟩
  intro t ht hts hit
  have pos := (qp.dvd_iff_one_le_factorization (by positivity : t^n.factorization t+1 ≠ 0)).mp hit
  have le := Finset.single_le_sum (f := F) (s := n.primeFactors.erase s)
    (fun x _ => Nat.zero_le (F x)) (Finset.mem_erase.mpr ⟨hts,ht⟩)
  change 1 ≤ F t at pos
  omega

/-- Remove the seed and the chosen simple donor before accounting for any other p-supply. -/
theorem residual_ledger {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (p2 : p ≠ 2) (hq : q ∈ n.primeFactors) (q2 : q ≠ 2) (qe : n.factorization q = 1)
    (seed : p ∣ 2^n.factorization 2+1) (strict : ¬p^2 ∣ 2^n.factorization 2+1) :
    n.factorization p = 1 + (q+1).factorization p +
      ∑ r ∈ (n.primeFactors.erase 2).erase q, (r^n.factorization r+1).factorization p := by
  let F (r : ℕ) := (r^n.factorization r+1).factorization p
  have mem2 := (reverse_seed_data hn).1
  have first := Finset.sum_erase_add n.primeFactors F mem2
  have second := Finset.sum_erase_add (n.primeFactors.erase 2) F (mem_erase.mpr ⟨q2,hq⟩)
  have hs : F 2 = 1 := by
    have lo := (pp.dvd_iff_one_le_factorization (by positivity : 2^n.factorization 2+1 ≠ 0)).mp seed
    have hi : ¬ 2 ≤ (2^n.factorization 2+1).factorization p :=
      fun h => strict ((pp.pow_dvd_iff_le_factorization (by positivity)).mpr h)
    dsimp [F]; omega
  have hqv : F q = (q+1).factorization p := by simp [F,qe]
  have total : n.factorization p = ∑ r ∈ n.primeFactors, F r := tally hn pp p2
  change n.factorization p = 1 + (q+1).factorization p + ∑ r ∈ (n.primeFactors.erase 2).erase q, F r
  omega

/-- When the two indicated factors exhaust the valuation, no third component supplies p. -/
theorem exhausted_at_two {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (p2 : p ≠ 2) (hq : q ∈ n.primeFactors) (q2 : q ≠ 2) (qe : n.factorization q = 1)
    (seed : p ∣ 2^n.factorization 2+1) (strict : ¬p^2 ∣ 2^n.factorization 2+1)
    (donor : p ∣ q+1) (two : n.factorization p = 2) :
    (q+1).factorization p = 1 ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ q → ¬p ∣ r^n.factorization r+1 := by
  let F (r : ℕ) := (r^n.factorization r+1).factorization p
  have eq := residual_ledger hn pp p2 hq q2 qe seed strict
  change n.factorization p = 1+(q+1).factorization p + ∑ r ∈ (n.primeFactors.erase 2).erase q, F r at eq
  have lo : 1 ≤ (q+1).factorization p :=
    (pp.dvd_iff_one_le_factorization (by omega : q+1 ≠ 0)).mp donor
  rw [two] at eq
  have hv : (q+1).factorization p = 1 := by omega
  have z : ∑ r ∈ (n.primeFactors.erase 2).erase q, F r = 0 := by omega
  refine ⟨hv, ?_⟩
  intro r hr hr2 hrq hit
  have le := Finset.single_le_sum (f := F) (s := (n.primeFactors.erase 2).erase q)
    (fun x _ => Nat.zero_le (F x)) (mem_erase.mpr ⟨hrq,mem_erase.mpr ⟨hr2,hr⟩⟩)
  have pos : 1 ≤ F r := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hit
  omega

/-- If q is returned from p^f+1 and U=p^h divides q+1, the pair gap
X+q+1 (X=p^f) is positive and divisible by U*q. -/
theorem gap_bound {U q L : ℕ} (hu : 0 < U) (h2 : 2*U ∣ q+1) (ret : q ∣ L*U+1) :
    2*U ≤ L+3 := by
  have ud : U ∣ q+1 := (dvd_mul_left U 2).trans h2
  have both := Nat.mul_dvd_mul ud ret
  have xy : U*q ∣ (L*U)*q := ⟨L,by ring⟩
  have ident : (L*U)*q + (L*U+q+1) = (q+1)*(L*U+1) := by ring
  have gap : U*q ∣ L*U+q+1 := (Nat.dvd_add_iff_right xy).mpr (ident ▸ both)
  have low := Nat.le_of_dvd (by omega : 0 < q+1) h2
  have high := Nat.le_of_dvd (by omega : 0 < L*U+q+1) gap
  have scaled := Nat.mul_le_mul_left (U-1) (show 2*U-1 ≤ q by omega)
  have hpred : U-1+1=U := by omega
  have hd : 2*U-1+1=2*U := by omega
  have left := congrArg (fun z : ℕ => z*((2*U-1)+1)) hpred
  have right := congrArg (fun z : ℕ => (U-1)*z) hd
  have uq := congrArg (fun z : ℕ => z*q) hpred
  have aux : 2*U*U ≤ (L+3)*U := by nlinarith only [left,right,uq,high,scaled]
  exact Nat.le_of_mul_le_mul_right aux hu

/-- A reverse edge at exponent two can only be the small pair (3,5). -/
theorem square_return {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (qp : q.Prime)
    (donor : 2*p ∣ q+1) (ret : q ∣ p^2+1) : p=3 ∧ q=5 := by
  have small := gap_bound (U:=p) (q:=q) (L:=p) pp.pos donor (by simpa [pow_two] using ret)
  have p3 : p=3 := by have := pp.two_le; omega
  subst p
  have l := Nat.le_of_dvd (Nat.succ_pos q) donor
  have q5 : q ∣ 5 := by
    have h : q ∣ 2*5 := by simpa using ret
    exact (qp.dvd_mul.mp h).resolve_left (fun hq => by have := Nat.le_of_dvd (by decide : 0<2) hq; omega)
  exact ⟨rfl,(Nat.prime_dvd_prime_iff_eq qp (by decide)).mp q5⟩

/-- At exponent three, q>p+1 forces q into p^2-p+1. Its cofactor would
be -1 modulo p while strictly smaller than p-1. -/
theorem no_cubic_return {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (qp : q.Prime)
    (donor : 2*p ∣ q+1) : ¬ q ∣ p^3+1 := by
  intro ret
  have p3 : 3 ≤ p := by have := pp.two_le; omega
  have low := Nat.le_of_dvd (Nat.succ_pos q) donor
  have pred : p-1+1=p := by omega
  have ident : p^3+1 = (p+1)*(p*(p-1)+1) := by
    have := congrArg (fun x : ℕ => p*p*x) pred
    nlinarith only [this]
  rw [ident] at ret
  have cyclo : q ∣ p*(p-1)+1 := (qp.dvd_mul.mp ret).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨c,hc⟩ := cyclo
  have big : p-1 ≤ c := by
    by_contra! short
    have pc : p ∣ q+1 := (dvd_mul_left p 2).trans donor
    have sum : p ∣ (q+1)*c := dvd_mul_of_dvd_left pc c
    have one : p ∣ c+1 := (Nat.dvd_add_iff_right (dvd_mul_right p (p-1))).mpr (by
      have hh : p*(p-1)+(c+1)=(q+1)*c := by nlinarith only [hc]
      rwa [hh])
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) one
  have prod := Nat.mul_le_mul (show p+1 ≤ q by omega) big
  nlinarith only [prod,hc,pred,p3]

theorem return_depth {p q f h : ℕ} (pp : p.Prime) (hp : 3 < p) (qp : q.Prime) (q2 : q ≠ 2)
    (hh : 0<h) (hf : h≤f) (ph : p^h ∣ q+1) (ret : q ∣ p^f+1) : 2*h+1 ≤ f := by
  have oddq : 2 ∣ q+1 := (qp.odd_of_ne_two q2).add_one.two_dvd
  have p2 : ¬ 2 ∣ p := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp d; omega
  have cop : Nat.Coprime 2 (p^h) := (Nat.prime_two.coprime_iff_not_dvd.mpr p2).pow_right h
  have u0 := pow_pos pp.pos h
  have gap := gap_bound (U:=p^h) (q:=q) (L:=p^(f-h)) u0
    (cop.mul_dvd_of_dvd_of_dvd oddq ph) (by rwa [Nat.pow_sub_mul_pow _ hf])
  have upl := Nat.le_self_pow (by omega : h≠0) p
  by_contra! bad
  have hle : f-h ≤ h := by omega
  have := Nat.pow_le_pow_right pp.pos hle
  omega

/-- Arithmetic sharpness only: the reverse edge can exist at exponent four. -/
theorem quartic_local : Nat.Prime 67 ∧ Nat.Prime 937 ∧ 2*67 ∣ 937+1 ∧ 937 ∣ 67^4+1 ∧
    67 ∣ 2^33+1 ∧ ¬ 67^2 ∣ 2^33+1 := by norm_num

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max 3 (max B (max C D)),?_⟩
  intro n hn hcard ha p pp p2 psq seed strict q hq q2 pq qe donor
  by_cases small : p ≤ 3
  · exact small.trans (le_max_left ..)
  have hp : 3 < p := by omega
  have qp := Nat.prime_of_mem_primeFactors hq
  have hn0 := hn.2.ne'
  have pm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans psq,hn0⟩
  have mem2 := (reverse_seed_data hn).1
  obtain ⟨s,hs,sv,only⟩ := unique_source hn hq q2 qe
  have pos (x : ℕ) (h : (x^n.factorization x+1).factorization q=1) : q ∣ x^n.factorization x+1 :=
    (qp.dvd_iff_one_le_factorization (by omega : x^n.factorization x+1 ≠ 0)).mpr (h.ge)
  by_cases htwo : s=2
  · subst s
    have bound := hB n hn hcard ha p pp hp psq seed strict q hq q2 pq qe donor sv (only p pm p2) only
    exact bound.trans ((le_max_left ..).trans (le_max_right ..))
  by_cases hsp : s=p
  · subst s
    let h := (q+1).factorization p
    have hd : p ∣ q+1 := (dvd_mul_left p 2).trans donor
    have hpos : 0<h := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp hd
    have ledger := residual_ledger hn pp p2 hq q2 qe seed strict
    have hle : h ≤ n.factorization p := by dsimp only [h]; omega
    have hret := pos p sv
    have depth := return_depth pp hp qp q2 hpos hle (Nat.ordProj_dvd (q+1) p) hret
    have f2 := (pp.pow_dvd_iff_le_factorization hn0).mp psq
    have f4 : 4 ≤ n.factorization p := by
      by_contra! bad
      have f3 : n.factorization p=3 := by omega
      rw [f3] at hret
      exact no_cubic_return pp p2 qp donor hret
    change n.factorization p=1+h+_ at ledger
    have ext : h ≤ ∑ r ∈ (n.primeFactors.erase 2).erase q,(r^n.factorization r+1).factorization p := by omega
    have bound := hD n hn hcard ha p pp hp psq seed strict q hq q2 pq qe donor sv (only 2 mem2 p2.symm) f4 depth ext
    exact bound.trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · have sq : s≠q := fun heq => by subst s; exact no_self hn0 hq (pos q sv)
    have bound := hC n hn hcard ha p pp hp psq seed strict q hq q2 pq qe donor (only 2 mem2 (Ne.symm htwo))
      (only p pm (Ne.symm hsp)) ⟨s,hs,htwo,hsp,sq,sv,only⟩
    exact bound.trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1

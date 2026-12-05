import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

-- Reduction for the sparse repeated-prime branch of Erdős 1052.
-- Credit: @Katsurado
/-!
Write a for the exponent of 2 in a unitary perfect number n. The hypotheses
on its repeated odd primes imply an absolute bound of 42 for the sum of
the inverse square roots of all exact prime-power components. A simple
prime with an odd simple predecessor transfers at most three quarters of
its weight to that predecessor. Each predecessor is used at most once.
The other simple primes have successors supported on 2 and the repeated
primes, whose square-root weights form a convergent geometric sum.

It follows that for each k there are fixed L and A such that a>A forces
more than k simple odd prime divisors at most L. The two remaining steps
ask for separate bounds in fixed finite intervals for simple primes whose
successor is a power of two and for those whose successor has an odd factor.
The thresholds for a may vary with the interval.

The component factorization and predecessor uniqueness come from
Erdos1052.erdos_1052.R1.H2.R1. The separation and finite product loss
estimates follow Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

namespace PrimeChains

-- A prime charged to a predecessor has less than three quarters of its weight.
theorem half_step {c p : ℕ} (hc : 3 ≤ c) (he : 2*c ≤ p+1) :
    1 / Real.sqrt ((p : ℝ)-1) ≤ (3/4 : ℝ) * (1 / Real.sqrt ((c : ℝ)-1)) := by
  have hc' : (3:ℝ) ≤ c := by exact_mod_cast hc
  have he' : 2*(c:ℝ) ≤ p+1 := by exact_mod_cast he
  have hc0 : 0 < (c:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ)-1 := by linarith
  have sc := Real.sq_sqrt hc0.le
  have sp := Real.sq_sqrt hp0.le
  have hsq : 4 * Real.sqrt ((c:ℝ)-1) ≤ 3 * Real.sqrt ((p:ℝ)-1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [sc, sp, he', hc']
  rw [div_mul_div_comm, div_le_div_iff₀ (Real.sqrt_pos.mpr hp0) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hc0))]
  nlinarith only [hsq]

-- Each nonroot charges a different predecessor. This turns the chain estimate
-- into a single comparison of finite sums.
theorem half_chain_bound (P : Finset ℕ) (g : ℕ → ℕ)
    (hP : ∀ p∈P, 3≤p)
    (hstep : ∀ p∈P, g p ∈ P → 2*g p ≤ p+1)
    (hinj : ∀ p∈P, ∀ p'∈P, g p ∈ P → g p = g p' → p=p') :
    (∑ p ∈ P, 1 / Real.sqrt ((p:ℝ)-1)) ≤
      4 * ∑ q ∈ P.filter (fun q => g q ∉ P), 1 / Real.sqrt ((q:ℝ)-1) := by
  classical
  let I := P.filter (fun p => g p ∈ P)
  let w := fun p : ℕ => 1 / Real.sqrt ((p:ℝ)-1)
  have hin : I.image g ⊆ P := by
    rintro _ ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hp).2
  have hinj' : ∀ a∈I, ∀ b∈I, g a=g b → a=b := by
    intro a ha b hb h
    obtain ⟨haP,hga⟩ := Finset.mem_filter.mp ha
    exact hinj a haP b (Finset.mem_filter.mp hb).1 hga h
  have hw : ∑ p ∈ I, w (g p) ≤ ∑ p ∈ P, w p := by
    rw [← Finset.sum_image hinj']
    exact Finset.sum_le_sum_of_subset_of_nonneg hin (fun i _ _ => by dsimp [w]; positivity)
  have hI : ∑ p ∈ I, w p ≤ (3/4:ℝ)*∑ p ∈ P, w p := by
    calc ∑ p ∈ I, w p ≤ ∑ p ∈ I, ((3/4:ℝ)*w (g p)) := by
           refine Finset.sum_le_sum fun p hp => ?_
           obtain ⟨hpP,hgp⟩ := Finset.mem_filter.mp hp
           exact half_step (hP _ hgp) (hstep p hpP hgp)
         _ = (3/4:ℝ)*∑ p ∈ I, w (g p) := (Finset.mul_sum ..).symm
         _ ≤ (3/4:ℝ)*∑ p ∈ P, w p := mul_le_mul_of_nonneg_left hw (by norm_num)
  have split := Finset.sum_filter_add_sum_filter_not P (fun p => g p ∈ P) w
  change (∑ p ∈ P, w p) ≤ 4 * ∑ q ∈ P.filter (fun q => g q ∉ P), w q
  dsimp only [I] at hI
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_child two_mul_le)

theorem chain_roots {m K K' : ℕ} {S P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, 3 ≤ q ∧ 2 ∣ q+1 ∧ (q+1).primeFactors ⊆ insert 2 S) ∧
    (∑ p ∈ P, 1/Real.sqrt ((p:ℝ)-1)) ≤ 4*∑ q ∈ L, 1/Real.sqrt ((q:ℝ)-1) := by
  classical
  obtain ⟨hmem, _, huniq, _⟩ := facts hP hK E
  obtain ⟨g,hg⟩ := exists_child S
  have h3 : ∀ p∈P, 3≤p := by
    intro p hp
    have := (hP _ hp).1.two_le
    have := (hP _ hp).2
    omega
  have gin {p : ℕ} (hp : p∈P) (hne : g p ≠ 1) : g p ∈ P := by
    obtain ⟨hgp,hg2,hgS⟩ := (hg p).2.2.1 hne
    exact hmem _ hgp hg2 hgS _ hp (hg p).1
  refine ⟨P.filter (fun q => g q ∉ P),Finset.filter_subset _ _,?_,?_⟩
  · intro q hq
    obtain ⟨hqP,hgP⟩ := Finset.mem_filter.mp hq
    have hgone : g q = 1 := by_contra (fun h => hgP (gin hqP h))
    have hodd := (hP q hqP).1.odd_of_ne_two (hP _ hqP).2
    obtain ⟨j,hj⟩ := hodd
    refine ⟨h3 q hqP, ⟨j+1,by omega⟩, ?_⟩
    intro r hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    by_cases h2 : r=2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    · exact Finset.mem_insert_of_mem ((hg q).2.1 hgone r hrp h2 hrd)
  · apply half_chain_bound P g h3
    · intro p hp hgp
      exact two_mul_le (hP _ hgp).1 (hP _ hgp).2 (hP p hp).1 (hP p hp).2 (hg p).1
    · intro p hp p' hp' hgp he
      have hne : g p ≠ 1 := by have := h3 _ hgp; omega
      obtain ⟨hgp',hg2,hgS⟩ := (hg p).2.2.1 hne
      exact huniq _ hgp' hg2 hgS p hp p' hp' (hg p).1 (he ▸ (hg p').1)

end PrimeChains


namespace RepeatedPrimes

private theorem sum_le_product (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + (∑ i ∈ S, f i) ≤ ∏ i ∈ S, (1 + f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hsum := Finset.sum_nonneg (s := S) (fun i _ => hf i)
    calc
      _ ≤ (1 + f x) * (1 + ∑ i ∈ S, f i) := by nlinarith [mul_nonneg (hf x) hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hf x])

theorem reciprocal_sqrt_sum_le (N : Finset ℕ)
    (hlarge : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hbudget : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    (∑ z ∈ N, 1 / Real.sqrt (z : ℝ)) ≤ 1 / 16 := by
  have hprod : ∏ z ∈ N, (((z : ℝ) + 1) / ((z : ℝ) - 2 - (N.card : ℝ))) ≤ 2101 / 2097 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hbudget
    push_cast at h
    exact h
  let k := (N.card : ℝ)
  have hk : 0 ≤ k := by positivity
  have hratio (z : ℕ) (hz : z ∈ N) :
      1 + (k + 3) / (z : ℝ) ≤ ((z : ℝ) + 1) / ((z : ℝ) - 2 - k) := by
    have hz' : k + 3 ≤ (z : ℝ) := by dsimp [k]; exact_mod_cast (hlarge z hz).2
    have hd : 0 < (z : ℝ) - 2 - k := by linarith
    calc
      _ ≤ 1 + (k + 3) / ((z : ℝ) - 2 - k) := by
        apply add_le_add_right
        exact div_le_div_of_nonneg_left (by linarith) hd (by linarith)
      _ = _ := by field_simp; ring
  have hsumprod := sum_le_product N (fun z => (k + 3) / (z : ℝ)) (by intro z; positivity)
  have htotal := hsumprod.trans ((Finset.prod_le_prod (fun z _ => by positivity) hratio).trans hprod)
  have hrew : (∑ z ∈ N, (k + 3) / (z : ℝ)) = (k + 3) * ∑ z ∈ N, 1 / (z : ℝ) := by
    rw [Finset.mul_sum]
    simp only [mul_one_div]
  rw [hrew] at htotal
  have hnonneg : 0 ≤ ∑ z ∈ N, 1 / (z : ℝ) := Finset.sum_nonneg (by intros; positivity)
  have hcs := sq_sum_le_card_mul_sum_sq (s := N) (f := fun z : ℕ => 1 / Real.sqrt (z : ℝ))
  simp only [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hcs
  change (∑ z ∈ N, 1 / Real.sqrt (z : ℝ)) ^ 2 ≤ k * ∑ z ∈ N, 1 / (z : ℝ) at hcs
  nlinarith [sq_nonneg ((∑ z ∈ N, 1 / Real.sqrt (z : ℝ)) - 1 / 16)]

end RepeatedPrimes


namespace SmoothRoots
open Finset

private lemma weight_nonneg (d : ℕ) : 0 ≤ 1 / Real.sqrt (d : ℝ) := by
  positivity

private lemma weight_mul (p v : ℕ) : 
    1 / Real.sqrt ((p * v : ℕ) : ℝ) = (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (v : ℝ)) := by
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity), one_div_mul_one_div]

/-- Every smooth positive integer other than one has its least prime factor in P.
Removing that factor embeds the other integers into a product of P and a
set of smaller smooth integers. -/
private theorem smooth_bound (P : Finset ℕ) (hP : ∑ p ∈ P, 1 / Real.sqrt (p : ℝ) ≤ 4/5)
    (m : ℕ) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ m ∧ ∀ p, p.Prime → p ∣ d → p ∈ P) :
    ∑ d ∈ D, 1 / Real.sqrt (d : ℝ) ≤ 5 := by
  classical
  let weight (d : ℕ) := 1 / Real.sqrt (d : ℝ)
  change ∑ p ∈ P, weight p ≤ 4/5 at hP
  change ∑ d ∈ D, weight d ≤ 5
  induction m generalizing D with
  | zero =>
    have h : D = ∅ := eq_empty_iff_forall_notMem.mpr fun d hd => by
      have := hD d hd
      omega
    simp [h]
  | succ m ih =>
    let T := D.erase 1
    let V := T.image (fun d => d / d.minFac)
    let split := fun d : ℕ => (d.minFac, d / d.minFac)
    have divisor (d : ℕ) : d.minFac * (d / d.minFac) = d :=
      Nat.mul_div_cancel' (Nat.minFac_dvd d)
    have hv : ∀ d ∈ V, 0 < d ∧ d ≤ m ∧ ∀ p, p.Prime → p ∣ d → p ∈ P := by
      intro v h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      obtain ⟨hne,hd⟩ := mem_erase.mp hd
      obtain ⟨hpos,hle,hpr⟩ := hD d hd
      have hp := Nat.minFac_prime hne
      have hlt := Nat.div_lt_self hpos hp.one_lt
      refine ⟨?_, by omega, fun p hpp hpd => hpr p hpp (hpd.trans ?_)⟩
      · exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.minFac_dvd d)) hp.pos
      · exact Nat.div_dvd_of_dvd (Nat.minFac_dvd d)
    have him : T.image split ⊆ P ×ˢ V := by
      intro t ht
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
      obtain ⟨hne,hmem⟩ := mem_erase.mp hd
      exact mem_product.mpr ⟨(hD d hmem).2.2 _ (Nat.minFac_prime hne) (Nat.minFac_dvd d),
        mem_image_of_mem _ hd⟩
    have hinj : ∀ a ∈ T, ∀ b ∈ T, split a = split b → a = b := by
      intro a _ b _ e
      exact (divisor a).symm.trans ((congrArg (fun t : ℕ × ℕ => t.1 * t.2) e).trans (divisor b))
    have hT : ∑ d ∈ T, weight d ≤ (∑ p ∈ P, weight p)*(∑ v ∈ V, weight v) := by
      calc
        ∑ d ∈ T, weight d = ∑ t ∈ T.image split, weight t.1 * weight t.2 := by
          rw [sum_image hinj]
          exact sum_congr rfl fun d _ => (congrArg weight (divisor d)).symm.trans (weight_mul _ _)
        _ ≤ ∑ t ∈ P ×ˢ V, weight t.1 * weight t.2 :=
          sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => mul_nonneg (weight_nonneg _) (weight_nonneg _))
        _ = _ := by rw [sum_product, sum_mul]; simp_rw [mul_sum]
    have hprod := mul_le_mul hP (ih V hv) (sum_nonneg fun _ _ => weight_nonneg _) (by norm_num : (0:ℝ) ≤ 4/5)
    have hx : ∑ d ∈ D, weight d ≤ 1 + ∑ d ∈ T, weight d := by
      by_cases h1 : 1 ∈ D
      · have eqn := sum_erase_add D weight h1
        simpa [T, weight, add_comm] using eqn.symm.le
      · simp [T, erase_eq_of_notMem h1]
    linarith

theorem root_sum_le (S R : Finset ℕ)
    (hS : ∑ z ∈ S, 1 / Real.sqrt (z : ℝ) ≤ 1/16)
    (hroot : ∀ q ∈ R, 3 ≤ q ∧ ∀ p, p.Prime → p ∣ q+1 → p=2 ∨ p∈S) :
    ∑ q ∈ R, 1 / Real.sqrt ((q : ℝ)-1) ≤ 10 := by
  classical
  let weight (d : ℕ) := 1 / Real.sqrt (d : ℝ)
  let P := insert 2 S
  let D := R.image (fun q => q+1)
  have h2 : weight 2 ≤ 11/15 := by
    unfold weight
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hp : ∑ p ∈ P, weight p ≤ 4/5 := by
    by_cases h : 2 ∈ S
    · simp [P,h]
      change ∑ p ∈ S, weight p ≤ 4/5
      change ∑ p ∈ S, weight p ≤ 1/16 at hS
      linarith
    · rw [show P = insert 2 S from rfl, sum_insert h]
      change ∑ p ∈ S, weight p ≤ 1/16 at hS
      linarith
  have hd : ∀ d ∈ D, 0<d ∧ d ≤ D.sup id ∧ ∀ p, p.Prime → p ∣ d → p ∈ P := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    refine ⟨by omega,le_sup (f := id) hd,fun p hpp hpd => ?_⟩
    exact mem_insert.mpr ((hroot q hq).2 p hpp hpd)
  have hsum : ∑ d ∈ D, weight d ≤ 5 := smooth_bound P hp (D.sup id) D hd
  have hqle : ∀ q ∈ R, 1 / Real.sqrt ((q:ℝ)-1) ≤ 2 * weight (q+1) := by
    intro q hq
    have hh : (3:ℝ) ≤ q := by exact_mod_cast (hroot q hq).1
    have h1 : 0 < Real.sqrt ((q:ℝ)-1) := Real.sqrt_pos.mpr (by linarith)
    have h2' : 0 < Real.sqrt ((q:ℝ)+1) := Real.sqrt_pos.mpr (by linarith)
    have hh' : Real.sqrt ((q:ℝ)+1) ≤ 2*Real.sqrt ((q:ℝ)-1) := by
      nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ q+1),
        Real.sq_sqrt (by linarith : (0:ℝ) ≤ q-1),
        sq_nonneg (Real.sqrt ((q:ℝ)+1)-2*Real.sqrt ((q:ℝ)-1))]
    unfold weight
    push_cast
    rw [mul_one_div, div_le_div_iff₀ h1 h2']
    linarith
  have hinj : ∀ a ∈ R, ∀ b ∈ R, a+1=b+1 → a=b := by omega
  calc
    ∑ q ∈ R, 1 / Real.sqrt ((q:ℝ)-1) ≤ ∑ q ∈ R, 2*weight (q+1) := sum_le_sum hqle
    _ = 2*∑ d ∈ D, weight d := by rw [← mul_sum, show D = R.image (fun q => q+1) from rfl, sum_image hinj]
    _ ≤ 10 := by linarith

end SmoothRoots


namespace PrimeChains

-- Every prime-power component is counted, including the power of two.
theorem component_moment {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2∣n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hlarge : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (∑ p ∈ n.primeFactors, 1 / Real.sqrt ((p ^ n.factorization p : ℕ) : ℝ)) ≤ 42 := by
  classical
  have hn0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hps
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h => hps ((hS p).2 ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).2 h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  have hfilter : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨hp, hp2, hsq⟩ := (hS p).1 h
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩⟩, h⟩
  rw [hfilter] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he), Finset.ne_of_mem_erase he⟩
  have hK : ∀ r : ℕ, r.Prime → r ∣ ∏ z ∈ S, z ^ n.factorization z → r ∈ S := by
    intro r hr hd
    obtain ⟨p, hp, hpow⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr ((hS p).1 hp).1).mp (hr.dvd_of_dvd_pow hpow)]
  obtain ⟨L, -, hroot, hc⟩ := chain_roots hP hK E
  have hmass := RepeatedPrimes.reciprocal_sqrt_sum_le S hlarge hbudget
  have hr := SmoothRoots.root_sum_le S L hmass (by
    intro q hq
    obtain ⟨hq3, _, hpf⟩ := hroot q hq
    refine ⟨hq3, fun p hp hd => ?_⟩
    exact Finset.mem_insert.mp (hpf (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)))
  let w := fun p : ℕ => 1 / Real.sqrt ((p ^ n.factorization p : ℕ) : ℝ)
  have hsimple : ∑ p∈P, w p ≤ 40 := by
    have hle : ∑ p∈P, w p ≤ ∑ p∈P, 1 / Real.sqrt ((p:ℝ)-1) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨he, hnot⟩ := Finset.mem_filter.mp hp
      have hfac := hs p (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he) hnot
      dsimp only [w]
      rw [hfac,pow_one]
      have hpp : (1:ℝ)<p := by exact_mod_cast (hP p hp).1.one_lt
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
    linarith
  have hrepeat : ∑ p∈S, w p ≤ 1/16 := by
    refine le_trans (Finset.sum_le_sum (fun p hp => ?_)) hmass
    dsimp only [w]
    obtain ⟨hpp, _, hpow⟩ := (hS p).1 hp
    have hmin := (hpp.pow_dvd_iff_le_factorization hn0).1 hpow
    have hle := Nat.pow_le_pow_right hpp.pos (show 1 ≤ n.factorization p by omega)
    rw [pow_one] at hle
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hpp.pos))
    exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
  have hb : w 2 ≤ 1 := by
    dsimp only [w]
    have hbin : (1:ℝ) ≤ ((2 ^ n.factorization 2 : ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ (2:ℕ)^n.factorization 2 from Nat.one_le_pow _ _ (by decide))
    have hsq := Real.sqrt_le_sqrt hbin
    rw [Real.sqrt_one] at hsq
    simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hsq)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩
  have oddsum := Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2) (fun p => p∈S) w
  rw [hfilter] at oddsum
  change (∑ p∈S, w p) + (∑ p∈P, w p) = _ at oddsum
  change (∑ p∈n.primeFactors, w p) ≤ 42
  rw [← Finset.add_sum_erase _ _ h2mem]
  linarith

end PrimeChains

namespace BoundedProducts

-- The finite product separation and product loss estimates are adapted from the project reduction for Erdos1052.R2.H1.R3.H2.R1.H1.R3.
private theorem wt_nonneg (z : ℕ) : 0 ≤ ((z:ℝ)/((z:ℝ)+1)) := by positivity

private theorem wt_le (z : ℕ) : ((z:ℝ)/((z:ℝ)+1)) ≤ 1 := by
  exact (div_le_one (by positivity)).mpr (by linarith)

private theorem wt_lt (z : ℕ) : ((z:ℝ)/((z:ℝ)+1)) < 1 := by
  exact (div_lt_one (by positivity)).mpr (by linarith)

-- U and V are the numerator and denominator of the partial product.
private theorem tail_loss (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : ∀ p ∈ s, x ≤ f p) :
    x * (∏ p ∈ s, (f p+1)) ≤ x * (∏ p ∈ s, f p) + s.card * (∏ p ∈ s, (f p+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have hi := ih (fun z hz => hx z (Finset.mem_insert_of_mem hz))
    have hxy := hx y (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
    nlinarith only [Nat.mul_le_mul_right (f y) hi,
      Nat.mul_le_mul_right (∏ z ∈ s, (f z+1)) (show x ≤ f y+1 by omega),
      Nat.zero_le (s.card * ∏ z ∈ s, (f z+1))]

/-- Products of bounded length lying strictly below a fixed positive rational
have a uniform gap from it, even if the components are unbounded. -/
private theorem separation (k M : ℕ) : ∃ C : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ),
    s.card ≤ k → a ≤ M → b ≤ M →
    let U := ∏ p ∈ s, (f p+1)
    let V := ∏ p ∈ s, f p
    a*U < b*V → U ≤ C*(b*V-a*U) := by
  induction k generalizing M with
  | zero =>
    refine ⟨1, fun s f a b hk _ _ => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.prod_empty, mul_one, one_mul]
    omega
  | succ k ih =>
    let T := 2*(k+1)*M
    obtain ⟨C,hC⟩ := ih (M*(T+1))
    refine ⟨max 2 ((T+1)*C), fun s f a b hk ha hb => ?_⟩
    dsimp only
    intro h
    by_cases hex : ∃ p ∈ s, f p ≤ T
    · obtain ⟨p,hp,hpT⟩ := hex
      rw [← Finset.mul_prod_erase s (fun i => f i+1) hp,
          ← Finset.mul_prod_erase s f hp] at h ⊢
      have hrem := hC (s.erase p) f (a*(f p+1)) (b*f p)
        (by rw [Finset.card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
        (by simpa only [mul_assoc] using h)
      have hmul := Nat.mul_le_mul (show f p+1 ≤ T+1 by omega) hrem
      simp only [mul_assoc] at *
      exact hmul.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..))
    · let U := ∏ p ∈ s, (f p+1)
      let V := ∏ p ∈ s, f p
      change a*U < b*V at h
      change U ≤ _*(b*V-a*U)
      have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
      have hab : a < b := by
        by_contra! hba
        exact (not_lt_of_ge (Nat.mul_le_mul hba hVU)) h
      have hcut := Nat.mul_le_mul_left (2*(k+1)) hb
      have hg := tail_loss s f (2*b*(k+1)) (fun p hp => by
        have hn : ¬ f p ≤ T := fun h => hex ⟨p,hp,h⟩
        dsimp [T] at hn
        nlinarith only [hn,hcut])
      change 2*b*(k+1)*U ≤ 2*b*(k+1)*V+s.card*U at hg
      have hcancel : (k+1)*(2*b*U) ≤ (k+1)*(2*b*V+U) := by
        nlinarith only [hg,Nat.mul_le_mul_right U hk]
      have h2 := Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos k)
      have h3 := Nat.mul_le_mul_right U (show a+1 ≤ b from hab)
      have hd := Nat.sub_add_cancel (Nat.le_of_lt h)
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 2 ((T+1)*C)))
      nlinarith only [h2,h3,hd]


private lemma product_loss (P : Finset ℕ) (f : ℕ → ℕ) :
    1 - ∏ p ∈ P, ((f p:ℝ)/((f p:ℝ)+1)) ≤ ∑ p ∈ P, (1/((f p:ℝ)+1)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp,Finset.sum_insert hp]
    have U : ∏ q ∈ P, ((f q:ℝ)/((f q:ℝ)+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => wt_nonneg _) (fun _ _ => wt_le _)
    have one : 1-((f p:ℝ)/((f p:ℝ)+1)) = 1/((f p:ℝ)+1) := by
      field_simp
      ring
    nlinarith only [ih,one,mul_nonneg (sub_nonneg.mpr U) (sub_nonneg.mpr (wt_le (f p)))]

private theorem head_gap (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
    (1/2 : ℝ) < ∏ p ∈ s, ((f p:ℝ)/((f p:ℝ)+1)) →
    1/2 + δ ≤ ∏ p ∈ s, ((f p:ℝ)/((f p:ℝ)+1)) := by
  obtain ⟨C,hC⟩ := separation k 2
  refine ⟨1/(2*((C:ℝ)+1)),by positivity,?_⟩
  intro s f hk
  let u := ∏ p ∈ s, (f p + 1)
  let v := ∏ p ∈ s, f p
  have up : 0 < u := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have uq : (0:ℝ) < u := by exact_mod_cast up
  have eq : (∏ p ∈ s, ((f p:ℝ)/((f p:ℝ)+1))) = (v:ℝ)/u := by
    simp [u,v,Finset.prod_div_distrib]
  rw [eq]
  intro gt
  have gt' := (lt_div_iff₀ uq).mp gt
  have h : u < 2*v := by exact_mod_cast (show (u:ℝ) < 2*v by linarith)
  have sep := hC s f 1 2 hk (by decide) (by decide) (by simpa [u,v] using h)
  change u ≤ C*(2*v-1*u) at sep
  simp only [one_mul] at sep
  have qsep : (u:ℝ) ≤ (C:ℝ)*(2*(v:ℝ)-u) := by
    have q := (Nat.cast_le (α:=ℝ)).mpr sep
    simpa only [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_ofNat] using q
  have hCpos : (0:ℝ) < (C:ℝ)+1 := by positivity
  rw [le_div_iff₀ uq]
  field_simp
  nlinarith only [qsep,gt']


-- The full reciprocal abundancy product is 1/2. Omitting 2 makes the partial product strictly larger.
theorem many_small_components (k : ℕ) : ∃ L : ℕ, ∀ (P : Finset ℕ) (f : ℕ → ℕ),
    2 ∈ P → L < f 2 → (∀ p ∈ P, 0 < f p) →
    (∏ p ∈ P, ((f p : ℝ) / ((f p : ℝ) + 1))) = 1/2 →
    (∑ p ∈ P, 1 / Real.sqrt (f p : ℝ)) ≤ 42 →
    k < (P.filter fun p => p ≠ 2 ∧ f p ≤ L).card := by
  classical
  obtain ⟨δ,hδ,gap⟩ := head_gap k
  obtain ⟨t,ht⟩ := exists_nat_gt ((42:ℝ)/δ)
  have ht' : 42 < (t:ℝ)*δ := (div_lt_iff₀ hδ).mp ht
  have htpos : (0:ℝ) < t := lt_trans (by positivity) ht
  refine ⟨t^2, ?_⟩
  intro P f two large pos bal mom
  let H := P.filter (fun p => p ≠ 2 ∧ f p ≤ t^2)
  let T := P \ H
  let w := fun p : ℕ => (f p:ℝ)/((f p:ℝ)+1)
  have hH : H ⊆ P := Finset.filter_subset _ _
  have hprod : (∏ p ∈ T, w p) * (∏ p ∈ H, w p) = 1/2 := (Finset.prod_sdiff hH).trans bal
  have htail2 : 2 ∈ T := Finset.mem_sdiff.mpr ⟨two,by simp [H]⟩
  have plt : (∏ p ∈ T, w p) < 1 := by
    rw [← Finset.mul_prod_erase T w htail2]
    have rem : (∏ p ∈ T.erase 2, w p) ≤ 1 := Finset.prod_le_one (fun _ _ => wt_nonneg _) (fun _ _ => wt_le _)
    calc _ ≤ w 2 * 1 := mul_le_mul_of_nonneg_left rem (wt_nonneg _)
         _ < 1 := by simpa [w] using wt_lt (f 2)
  have hHpos : 0 < ∏ p ∈ H, w p := Finset.prod_pos fun p hp =>
    div_pos (by exact_mod_cast pos p (hH hp)) (by positivity)
  have hlarge (p : ℕ) (hp : p ∈ T) : t^2 < f p := by
    obtain ⟨hP,hout⟩ := Finset.mem_sdiff.mp hp
    by_cases heq : p = 2
    · simpa [heq] using large
    · exact lt_of_not_ge (fun le => hout (Finset.mem_filter.mpr ⟨hP,heq,le⟩))
  have cost : (t:ℝ)*(∑ p ∈ T, 1/((f p:ℝ)+1)) ≤ 42 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g:=fun p => 1/Real.sqrt (f p:ℝ)) (fun p hp => ?_)) ?_
    · have hf : 0 < (f p:ℝ) := by exact_mod_cast pos p (Finset.mem_sdiff.mp hp).1
      have hs := Real.sq_sqrt hf.le
      have hx : (t:ℝ)^2 ≤ f p := by exact_mod_cast (hlarge p hp).le
      have htroot : (t:ℝ) ≤ Real.sqrt (f p:ℝ) := by
        apply (sq_le_sq₀ htpos.le (Real.sqrt_nonneg _)).mp
        linarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hf)]
      nlinarith only [hs,mul_le_mul_of_nonneg_right htroot (Real.sqrt_nonneg (f p))]
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset : T ⊆ P) (fun i _ _ => by positivity)) mom
  have ssmall : (∑ p ∈ T, 1/((f p:ℝ)+1)) < δ := by
    exact lt_of_mul_lt_mul_left (cost.trans_lt ht') htpos.le
  by_contra! hcard
  have hhead : (1/2:ℝ) < ∏ p ∈ H, w p := by
    rw [← hprod]
    simpa using mul_lt_mul_of_pos_right plt hHpos
  have hg := gap H f hcard hhead
  have loss := product_loss T f
  change 1 - (∏ p ∈ T, w p) ≤ _ at loss
  have Hle : (∏ p ∈ H, w p) ≤ 1 := Finset.prod_le_one (fun _ _ => wt_nonneg _) (fun _ _ => wt_le _)
  change 1/2 + δ ≤ ∏ p ∈ H, w p at hg
  nlinarith only [hprod,hg,loss,ssmall,mul_nonneg (sub_nonneg.mpr Hle) (sub_nonneg.mpr plt.le)]

end BoundedProducts

namespace LocalCounts

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

-- The product identity is the real-valued version of all_weights in
-- Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.
private theorem all_component_weights {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) /
      (((p ^ n.factorization p : ℕ) : ℝ) + 1))) = 1 / 2 := by
  have num := prod_primeFactors_pow_self hn.2.ne'
  have denom : (∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) + 1)) =
      2 * (n : ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_comm 1] using prod_eq_two_mul hn :
      (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n)
  simp only [Finset.prod_div_distrib, denom, ← Nat.cast_prod, num]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.2
  field_simp

theorem sparse_many_simple (k : ℕ) : ∃ L A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    A < padicValNat 2 n →
    k < (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ L)).card := by
  classical
  obtain ⟨L₁, h₁⟩ := BoundedProducts.many_small_components k
  obtain ⟨L₂, h₂⟩ := BoundedProducts.many_small_components (k + L₁)
  let L := max L₁ L₂
  refine ⟨L, L, ?_⟩
  intro n S hn hS hlarge hbudget ha
  have hn0 := hn.2.ne'
  have htwo : 2 ∣ n := by
    by_contra h
    rw [padicValNat.eq_zero_of_not_dvd h] at ha
    omega
  let f := fun p : ℕ => p ^ n.factorization p
  have h2L : L < f 2 := by
    dsimp [f]
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha.trans Nat.lt_two_pow_self
  have h2p := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn0⟩
  have hf : ∀ p ∈ n.primeFactors, 0 < f p :=
    fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hmom := PrimeChains.component_moment hn htwo hS hlarge hbudget
  let H := fun L' : ℕ => n.primeFactors.filter (fun p => p ≠ 2 ∧ f p ≤ L')
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ L)
  have hsub (L' : ℕ) (hle : L' ≤ L) : H L' ⊆ P ∪ S.filter (· ≤ L') := by
    intro p hp
    obtain ⟨hprime, hodd, hcut⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hprime
    have hfac := pp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hprime)
    have hbase : p ≤ f p := by
      simpa [f] using (Nat.pow_le_pow_right pp.pos (show 1 ≤ n.factorization p from hfac))
    by_cases he : n.factorization p = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hprime,hodd,he,hbase.trans (hcut.trans hle)⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨(hS p).2 ⟨pp,hodd,(pp.pow_dvd_iff_le_factorization hn0).2
        (by omega)⟩,hbase.trans hcut⟩
  change k < P.card
  by_cases hSc : L₁ < S.card
  · have h := hsub L₁ (le_max_left ..)
    have hempty : S.filter (· ≤ L₁) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro z hz
      obtain ⟨hzS,hzL⟩ := Finset.mem_filter.mp hz
      have := (hlarge z hzS).2
      omega
    rw [hempty, Finset.union_empty] at h
    exact (h₁ n.primeFactors f h2p ((le_max_left ..).trans_lt h2L)
      hf (all_component_weights hn) hmom).trans_le (Finset.card_le_card h)
  · have hH : k + L₁ < (H L₂).card := h₂ n.primeFactors f h2p ((le_max_right ..).trans_lt h2L)
      hf (all_component_weights hn) hmom
    have hc := (Finset.card_le_card (hsub L₂ (le_max_right ..))).trans (Finset.card_union_le ..)
    have hs := Finset.card_le_card (Finset.filter_subset (· ≤ L₂) S)
    omega

end LocalCounts


/-- At each fixed cutoff, only a bounded number of simple odd primes with
power-of-two successors can persist at arbitrarily high two-adic valuation.
The count bound is common to all cutoffs. The valuation threshold can depend on the cutoff. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ L : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (8191 ∣ n ∨ 7933 ∣ n) →
    A < padicValNat 2 n →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ L)).filter (fun p => p + 1 = 2 ^ ((p + 1).factorization 2))).card ≤ k

/-- The corresponding finite-cutoff count for simple odd primes whose
successor has an odd prime divisor. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ L : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (8191 ∣ n ∨ 7933 ∣ n) →
    A < padicValNat 2 n →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ L)).filter (fun p => ¬ (p + 1 = 2 ^ ((p + 1).factorization 2)))).card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨k, hk⟩ ⟨j, hj⟩
  obtain ⟨L, A, many⟩ := LocalCounts.sparse_many_simple (k+j)
  obtain ⟨B, hb⟩ := hk L
  obtain ⟨C, hc⟩ := hj L
  refine ⟨max A (max B C), ?_⟩
  intro n hn hnonsq S hS hlarge hbudget h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h607 h3967 h48 hthin hbranch
  by_contra! unbounded
  obtain ⟨ha, hbc⟩ := max_lt_iff.mp unbounded
  obtain ⟨hbA, hcA⟩ := max_lt_iff.mp hbc
  have hhi := many n S hn hS hlarge hbudget ha
  have hb' := hb n hn hnonsq S hS hlarge hbudget h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h607 h3967 h48 hthin hbranch hbA
  have hc' := hc n hn hnonsq S hS hlarge hbudget h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h607 h3967 h48 hthin hbranch hcA
  have part := Finset.card_filter_add_card_filter_not (s := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ L)) (fun p => p + 1 = 2 ^ ((p + 1).factorization 2))
  rw [← part] at hhi
  exact (not_lt_of_ge (Nat.add_le_add hb' hc')) hhi

/-- A uniform valuation bound implies both finite-cutoff conditions. -/
theorem converse (original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1) : H1 ∧ H2 := by
  obtain ⟨A, hA⟩ := original
  constructor <;> refine ⟨0, fun _ => ⟨A, ?_⟩⟩ <;>
    intro n hn hnonsq S hS hlarge hbudget h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h607 h3967 h48 hthin hbranch high <;> exact (not_lt_of_ge (hA n hn hnonsq S hS hlarge hbudget h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h607 h3967 h48 hthin hbranch) high).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

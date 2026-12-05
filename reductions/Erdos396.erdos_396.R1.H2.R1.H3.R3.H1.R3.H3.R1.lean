import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3

/-!
# Large-prime tests for runs of self-dividing central-binomial indices

At a prime above twice the run length, every exponent required at an
individual position can be tested at the starting index. Constant weights
one give the square of the product of the shifts. The finite set of smaller
primes changes the upper-density question by zero.

The whole-product comparison for Problems 396 and 727 was recorded by
Plasma AI in L23, and Pomerance studied single shifts. H1 here concerns
each individual endpoint, with an independent multiplicity at every position.
The fixed-prime counting argument up to single_prime_window_scarce is
from mijuny's merged finite-prime proof, commit f4bbf4a26a9d3aed5fa083a8292ce93629337ecd.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1

open Finset
open scoped Classical

open scoped Classical

private lemma kummer_carry_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      n.centralBinom.factorization p := by
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  have hset : (Finset.Icc 1 (Nat.log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
    omega
  rw [hset]

private lemma carry_of_max_digit {p t n : ℕ} (hp : p.Prime)
    (hdig : (n / p ^ t) % p = p - 1) :
    p ^ (t + 1) ≤ 2 * (n % p ^ (t + 1)) ∧ t + 1 ≤ Nat.log p (2 * n) := by
  let q := p ^ t
  have hq : 0 < q := pow_pos hp.pos t
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have h2 : n / q = p * ((n / q) / p) + (n / q) % p := (Nat.div_add_mod (n / q) p).symm
  have hmod_q : n % q < q := Nat.mod_lt n hq
  have hmod_p : (n / q) % p < p := Nat.mod_lt (n / q) hp.pos
  have hlt : q * ((n / q) % p) + n % q < q * p := by
    have : q * ((n / q) % p) ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
    have : q * (p - 1) + q = q * p := by
      calc q * (p - 1) + q = q * ((p - 1) + 1) := by ring
        _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hdecomp : n = (q * ((n / q) % p) + n % q) + (q * p) * ((n / q) / p) := by
    conv_lhs => rw [h1, h2]
    ring
  have hrem : n % (q * p) = q * ((n / q) % p) + n % q := by
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hpow : p ^ (t + 1) = q * p := by rw [pow_succ]
  have hcarry : p ^ (t + 1) ≤ 2 * (n % p ^ (t + 1)) := by
    rw [hpow, hrem]
    change q * p ≤ 2 * (q * ((n / p ^ t) % p) + n % q)
    rw [hdig]
    have hqp : q * p ≤ 2 * (q * (p - 1)) := by
      have : p ≤ 2 * (p - 1) := by omega
      calc q * p ≤ q * (2 * (p - 1)) := Nat.mul_le_mul_left q this
        _ = 2 * (q * (p - 1)) := by ring
    omega
  have h2n : p ^ (t + 1) ≤ 2 * n :=
    hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  exact ⟨hcarry, Nat.le_log_of_pow_le hp.one_lt h2n⟩

private noncomputable def maxDigitCount (p D n : ℕ) : ℕ :=
  ((Finset.range D).filter (fun t => (n / p ^ t) % p = p - 1)).card

private lemma maxDigitCount_le_centralBinom {p D n : ℕ} (hp : p.Prime) :
    maxDigitCount p D n ≤ n.centralBinom.factorization p := by
  have hinj : ((Finset.range D).filter (fun t => (n / p ^ t) % p = p - 1)).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ ?_
    · intro t ht
      dsimp only
      obtain ⟨_, hdig⟩ := Finset.mem_filter.mp ht
      obtain ⟨hcarry, hlog⟩ := carry_of_max_digit hp hdig
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, hcarry⟩
    · intro a _ b _ hab
      dsimp only at hab
      omega
  exact hinj.trans (kummer_carry_le_centralBinom hp)

private lemma maxDigitCount_periodic {p D q u : ℕ} (hp : 0 < p) (_hu : u < p ^ D) :
    maxDigitCount p D (u + p ^ D * q) = maxDigitCount p D u := by
  unfold maxDigitCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun ht => ?_
  have hsplit : p ^ D = p ^ t * (p * p ^ (D - t - 1)) := by
    rw [← pow_succ', ← pow_add, show t + (D - t - 1 + 1) = D by omega]
  have hdiv : (u + p ^ D * q) / p ^ t = u / p ^ t + p * (p ^ (D - t - 1) * q) := by
    have heq : u + p ^ D * q = u + p ^ t * (p * (p ^ (D - t - 1) * q)) := by
      rw [hsplit]
      ring
    rw [heq, Nat.add_mul_div_left _ _ (pow_pos hp t)]
  rw [hdiv, Nat.add_mul_mod_self_left]

private lemma maxDigitCount_split {p A s lo hi : ℕ} (hp : 0 < p) (hlo : lo < p ^ A) :
    maxDigitCount p (A + s) (lo + p ^ A * hi) =
      maxDigitCount p A lo + maxDigitCount p s hi := by
  let shift : ℕ → ℕ := fun j => A + j
  have hshift_inj : Function.Injective shift := fun a b h => by
    dsimp [shift] at h
    omega
  have h1 : (Finset.range (A + s)).filter
      (fun t => ((lo + p ^ A * hi) / p ^ t) % p = p - 1) =
      ((Finset.range A).filter (fun t => ((lo + p ^ A * hi) / p ^ t) % p = p - 1)) ∪
      (((Finset.range s).filter (fun j => (hi / p ^ j) % p = p - 1)).image shift) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, shift]
    constructor
    · rintro ⟨ht, hdig⟩
      by_cases htA : t < A
      · exact Or.inl ⟨htA, hdig⟩
      · refine Or.inr ⟨t - A, ⟨by omega, ?_⟩, by omega⟩
        have ht_eq : t = A + (t - A) := by omega
        rw [ht_eq, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (pow_pos hp A), Nat.div_eq_of_lt hlo, zero_add] at hdig
        exact hdig
    · rintro (⟨htA, hdig⟩ | ⟨j, ⟨hjs, hdig⟩, rfl⟩)
      · exact ⟨by omega, hdig⟩
      · refine ⟨by omega, ?_⟩
        rw [pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (pow_pos hp A), Nat.div_eq_of_lt hlo, zero_add]
        exact hdig
  have hdisj : Disjoint
      ((Finset.range A).filter (fun t => ((lo + p ^ A * hi) / p ^ t) % p = p - 1))
      (((Finset.range s).filter (fun j => (hi / p ^ j) % p = p - 1)).image shift) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hlt : t < A := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht2
    dsimp [shift] at hlt
    omega
  have hleft : ((Finset.range A).filter
      (fun t => ((lo + p ^ A * hi) / p ^ t) % p = p - 1)).card = maxDigitCount p A lo :=
    maxDigitCount_periodic hp hlo
  unfold maxDigitCount at hleft ⊢
  rw [h1, Finset.card_union_of_disjoint hdisj, hleft, Finset.card_image_of_injective _ hshift_inj]

private lemma card_zero_maxDigit {p s : ℕ} (hp : 2 ≤ p) :
    ((Finset.range (p ^ s)).filter (fun w => maxDigitCount p s w = 0)).card = (p - 1) ^ s := by
  induction s with
  | zero =>
    have hset : (Finset.range (p ^ 0)).filter (fun w => maxDigitCount p 0 w = 0) = {0} := by
      ext w
      simp [maxDigitCount]
    rw [hset]
    simp
  | succ s ih =>
    let S := (Finset.range (p ^ s)).filter (fun w => maxDigitCount p s w = 0)
    let T := Finset.range (p - 1)
    have hbij : ((Finset.range (p ^ (s + 1))).filter (fun u => maxDigitCount p (s + 1) u = 0)).card =
        (S ×ˢ T).card := by
      refine Finset.card_bij (fun u _ => (u % p ^ s, u / p ^ s)) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hu_lt, hcnt⟩ := Finset.mem_filter.mp hu
        have hu_lt' : u < p ^ s * p := by simpa [pow_succ] using Finset.mem_range.mp hu_lt
        have hlo : u % p ^ s < p ^ s := Nat.mod_lt u (pow_pos (by omega) s)
        have hhi : u / p ^ s < p := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hu_lt')
        have heq : u % p ^ s + p ^ s * (u / p ^ s) = u := by
          rw [add_comm]
          exact Nat.div_add_mod u (p ^ s)
        rw [← heq, maxDigitCount_split (by omega) hlo] at hcnt
        have hcnt1 : maxDigitCount p s (u % p ^ s) = 0 := by omega
        have hcnt2 : maxDigitCount p 1 (u / p ^ s) = 0 := by omega
        have hne : u / p ^ s ≠ p - 1 := by
          intro hbad
          have hmem : 0 ∈ (Finset.range 1).filter (fun j => ((u / p ^ s) / p ^ j) % p = p - 1) := by
            simp [hbad, Nat.mod_eq_of_lt (show p - 1 < p by omega)]
          have hpos : 0 < maxDigitCount p 1 (u / p ^ s) := Finset.card_pos.mpr ⟨0, hmem⟩
          omega
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlo, hcnt1⟩,
          Finset.mem_range.mpr (by omega)⟩
      · intro u1 _ u2 _ hpair
        have h1 := Prod.mk.inj hpair
        have e1 := (Nat.div_add_mod u1 (p ^ s)).symm
        have e2 := (Nat.div_add_mod u2 (p ^ s)).symm
        rw [h1.1, h1.2] at e1
        exact e1.trans e2.symm
      · rintro ⟨lo, hi⟩ hmem
        obtain ⟨hloS, hhiT⟩ := Finset.mem_product.mp hmem
        obtain ⟨hlo_r, hlo_c⟩ := Finset.mem_filter.mp hloS
        have hlo_lt : lo < p ^ s := Finset.mem_range.mp hlo_r
        have hhi_lt : hi < p - 1 := Finset.mem_range.mp hhiT
        let u := lo + p ^ s * hi
        have hu_lt : u < p ^ (s + 1) := by
          rw [pow_succ]
          have : p ^ s * hi + p ^ s ≤ p ^ s * p := by
            calc p ^ s * hi + p ^ s = p ^ s * (hi + 1) := by ring
              _ ≤ p ^ s * p := Nat.mul_le_mul_left _ (by omega)
          omega
        have hdiv : u / p ^ s = hi := by
          dsimp [u]
          rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) s), Nat.div_eq_of_lt hlo_lt, zero_add]
        have hmod : u % p ^ s = lo := by
          dsimp [u]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
        have hhi_c : maxDigitCount p 1 hi = 0 := by
          unfold maxDigitCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
          subst hj0
          simp [Nat.mod_eq_of_lt (show hi < p by omega), show hi ≠ p - 1 by omega]
        have hu_c : maxDigitCount p (s + 1) u = 0 := by
          dsimp [u]
          rw [maxDigitCount_split (by omega) hlo_lt, hlo_c, hhi_c]
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_c⟩,
          Prod.ext hmod hdiv⟩
    rw [hbij, Finset.card_product, ih, Finset.card_range, pow_succ]

private lemma card_few_maxDigits {p : ℕ} (hp : 2 ≤ p) (B s : ℕ) :
    ((Finset.range (p ^ (B * s))).filter (fun u => maxDigitCount p (B * s) u < B)).card * p ^ s ≤
      B * p ^ (B * s) * (p - 1) ^ s := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit_len : (B + 1) * s = B * s + s := Nat.succ_mul B s
    let F1 := (Finset.range (p ^ ((B + 1) * s))).filter
      (fun u => maxDigitCount p ((B + 1) * s) u < B + 1)
    let FB := (Finset.range (p ^ (B * s))).filter
      (fun lo => maxDigitCount p (B * s) lo < B)
    let Zs := (Finset.range (p ^ s)).filter (fun hi => maxDigitCount p s hi = 0)
    let Left := Finset.range (p ^ (B * s)) ×ˢ Zs
    let Right := FB ×ˢ Finset.range (p ^ s)
    have hcard_le : F1.card ≤ (Left ∪ Right).card := by
      refine Finset.card_le_card_of_injOn (fun u => (u % p ^ (B * s), u / p ^ (B * s))) ?_ ?_
      · intro u hu
        obtain ⟨hu_r, hu_c⟩ := Finset.mem_filter.mp hu
        have hu_lt : u < p ^ (B * s) * p ^ s := by
          simpa [hsplit_len, pow_add] using Finset.mem_range.mp hu_r
        have hlo_lt : u % p ^ (B * s) < p ^ (B * s) := Nat.mod_lt u (pow_pos (by omega) _)
        have hhi_lt : u / p ^ (B * s) < p ^ s :=
          Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hu_lt)
        have heq : u % p ^ (B * s) + p ^ (B * s) * (u / p ^ (B * s)) = u := by
          rw [add_comm]
          exact Nat.div_add_mod u (p ^ (B * s))
        rw [hsplit_len, ← heq, maxDigitCount_split (by omega) hlo_lt] at hu_c
        by_cases hhi0 : maxDigitCount p s (u / p ^ (B * s)) = 0
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hlo_lt,
             Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi_lt, hhi0⟩⟩)
        · have hlo_B : maxDigitCount p (B * s) (u % p ^ (B * s)) < B := by omega
          exact Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlo_lt, hlo_B⟩,
             Finset.mem_range.mpr hhi_lt⟩)
      · intro u1 _ u2 _ hpair
        have h1 := Prod.mk.inj hpair
        have e1 := (Nat.div_add_mod u1 (p ^ (B * s))).symm
        have e2 := (Nat.div_add_mod u2 (p ^ (B * s))).symm
        rw [h1.1, h1.2] at e1
        exact e1.trans e2.symm
    have hLeft_card : Left.card = p ^ (B * s) * (p - 1) ^ s := by
      simp [Left, Zs, card_zero_maxDigit hp]
    have hRight_card : Right.card = FB.card * p ^ s := by
      simp [Right]
    have hF1_le : F1.card ≤ (B + 1) * p ^ (B * s) * (p - 1) ^ s := by
      calc F1.card
          ≤ (Left ∪ Right).card := hcard_le
        _ ≤ Left.card + Right.card := Finset.card_union_le _ _
        _ = p ^ (B * s) * (p - 1) ^ s + FB.card * p ^ s := by rw [hLeft_card, hRight_card]
        _ ≤ p ^ (B * s) * (p - 1) ^ s + B * p ^ (B * s) * (p - 1) ^ s :=
            Nat.add_le_add_left ih _
        _ = (B + 1) * p ^ (B * s) * (p - 1) ^ s := by ring
    calc F1.card * p ^ s
        ≤ ((B + 1) * p ^ (B * s) * (p - 1) ^ s) * p ^ s := Nat.mul_le_mul_right _ hF1_le
      _ = (B + 1) * (p ^ (B * s) * p ^ s) * (p - 1) ^ s := by ring
      _ = (B + 1) * p ^ ((B + 1) * s) * (p - 1) ^ s := by rw [← pow_add, ← hsplit_len]

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

private lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

private lemma mod_hit_bound (N q c : ℕ) :
    ((Finset.range N).filter (fun n => n % q = c)).card ≤ N / q + 1 := by
  refine (Finset.card_le_card_of_injOn (fun n => n / q)
    (s := (Finset.range N).filter (fun n => n % q = c))
    (t := Finset.range (N / q + 1)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro n hn
    dsimp only
    have hlt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
  · intro a ha b hb hdiv
    have hma := (Finset.mem_filter.mp ha).2
    have hmb := (Finset.mem_filter.mp hb).2
    have ea := (Nat.div_add_mod a q).symm
    have eb := (Nat.div_add_mod b q).symm
    dsimp only at hdiv
    rw [hdiv, hma, ← hmb] at ea
    exact ea.trans eb.symm

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma single_prime_window_scarce {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (K : ℕ) (hK : 0 < K) :
    ∃ M₀ : ℕ, ∀ N ≥ M₀,
      K * ((Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card ≤ N := by
  let r := 4 * K * L
  let B := L * r
  have hp2 : 2 ≤ p := hp.two_le
  have hpr_gt : 4 * K * L < p ^ r :=
    (lt_two_pow_self r).trans_le (Nat.pow_le_pow_left hp2 r)
  have hB_pos : 0 < B := by dsimp [B, r]; positivity
  have hratio_lt : ((p - 1 : ℕ) : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (show p - 1 < p by omega)
  have hratio_nn : 0 ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by positivity
  have htend : Filter.Tendsto (fun s : ℕ => (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ s)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have heps : (0 : ℝ) < 1 / (4 * (K : ℝ) * (B : ℝ)) := by positivity
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds heps))
  let s := max s₀ 1
  have hs_small : 4 * K * B * (p - 1) ^ s ≤ p ^ s := by
    have hs_lt := hs₀ s (le_max_left _ _)
    have hps_pos : (0 : ℝ) < (p : ℝ) ^ s := by positivity
    rw [div_pow, div_lt_div_iff₀ hps_pos (by positivity)] at hs_lt
    have hR : ((4 * K * B * (p - 1) ^ s : ℕ) : ℝ) ≤ ((p ^ s : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    exact Nat.cast_le.mp hR
  let D := B * s
  let Q := p ^ D
  have hQ_pos : 0 < Q := pow_pos hp.pos D
  let FB := (Finset.range Q).filter (fun u => maxDigitCount p D u < B)
  have hFB_bound : 4 * K * FB.card ≤ Q := by
    have hc := card_few_maxDigits hp2 B s
    have hmul : 4 * K * (FB.card * p ^ s) ≤ Q * p ^ s := by
      calc 4 * K * (FB.card * p ^ s)
          ≤ 4 * K * (B * Q * (p - 1) ^ s) := Nat.mul_le_mul_left (4 * K) hc
        _ = Q * (4 * K * B * (p - 1) ^ s) := by ring
        _ ≤ Q * p ^ s := Nat.mul_le_mul_left Q hs_small
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) (pow_pos hp.pos s)
  refine ⟨4 * K * L + Q + 2 * L, ?_⟩
  intro N hN
  let M := N + L
  let Bad := (Finset.range N).filter (fun a =>
    (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)
  let HighVal := (Finset.range L).biUnion
    (fun i => (Finset.range M).filter (fun n => n % p ^ r = i % p ^ r))
  let FewCarries := (Finset.range M).filter (fun n => maxDigitCount p D n < B)
  have hBad_le : Bad.card ≤ HighVal.card + FewCarries.card := by
    have hinj : Bad.card ≤ (HighVal ∪ FewCarries).card := by
      refine Finset.card_le_card_of_injOn (fun a => a + L) ?_ ?_
      · intro a ha
        dsimp only
        obtain ⟨ha_r, hlt_val⟩ := Finset.mem_filter.mp ha
        have haN : a < N := Finset.mem_range.mp ha_r
        have hnM : a + L ∈ Finset.range M := Finset.mem_range.mpr (by dsimp [M]; omega)
        by_cases hhigh : B ≤ ((a + L).descFactorial L).factorization p
        · rw [factorization_descFactorial_eq_sum (by omega) p] at hhigh
          have hex : ∃ i ∈ Finset.range L, r ≤ (a + L - i).factorization p := by
            by_contra! hall
            have hsum_lt : ∑ i ∈ Finset.range L, (a + L - i).factorization p <
                ∑ _i ∈ Finset.range L, r :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hL.ne') fun i hi => hall i hi
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
            dsimp [B] at hhigh
            omega
          obtain ⟨i, hiL, hir⟩ := hex
          have hi_lt : i < L := Finset.mem_range.mp hiL
          have hdvd : p ^ r ∣ a + L - i :=
            (hp.pow_dvd_iff_le_factorization (by omega)).mpr hir
          obtain ⟨c, hc⟩ := hdvd
          have hsum_eq : a + L = i + p ^ r * c := by omega
          have hmod : (a + L) % p ^ r = i % p ^ r := by
            rw [hsum_eq, Nat.add_mul_mod_self_left]
          exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, hiL, Finset.mem_filter.mpr ⟨hnM, hmod⟩⟩)
        · have hfew : maxDigitCount p D (a + L) < B :=
            (maxDigitCount_le_centralBinom hp).trans_lt (by omega)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnM, hfew⟩)
      · intro a _ b _ hab
        dsimp only at hab
        omega
    exact hinj.trans (Finset.card_union_le _ _)
  have hHigh_card : 4 * K * HighVal.card ≤ N + L + 4 * K * L := by
    have h1 : HighVal.card ≤ L * (M / p ^ r + 1) := by
      calc HighVal.card
          ≤ ∑ i ∈ Finset.range L,
              ((Finset.range M).filter (fun n => n % p ^ r = i % p ^ r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.range L, (M / p ^ r + 1) :=
            Finset.sum_le_sum fun i _ => mod_hit_bound M (p ^ r) (i % p ^ r)
        _ = L * (M / p ^ r + 1) := by simp
    have h2 : M / p ^ r ≤ M / (4 * K * L) :=
      Nat.div_le_div_left hpr_gt.le (by positivity)
    have h3 : (4 * K * L) * (M / (4 * K * L)) ≤ M := Nat.mul_div_le M (4 * K * L)
    calc 4 * K * HighVal.card
        ≤ 4 * K * (L * (M / (4 * K * L) + 1)) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left L (Nat.add_le_add_right h2 1)))
      _ = (4 * K * L) * (M / (4 * K * L)) + 4 * K * L := by ring
      _ ≤ M + 4 * K * L := Nat.add_le_add_right h3 _
      _ = N + L + 4 * K * L := rfl
  have hFew_card : FewCarries.card ≤ (M / Q + 1) * FB.card := by
    have hinj : FewCarries.card ≤ (Finset.range (M / Q + 1) ×ˢ FB).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n / Q, n % Q)) ?_ ?_
      · intro n hn
        dsimp only
        obtain ⟨hn_r, hn_c⟩ := Finset.mem_filter.mp hn
        have hnM : n < M := Finset.mem_range.mp hn_r
        have hmod_lt : n % Q < Q := Nat.mod_lt n hQ_pos
        have heq : n % Q + Q * (n / Q) = n := by
          rw [add_comm]
          exact Nat.div_add_mod n Q
        have hmod_c : maxDigitCount p D (n % Q) < B := by
          have hp_per := maxDigitCount_periodic hp.pos (D := D) (q := n / Q) hmod_lt
          change maxDigitCount p D (n % Q + Q * (n / Q)) = _ at hp_per
          rw [heq] at hp_per
          rwa [← hp_per]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnM.le)),
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, hmod_c⟩⟩
      · intro a _ b _ hpair
        have h1 := Prod.mk.inj hpair
        have ea := (Nat.div_add_mod a Q).symm
        have eb := (Nat.div_add_mod b Q).symm
        rw [h1.1, h1.2] at ea
        exact ea.trans eb.symm
    simpa using hinj
  have hFew_scaled : 4 * K * FewCarries.card ≤ N + L + Q := by
    have hmul1 : 4 * K * FewCarries.card ≤ (M / Q + 1) * (4 * K * FB.card) := by
      calc 4 * K * FewCarries.card
          ≤ 4 * K * ((M / Q + 1) * FB.card) := Nat.mul_le_mul_left _ hFew_card
        _ = (M / Q + 1) * (4 * K * FB.card) := by ring
    have hmul2 : (M / Q + 1) * (4 * K * FB.card) ≤ (M / Q + 1) * Q :=
      Nat.mul_le_mul_left _ hFB_bound
    have hdivQ : (M / Q) * Q ≤ M := Nat.div_mul_le_self M Q
    calc 4 * K * FewCarries.card
        ≤ (M / Q + 1) * Q := hmul1.trans hmul2
      _ = (M / Q) * Q + Q := by ring
      _ ≤ M + Q := Nat.add_le_add_right hdivQ Q
      _ = N + L + Q := rfl
  have hmul_sum : 4 * (K * Bad.card) ≤ 4 * K * HighVal.card + 4 * K * FewCarries.card := by
    calc 4 * (K * Bad.card)
        = (4 * K) * Bad.card := by ring
      _ ≤ (4 * K) * (HighVal.card + FewCarries.card) := Nat.mul_le_mul_left (4 * K) hBad_le
      _ = 4 * K * HighVal.card + 4 * K * FewCarries.card := by ring
  have htotal4 : 4 * (K * Bad.card) ≤ 4 * N := by
    linarith [hmul_sum, hHigh_card, hFew_scaled, hN]
  exact Nat.le_of_mul_le_mul_left htotal4 (by decide : 0 < 4)

private theorem fixed_run_rare : ∀ L d : ℕ, 0 < d → ∃ M : ℕ, ∀ N ≥ M,
    d * ((Finset.range N).filter (fun a => ∃ i ∈ Finset.range L, ∃ p : ℕ, p.Prime ∧ p ≤ 2*L ∧
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p)).card < N := by
  classical
  intro L d hd
  let t := (Finset.range L) ×ˢ ((Finset.range (2*L+1)).filter Nat.Prime)
  let K := 2 * (t.card+1) * d
  have hK : 0 < K := by dsimp [K]; positivity
  let bad (s : ℕ × ℕ) (N : ℕ) := (Finset.range N).filter (fun a =>
    (a+s.1+1).centralBinom.factorization s.2 < (a+s.1+1).factorization s.2)
  have rare (s : ℕ × ℕ) (hs : s ∈ t) : ∃ M, ∀ N ≥ M, K * (bad s N).card ≤ N := by
    have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hs).2).2
    obtain ⟨M, hb⟩ := single_prime_window_scarce hp (L := s.1 + 1) (by omega) K hK
    refine ⟨M, fun N hN => (Nat.mul_le_mul_left K (Finset.card_le_card ?_)).trans (hb N hN)⟩
    intro a ha
    obtain ⟨hN',h⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨hN', ?_⟩
    have hdvd : a+s.1+1 ∣ (a+s.1+1).descFactorial (s.1+1) := by
      rw [Nat.succ_descFactorial_succ]
      exact dvd_mul_right _ _
    have hf := (Nat.factorization_le_iff_dvd (by omega : a+s.1+1 ≠ 0)
      (Nat.descFactorial_pos.mpr (by omega : s.1+1 ≤ a+s.1+1)).ne').mpr hdvd s.2
    simpa only [← Nat.add_assoc] using lt_of_lt_of_le h hf
  let bound (s : ℕ × ℕ) := if h : s ∈ t then (rare s h).choose else 0
  refine ⟨max 1 (t.sup bound), fun N hN => ?_⟩
  let allbad := (Finset.range N).filter (fun a => ∃ i ∈ Finset.range L, ∃ p : ℕ, p.Prime ∧ p ≤ 2*L ∧
    (a+i+1).centralBinom.factorization p < (a+i+1).factorization p)
  have cover : allbad ⊆ t.biUnion (fun s => bad s N) := by
    intro a ha
    obtain ⟨han,i,hi,p,hp,hpl,hf⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨(i,p),Finset.mem_product.mpr ⟨hi,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hp⟩⟩,Finset.mem_filter.mpr ⟨han,hf⟩⟩
  have sumle : ∑ s ∈ t, K * (bad s N).card ≤ ∑ _s ∈ t, N := by
    apply Finset.sum_le_sum
    intro s hs
    have hM := (Finset.le_sup (f := bound) hs).trans ((le_max_right 1 _).trans hN)
    simp only [bound, dif_pos hs] at hM
    exact (rare s hs).choose_spec N hM
  have total : K * allbad.card ≤ t.card*N := calc
    _ ≤ K * (t.biUnion (fun s => bad s N)).card := Nat.mul_le_mul_left _ (Finset.card_le_card cover)
    _ ≤ K * ∑ s ∈ t, (bad s N).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ s ∈ t, K * (bad s N).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _s ∈ t, N := sumle
    _ = t.card*N := by simp
  have hscaled : (t.card+1) * (2 * (d * allbad.card)) ≤ (t.card+1)*N := calc
    _ = K*allbad.card := by dsimp [K]; ring
    _ ≤ t.card*N := total
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hhalf := Nat.le_of_mul_le_mul_left hscaled (by omega : 0 < t.card+1)
  have hnpos := (le_max_left 1 (t.sup bound)).trans hN
  change d * allbad.card < N
  omega

private theorem window_factorization (a L p : ℕ) :
    ((a+L).descFactorial L).factorization p = ∑ i ∈ range L, (a+i+1).factorization p := by
  induction L with
  | zero => simp
  | succ L ih =>
    change ((a+L+1).descFactorial (L+1)).factorization p = _
    rw [Nat.succ_descFactorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (show L ≤ a+L by omega)).ne', Finsupp.add_apply, ih,
      sum_range_succ, add_comm]

/-- Exact transfer with an arbitrary exponent requirement at each endpoint. -/
def H1 : Prop := ∀ (a L p : ℕ) (e : ℕ → ℕ), p.Prime → 2*L < p →
    ((∀ i ∈ range L, e i * (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p) ↔
      (∑ i ∈ range L, (e i + 1) * (a+i+1).factorization p) ≤ a.centralBinom.factorization p)

/-- Positive upper density for the large-prime square test at one anchor. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((range N).filter (fun a => ∀ p : ℕ, p.Prime → 2*(k+2) < p →
        2 * ((a+(k+2)).descFactorial (k+2)).factorization p ≤ a.centralBinom.factorization p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3.H3 := by
  intro transfer many _ _ k hk seed
  obtain ⟨d, hd, hm⟩ := many k hk seed
  refine ⟨2*d, by omega, fun M => ?_⟩
  let L := k+2
  obtain ⟨M₀, hr⟩ := fixed_run_rare L (2*d) (by omega)
  obtain ⟨N, hN, hn⟩ := hm (max M M₀)
  let S := (range N).filter (fun a => ∀ p : ℕ, p.Prime → 2*L < p →
    2 * ((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p)
  let B := (range N).filter (fun a => ∃ i ∈ range L, ∃ p : ℕ, p.Prime ∧ p ≤ 2*L ∧
    (a+i+1).centralBinom.factorization p < (a+i+1).factorization p)
  let G := (range N).filter (fun a => ∀ i ∈ range L, a+i+1 ∣ (a+i+1).centralBinom)
  have small : (2*d)*B.card < N := hr N ((le_max_right M M₀).trans hN)
  have cover : S ⊆ G ∪ B := by
    intro a ha
    obtain ⟨haN, hlarge⟩ := mem_filter.mp ha
    by_cases hb : a ∈ B
    · exact mem_union_right _ hb
    · apply mem_union_left
      simp only [G, mem_filter]
      refine ⟨haN, ?_⟩
      intro i hi
      apply (Nat.factorization_prime_le_iff_dvd (by omega : a+i+1 ≠ 0)
        (Nat.centralBinom_ne_zero _)).mp
      intro p hp
      by_cases hc : 2*L < p
      · have weighted : (∑ j ∈ range L, ((fun _ : ℕ => 1) j + 1) * (a+j+1).factorization p)
            ≤ a.centralBinom.factorization p := by
          rw [← Finset.mul_sum, ← window_factorization]
          exact hlarge p hp hc
        simpa only [one_mul] using ((transfer a L p (fun _ => 1) hp hc).mpr weighted) i hi
      · by_contra! hfail
        exact hb (mem_filter.mpr ⟨haN,i,hi,p,hp,by omega,hfail⟩)
  have hcard : S.card ≤ G.card+B.card :=
    (card_le_card cover).trans (card_union_le _ _)
  change N ≤ d*S.card at hn
  have counted := hn.trans (Nat.mul_le_mul_left d hcard)
  rw [Nat.mul_add] at counted
  refine ⟨N, (le_max_left M M₀).trans hN, ?_⟩
  change N ≤ 2*d*G.card
  rw [mul_assoc] at small ⊢
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1

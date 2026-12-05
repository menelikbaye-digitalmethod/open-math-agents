import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2.R2.H2
-- Credit: @deetilya

/-!
# Factorial-Buffer Small-Prime Elimination, Medium-Prime Bound, and Large-Prime Carry Sieve (`R1`)

We reduce `OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R2.H2` by proving
unconditionally along the factorial-buffer progression `n = B! ^ (k + 1) * (t + 1) - 1`
(with `B = 2 * k + 2`):

1. **Factorial-buffer small-prime elimination (`small_prime_eliminated`, `buffer_prime_eliminated`)**:
   - Every prime `p ≤ k + 1` satisfies `p ^ (k + 1) ∣ n + 1`, forcing
     `(n - i).factorization p = (i + 1).factorization p < k + 1 ≤ n.centralBinom.factorization p`.
   - Every buffer prime `k + 1 < p ≤ B` satisfies `p ∣ n + 1`, hence `¬ p ∣ n - i` for all `i ≤ k`.
   - Moreover `(k + 1).factorial ∣ n + 1` holds unconditionally.
2. **Kummer carry reduction (`carry_count`, `upper_le`, `carry_divides`)**:
   base-`p` carries `p ^ j ≤ 2 * (n % p ^ j)` lower-bound `n.centralBinom.factorization p`.
3. **Medium-prime (`B < p ≤ Q`) elimination (`medium_prime_bound`)**:
   for `Q ^ (2 * d + 1) ≤ T`, at most `160 * (k + 1) * (5 / 6 : ℝ) ^ d * T` indices `t < T`
   fail `n.centralBinom.factorization p ≥ (n.descFactorial (k + 1)).factorization p` at any
   prime `p ∈ Ioc B Q`.
4. **Large-prime square sieve (`square_sieve`)**:
   outside at most `(k + 1) * (T / Q + Nat.sqrt (M * T) + 1)` indices `t < T`, every prime
   `p > Q` satisfies `(n - i).factorization p ≤ 1` for all `i ≤ k`.

This leaves two clean density subgoals (`H1` and `H2`) for the remaining primes `p > Q`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

/-- Positive upper density of simultaneous `T^(1/s)`-smooth shifted windows on the factorial-buffer progression. -/
def H1 : Prop :=
  ∀ k s : ℕ, 2 ≤ s →
    let B := 2 * k + 2
    let M := B.factorial ^ (k + 1)
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ T ≥ L,
      c * (T : ℝ) ≤ (((Finset.Ico (T / 2) T).filter fun t =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ s ≤ T).card : ℝ)

/-- Conditional large-prime carry-failure density bound on smooth windows: for each `k` there exists
`s ≥ 2` such that for every cutoff exponent `r ≥ 1`, at most half of the `T^(1/s)`-smooth windows
have a prime `p` with `T < p^r` and `p^s ≤ T` dividing some `n - i` without a base-`p` carry in `n + n`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let B := 2 * k + 2
    let M := B.factorial ^ (k + 1)
    ∃ s : ℕ, 2 ≤ s ∧ ∀ r : ℕ, 0 < r → ∃ L : ℕ, ∀ T ≥ L,
      let n := fun t : ℕ => M * (t + 1) - 1
      let S := (Finset.Ico (T / 2) T).filter fun t =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ^ s ≤ T
      2 * (S.filter fun t => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ T < p ^ r ∧ p ^ s ≤ T ∧
        p ∣ n t - i ∧
        ∀ j ∈ Finset.Icc 1 (Nat.log p (2 * n t)), 2 * (n t % p ^ j) < p ^ j).card ≤ S.card

section Helpers

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

private lemma descFactorial_factorization_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, sum_range_succ, ← ih (by omega),
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma factorization_sub_le_descFactorial {k n i p : ℕ} (hkn : k < n) (hik : i ≤ k) :
    (n - i).factorization p ≤ (n.descFactorial (k + 1)).factorization p := by
  rw [descFactorial_factorization_eq_sum (by omega)]
  exact single_le_sum (f := fun j => (n - j).factorization p)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show i < k + 1 by omega))

private lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

private lemma small_prime_eliminated {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p ≤ n.centralBinom.factorization p := by
  rw [valuation_sub_eq_of_pow_dvd hp hik hkn hdvd]
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hcb_dvd : p ^ (k + 1) ∣ n.centralBinom := hdvd.trans (Nat.succ_dvd_centralBinom n)
  have hcb_le : k + 1 ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp hcb_dvd
  omega

private lemma buffer_prime_eliminated {p k n i : ℕ}
    (hkn : k < n) (hpk : k + 1 < p) (hik : i ≤ k) (hdvd : p ∣ n + 1) :
    (n - i).factorization p = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd fun hni => ?_
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hpi : p ∣ i + 1 := (Nat.dvd_add_iff_right hni).mpr (hsum ▸ hdvd)
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hpi
  omega

private lemma carry_count {p n : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) :
    s.card ≤ n.centralBinom.factorization p := by
  have hlog : Nat.log p (2 * n) < max (Nat.log p (2 * n)) (s.sup id) + 1 :=
    Nat.lt_succ_of_le (le_max_left _ _)
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) hlog]
  apply card_le_card
  intro j hj
  obtain ⟨h1, h2⟩ := hs j hj
  have h3 : j ≤ s.sup id := le_sup (f := id) hj
  rw [mem_filter, mem_Ico]
  refine ⟨⟨h1, by omega⟩, ?_⟩
  have h4 : 2 * n - n = n := by omega
  rw [h4]
  omega

private lemma carry_divides {p n j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    1 ≤ n.centralBinom.factorization p := by
  simpa using carry_count hp {j} (by simp [hj1, hcarry])

private lemma upper_le {p i v m n L : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hi : i < p)
    (hn : n = i + p ^ v * m) :
    ((range L).filter (fun j => p < 2 * (m / p ^ j % p))).card ≤
      n.centralBinom.factorization p := by
  let u := (range L).filter (fun j => p < 2 * (m / p ^ j % p))
  have himg : (u.image (fun j => v + j + 1)).card = u.card :=
    card_image_of_injective _ (fun a b h => by omega)
  rw [← himg]
  apply carry_count hp
  intro l hl
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
  have hd := (mem_filter.mp hj).2
  refine ⟨by omega, ?_⟩
  have hiv : i < p ^ v := hi.trans_le (Nat.le_self_pow (by omega) p)
  have e : n % p ^ (v + j + 1) = i + p ^ v * (m % p ^ (j + 1)) := by
    rw [show v + j + 1 = v + (j + 1) by omega, pow_add, Nat.mod_mul, hn, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hiv, Nat.add_mul_div_left _ _ (pow_pos hp.pos v), Nat.div_eq_of_lt hiv,
      Nat.zero_add]
  rw [e, Nat.mod_pow_succ]
  calc p ^ (v + j + 1) = p ^ v * p ^ j * p := by rw [pow_succ, pow_add]
    _ ≤ p ^ v * p ^ j * (2 * (m / p ^ j % p)) := Nat.mul_le_mul_left _ hd.le
    _ = 2 * (p ^ v * (p ^ j * (m / p ^ j % p))) := by ring
    _ ≤ 2 * (i + p ^ v * (m % p ^ j + p ^ j * (m / p ^ j % p))) :=
        Nat.mul_le_mul_left 2
          ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _))

private lemma congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

private lemma sparse_card (p h L s : ℕ) (hp : p = 2 * h + 1) :
    (univ.filter (fun f : Fin L → Fin p =>
      (univ.filter (fun j => p < 2 * (f j).val)).card ≤ s)).card * 2 ^ (L - s) ≤
      (3 * h + 2) ^ L := by
  let sp := univ.filter (fun f : Fin L → Fin p =>
    (univ.filter (fun j => p < 2 * (f j).val)).card ≤ s)
  let w : Fin p → ℕ := fun x => if p < 2 * x.val then 1 else 2
  have hsum : ∑ x, w x = 3 * h + 2 := by
    change ∑ x : Fin p, (fun y : ℕ => if p < 2 * y then 1 else 2) x.val = 3 * h + 2
    rw [Fin.sum_univ_eq_sum_range (fun y : ℕ => if p < 2 * y then 1 else 2), sum_ite,
      sum_const, sum_const]
    have h1 : (range p).filter (fun y => p < 2 * y) = Ico (h + 1) p := by
      ext y
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    have h2 : (range p).filter (fun y => ¬ p < 2 * y) = range (h + 1) := by
      ext y
      simp only [mem_filter, mem_range]
      omega
    rw [h1, h2, Nat.card_Ico, card_range, smul_eq_mul, smul_eq_mul]
    omega
  have hpow : ∑ f : Fin L → Fin p, ∏ j, w (f j) = (3 * h + 2) ^ L := by
    rw [← hsum, Fintype.sum_pow]
  have hlow : ∀ f ∈ sp, 2 ^ (L - s) ≤ ∏ j, w (f j) := by
    intro f hf
    have hc := (mem_filter.mp hf).2
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
      (fun j => p < 2 * (f j).val)
    rw [card_univ, Fintype.card_fin] at hsplit
    simp only [w]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc sp.card * 2 ^ (L - s)
      = ∑ _f ∈ sp, 2 ^ (L - s) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ f ∈ sp, ∏ j, w (f j) := sum_le_sum hlow
    _ ≤ ∑ f : Fin L → Fin p, ∏ j, w (f j) := sum_le_sum_of_subset (subset_univ _)
    _ = (3 * h + 2) ^ L := hpow

private lemma fewSet_card (M T p i v L : ℕ) (hp : 0 < p) (hcop : p.Coprime M) (hi : i + 1 < M) :
    ((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
      ((range L).filter (fun j => p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card ≤
      (T / p ^ (v + L) + 1) *
        (univ.filter (fun f : Fin L → Fin p =>
          (univ.filter (fun j => p < 2 * (f j).val)).card ≤ v - 1)).card := by
  let fset := (range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
    ((range L).filter (fun j => p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)
  let sset := univ.filter (fun f : Fin L → Fin p =>
    (univ.filter (fun j => p < 2 * (f j).val)).card ≤ v - 1)
  have digits : ∀ a b K : ℕ, (∀ j < K, a / p ^ j % p = b / p ^ j % p) →
      a % p ^ K = b % p ^ K := by
    intro a b K
    induction K with
    | zero => intro _; simp [Nat.mod_one]
    | succ k ih =>
      intro h
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (fun j hj => h j (by omega)), h k (by omega)]
  let g : ℕ → ℕ × (Fin L → Fin p) := fun t =>
    (t / p ^ (v + L),
      fun j => ⟨(M * (t + 1) - 1 - i) / p ^ v / p ^ (j : ℕ) % p, Nat.mod_lt _ hp⟩)
  have hmaps : ∀ t ∈ fset, g t ∈ range (T / p ^ (v + L) + 1) ×ˢ sset := by
    intro t ht
    simp only [fset, mem_filter, mem_range] at ht
    obtain ⟨htT, _, hcard⟩ := ht
    rw [mem_product, mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right htT.le), ?_⟩
    simp only [g, sset, mem_filter, mem_univ, true_and]
    refine le_trans ?_ hcard
    refine card_le_card_of_injOn (fun j : Fin L => (j : ℕ)) ?_ Fin.val_injective.injOn
    intro j hj
    rw [mem_coe, mem_filter] at hj
    rw [mem_coe, mem_filter, mem_range]
    exact ⟨j.isLt, hj.2⟩
  have hinj : Set.InjOn g fset := by
    intro a ha b hb hab
    rw [mem_coe] at ha hb
    simp only [fset, mem_filter] at ha hb
    simp only [g, Prod.mk.injEq] at hab
    obtain ⟨hq, hf⟩ := hab
    have hm : (M * (a + 1) - 1 - i) / p ^ v % p ^ L
        = (M * (b + 1) - 1 - i) / p ^ v % p ^ L := by
      apply digits
      intro j hj
      exact congrArg Fin.val (congrFun hf ⟨j, hj⟩)
    have hN : (M * (a + 1) - 1 - i) % p ^ (v + L)
        = (M * (b + 1) - 1 - i) % p ^ (v + L) := by
      obtain ⟨x, hx⟩ := ha.2.1
      obtain ⟨y, hy⟩ := hb.2.1
      have hpv : 0 < p ^ v := pow_pos hp _
      rw [hx, hy, Nat.mul_div_cancel_left _ hpv, Nat.mul_div_cancel_left _ hpv] at hm
      rw [hx, hy, pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hm]
    have key : ∀ t, M * (t + 1) - 1 - i = M * t + (M - 1 - i) := by
      intro t
      rw [Nat.mul_succ]
      omega
    rw [key a, key b] at hN
    have h1 : M * a ≡ M * b [MOD p ^ (v + L)] := Nat.ModEq.add_right_cancel' _ hN
    have h2 : a % p ^ (v + L) = b % p ^ (v + L) :=
      Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (v + L)) h1
    calc a = p ^ (v + L) * (a / p ^ (v + L)) + a % p ^ (v + L) := (Nat.div_add_mod _ _).symm
      _ = p ^ (v + L) * (b / p ^ (v + L)) + b % p ^ (v + L) := by rw [hq, h2]
      _ = b := Nat.div_add_mod _ _
  have hle := card_le_card_of_injOn g hmaps hinj
  rwa [card_product, card_range] at hle

private lemma deepSet_card (M T p i s : ℕ) (hcop : p.Coprime M) (hi : i + 1 < M) :
    ((range T).filter (fun t => p ^ s ∣ M * (t + 1) - 1 - i)).card ≤ T / p ^ s + 1 := by
  refine le_trans (card_le_card ?_)
    (congruence_count M T (p ^ s) (i + 1) (hcop.pow_left s))
  intro t ht
  obtain ⟨htT, hdvd⟩ := mem_filter.mp ht
  have hle : i + 1 ≤ M * (t + 1) := by
    have := Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega)
    omega
  have e : M * (t + 1) - 1 - i = M * (t + 1) - (i + 1) := by omega
  rw [e] at hdvd
  have h := ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
  exact mem_filter.mpr ⟨htT, by convert h⟩

private lemma ceil_bound (T q : ℕ) (hq : 0 < q) (hle : q ≤ T) :
    ((T / q + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / q := Nat.cast_div_le
  have h2 : (1 : ℝ) ≤ (T : ℝ) / q := by
    rw [le_div_iff₀ hqr, one_mul]
    exact_mod_cast hle
  have e : 2 * (T : ℝ) / q = (T : ℝ) / q + (T : ℝ) / q := by ring
  rw [e]
  push_cast
  linarith

private lemma pair_bound (M T p i : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hcop : p.Coprime M)
    (hi : i + 1 < M) (r : ℕ) (hr : 2 ≤ r) (hrT : p ^ r ≤ T) :
    (∑ v ∈ Icc 1 (r / 2),
      (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
        ((range (r - v)).filter (fun j =>
          p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ))
        + (((range T).filter (fun t => p ^ (r / 2 + 1) ∣ M * (t + 1) - 1 - i)).card : ℝ)
      ≤ 15 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h3r : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hh1 : 1 ≤ h := by omega
  set x : ℝ := 12 / (5 * p) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx8 : x ≤ 4 / 5 := by
    rw [hx, div_le_iff₀ (by positivity)]
    linarith
  have each : ∀ v ∈ Icc 1 (r / 2),
      (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
        ((range (r - v)).filter (fun j =>
          p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ) ≤
        (T : ℝ) * (5 / 6 : ℝ) ^ r * x ^ v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_Icc.mp hv
    obtain ⟨L, hL⟩ : ∃ L, r = v + L := ⟨r - v, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hrv : r - v = L := by omega
    have hvw : v - 1 = w := by omega
    have hsL : w ≤ L := by omega
    rw [hrv]
    have c1 := fewSet_card M T p i v L hp.pos hcop hi
    rw [← hL, hvw] at c1
    let sp := univ.filter (fun f : Fin L → Fin p =>
      (univ.filter (fun j => p < 2 * (f j).val)).card ≤ w)
    have c2 : (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
        ((range L).filter (fun j =>
          p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ)
        ≤ ((T / p ^ r + 1 : ℕ) : ℝ) * (sp.card : ℝ) := by
      rw [hvw]
      exact_mod_cast c1
    have c3 := ceil_bound T (p ^ r) (pow_pos hp.pos r) hrT
    have c4 : (sp.card : ℝ) * 2 ^ (L - w) ≤ (3 * (h : ℝ) + 2) ^ L := by
      exact_mod_cast sparse_card p h L w hh
    have c5 : (3 * (h : ℝ) + 2) ^ L ≤ (2 * ((5 / 6 : ℝ) * p)) ^ L := by
      apply pow_le_pow_left₀ (by positivity)
      have e : (p : ℝ) = 2 * h + 1 := by exact_mod_cast hh
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh1
      rw [e]
      linarith
    have c6 : (sp.card : ℝ) ≤ 2 ^ w * ((5 / 6 : ℝ) * p) ^ L := by
      have e : (2 * ((5 / 6 : ℝ) * p)) ^ L = (2 ^ w * ((5 / 6 : ℝ) * p) ^ L) * 2 ^ (L - w) := by
        have e2 : (2 : ℝ) ^ L = 2 ^ w * 2 ^ (L - w) := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_pow, e2]
        ring
      exact le_of_mul_le_mul_right ((c4.trans c5).trans_eq e) (by positivity)
    refine c2.trans ((mul_le_mul c3 c6 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
    have hp0 : (p : ℝ) ≠ 0 := hpr.ne'
    rw [hx, hL, hw]
    push_cast
    rw [show (12 : ℝ) / (5 * p) = 2 / ((5 / 6) * p) by field_simp; ring]
    simp only [pow_add, mul_pow, div_pow, pow_one]
    field_simp
  have small : (∑ v ∈ Icc 1 (r / 2),
      (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
        ((range (r - v)).filter (fun j =>
          p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ))
      ≤ 12 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by
    have geo : ∑ v ∈ Icc 1 (r / 2), x ^ v ≤ 12 / p := by
      have e : Icc 1 (r / 2) = Ico 1 (r / 2 + 1) := by
        ext v
        simp only [mem_Icc, mem_Ico]
        omega
      rw [e]
      refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
      rw [pow_one, div_le_iff₀ (by linarith)]
      have e2 : (12 : ℝ) / p = 5 * x := by
        rw [hx]
        field_simp
      rw [e2]
      nlinarith
    calc (∑ v ∈ Icc 1 (r / 2),
          (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
            ((range (r - v)).filter (fun j =>
              p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ))
        ≤ ∑ v ∈ Icc 1 (r / 2), (T : ℝ) * (5 / 6 : ℝ) ^ r * x ^ v := sum_le_sum each
      _ = (T : ℝ) * (5 / 6 : ℝ) ^ r * ∑ v ∈ Icc 1 (r / 2), x ^ v := by rw [mul_sum]
      _ ≤ (T : ℝ) * (5 / 6 : ℝ) ^ r * (12 / p) := mul_le_mul_of_nonneg_left geo (by positivity)
      _ = 12 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by ring
  have deep : (((range T).filter (fun t => p ^ (r / 2 + 1) ∣ M * (t + 1) - 1 - i)).card : ℝ)
      ≤ 3 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by
    have hs : r / 2 + 1 ≤ r := by omega
    have c1 := deepSet_card M T p i (r / 2 + 1) hcop hi
    have c2 : (((range T).filter (fun t => p ^ (r / 2 + 1) ∣ M * (t + 1) - 1 - i)).card : ℝ)
        ≤ ((T / p ^ (r / 2 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast c1
    have c3 := ceil_bound T (p ^ (r / 2 + 1)) (pow_pos hp.pos _)
      ((Nat.pow_le_pow_right hp.pos hs).trans hrT)
    have key : (1 : ℝ) ≤ 6 / 5 * (5 / 6 : ℝ) ^ r * (p : ℝ) ^ (r / 2) := by
      have e : (5 / 6 : ℝ) ^ r = ((5 / 6 : ℝ) ^ 2) ^ (r / 2) * (5 / 6 : ℝ) ^ (r % 2) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      have low : (5 / 6 : ℝ) ≤ (5 / 6 : ℝ) ^ (r % 2) := by
        have : r % 2 ≤ 1 := by omega
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num) this
      have base : (1 : ℝ) ≤ ((5 / 6 : ℝ) ^ 2 * p) ^ (r / 2) := by
        apply one_le_pow₀
        nlinarith
      calc (1 : ℝ) ≤ ((5 / 6 : ℝ) ^ 2 * p) ^ (r / 2) := base
        _ = 6 / 5 * (((5 / 6 : ℝ) ^ 2) ^ (r / 2) * (5 / 6)) * (p : ℝ) ^ (r / 2) := by
            rw [mul_pow]
            ring
        _ ≤ 6 / 5 * (5 / 6 : ℝ) ^ r * (p : ℝ) ^ (r / 2) := by
            rw [e]
            gcongr
    refine c2.trans (c3.trans ?_)
    push_cast
    rw [div_le_div_iff₀ (by positivity) hpr, pow_succ]
    have hc : (0 : ℝ) ≤ (5 / 6 : ℝ) ^ r := by positivity
    have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 2 * T * p by positivity)
    have hnn : (0 : ℝ) ≤ (T : ℝ) * p * ((5 / 6 : ℝ) ^ r * (p : ℝ) ^ (r / 2)) := by positivity
    nlinarith
  have e : 15 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p
      = 12 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p + 3 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by ring
  rw [e]
  exact add_le_add small deep

private lemma block_sum (a : ℕ) (ha : 1 ≤ a) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p = a) : ∑ p ∈ s, (1 : ℝ) / p ≤ 4 / a := by
  have hlow : ∀ p ∈ s, 2 ^ a ≤ p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    rw [← h2]
    exact Nat.pow_log_le_self 2 h1.ne_zero
  have hsub : s ⊆ (range (2 ^ (a + 1) + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    have : p < 2 ^ (a + 1) := by
      rw [← h2]
      exact Nat.lt_pow_succ_log_self (by omega) p
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h1⟩
  have hprod : ∏ p ∈ s, p ≤ 4 ^ (2 ^ (a + 1)) := by
    refine le_trans ?_ (primorial_le_four_pow (2 ^ (a + 1)))
    unfold primorial
    exact prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
  have hcard : a * s.card ≤ 2 ^ (a + 2) := by
    have h1 : (2 ^ a) ^ s.card ≤ ∏ p ∈ s, p := pow_card_le_prod s (fun p => p) (2 ^ a) hlow
    have h2 : (2 : ℕ) ^ (a * s.card) ≤ 2 ^ (2 ^ (a + 2)) := by
      rw [pow_mul]
      refine h1.trans (hprod.trans_eq ?_)
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      ring
    exact (Nat.pow_le_pow_iff_right (by omega)).mp h2
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hsum : ∑ p ∈ s, (1 : ℝ) / p ≤ (s.card : ℝ) * (1 / 2 ^ a) := by
    have : ∀ p ∈ s, (1 : ℝ) / p ≤ 1 / 2 ^ a := by
      intro p hp
      apply one_div_le_one_div_of_le h2a
      exact_mod_cast hlow p hp
    refine (sum_le_sum this).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  refine hsum.trans ?_
  have hc : (a : ℝ) * s.card ≤ 4 * 2 ^ a := by
    have : (a : ℝ) * s.card ≤ 2 ^ (a + 2) := by exact_mod_cast hcard
    refine this.trans_eq ?_
    rw [pow_add]
    ring
  rw [mul_one_div, div_le_div_iff₀ h2a har]
  linarith

private lemma telescope (J A R : ℕ) (hR : (5 / 6 : ℝ) ^ R ≤ 1 / 100) (hJ : R * A ≤ J) :
    ∑ a ∈ Icc 1 A, (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)
      ≤ 100 / 99 * (5 / 6 : ℝ) ^ ((J : ℝ) / (A + 1)) := by
  have c0 : (0 : ℝ) < 5 / 6 := by norm_num
  have main_ind : ∀ B, B ≤ A → ∑ a ∈ Icc 1 B, (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)
      ≤ 100 / 99 * (5 / 6 : ℝ) ^ ((J : ℝ) / (B + 1)) := by
    intro B
    induction B with
    | zero =>
        intro _
        rw [Icc_eq_empty (by omega), sum_empty]
        positivity
    | succ B ih =>
        intro hB
        rw [sum_Icc_succ_top (by omega)]
        have prev := ih (by omega)
        set a : ℕ := B + 1 with ha
        have hBa : (B : ℝ) + 1 = a := by
          rw [ha]
          push_cast
          ring
        rw [hBa] at prev
        have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
        have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by linarith
        set F : ℝ := (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) + 1)) with hF
        set G : ℝ := (5 / 6 : ℝ) ^ ((J : ℝ) / (a : ℝ)) with hG
        have hFpos : 0 < F := Real.rpow_pos_of_pos c0 _
        set t : ℝ := 1 / ((a : ℝ) + 1) with ht
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by
          rw [ht, div_le_one ha1]
          linarith
        have split : G = F * (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1))) := by
          rw [hF, hG, ← Real.rpow_add c0]
          congr 1
          field_simp
        have hJa : (R : ℝ) * a ≤ J := by
          have : R * a ≤ J := (Nat.mul_le_mul_left R hB).trans hJ
          exact_mod_cast this
        have step : (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1))) ≤ 1 - 99 / 100 * t := by
          have e1 : (R : ℝ) * t ≤ (J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1)) := by
            rw [ht, mul_one_div, div_le_div_iff₀ ha1 (mul_pos har ha1), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hJa ha1.le
          refine (Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e1).trans ?_
          rw [Real.rpow_natCast_mul c0.le]
          refine (Real.rpow_le_rpow (by positivity) hR ht0).trans ?_
          have b := rpow_one_add_le_one_add_mul_self (s := (-99 / 100 : ℝ)) (by norm_num) ht0 ht1
          have e2 : (1 : ℝ) + -99 / 100 = 1 / 100 := by norm_num
          rw [e2] at b
          linarith
        have hGF : G ≤ F * (1 - 99 / 100 * t) := by
          rw [split]
          exact mul_le_mul_of_nonneg_left step hFpos.le
        have term : F / ((a : ℝ) + 1) = F * t := by
          rw [ht, mul_one_div]
        have hcast : (a : ℝ) + 1 = ((B + 1 : ℕ) : ℝ) + 1 := by rw [ha]
        rw [term]
        nlinarith
  exact main_ind A le_rfl

private lemma prime_sum (T Q d : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ Q)
    (hQ : 0 < Q) (hT : Q ^ (2 * d + 1) ≤ T) (hd : 27 ≤ d) :
    ∑ p ∈ s, (5 / 6 : ℝ) ^ (Nat.log p T) / p ≤ 48 / 5 * (100 / 99) * (5 / 6 : ℝ) ^ d := by
  have c0 : (0 : ℝ) < 5 / 6 := by norm_num
  rcases s.eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [he, sum_empty]
    positivity
  set A := Nat.log 2 Q with hA
  set J := Nat.log 2 T with hJ
  have hT0 : T ≠ 0 := by
    have : 0 < Q ^ (2 * d + 1) := pow_pos hQ _
    omega
  have hA1 : 1 ≤ A := by
    obtain ⟨_, h2, h3⟩ := hs q hq
    exact Nat.le_log_of_pow_le (by omega) (by omega)
  have hAJ : (2 * d + 1) * A ≤ J := by
    apply Nat.le_log_of_pow_le (by omega)
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _).trans hT
  have maps : ∀ p ∈ s, Nat.log 2 p ∈ Icc 1 A := by
    intro p hp
    obtain ⟨_, h2, h3⟩ := hs p hp
    exact mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by omega) (by omega), Nat.log_mono_right h3⟩
  rw [← sum_fiberwise_of_maps_to maps]
  have block : ∀ a ∈ Icc 1 A,
      ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ (Nat.log p T) / p
        ≤ 48 / 5 * ((5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)) := by
    intro a ha
    obtain ⟨ha1, _⟩ := mem_Icc.mp ha
    set k := J / (a + 1) with hk
    have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have each : ∀ p ∈ s.filter (fun p => Nat.log 2 p = a),
        (5 / 6 : ℝ) ^ (Nat.log p T) / p ≤ (5 / 6 : ℝ) ^ k * (1 / p) := by
      intro p hp
      obtain ⟨hps, hlog⟩ := mem_filter.mp hp
      obtain ⟨hpp, h3, _⟩ := hs p hps
      have hlt : p < 2 ^ (a + 1) := by
        rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by omega) p
      have hk' : k ≤ Nat.log p T := by
        apply Nat.le_log_of_pow_le (by omega)
        refine (Nat.pow_le_pow_left hlt.le k).trans ?_
        rw [← pow_mul]
        refine (Nat.pow_le_pow_right (by omega) ?_).trans (Nat.pow_log_le_self 2 hT0)
        exact Nat.mul_div_le J (a + 1)
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      exact pow_le_pow_of_le_one c0.le (by norm_num) hk'
    have hsum := block_sum a ha1 (s.filter (fun p => Nat.log 2 p = a))
      (fun p hp => ⟨(hs p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
    have floor : (5 / 6 : ℝ) ^ k ≤ 6 / 5 * (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) := by
      have hlt : J < (a + 1) * (k + 1) := Nat.lt_mul_div_succ J (by omega)
      have ha1r : (0 : ℝ) < (a : ℝ) + 1 := by linarith
      have e : (J : ℝ) / (a + 1) ≤ (k : ℝ) + 1 := by
        rw [div_le_iff₀ ha1r, mul_comm]
        exact_mod_cast hlt.le
      have m := Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e
      rw [Real.rpow_add c0, Real.rpow_natCast, Real.rpow_one] at m
      linarith
    have h48 : (4 : ℝ) / a ≤ 8 / (a + 1) := by
      rw [div_le_div_iff₀ har (by linarith)]
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      linarith
    calc ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ (Nat.log p T) / p
        ≤ ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ k * (1 / p) := sum_le_sum each
      _ = (5 / 6 : ℝ) ^ k * ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (1 : ℝ) / p := by
          rw [mul_sum]
      _ ≤ (6 / 5 * (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1))) * (8 / (a + 1)) :=
          mul_le_mul floor (hsum.trans h48) (sum_nonneg (fun p _ => by positivity)) (by positivity)
      _ = 48 / 5 * ((5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)) := by ring
  refine (sum_le_sum block).trans ?_
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 48 / 5)
  have hR : (5 / 6 : ℝ) ^ (2 * d + 1) ≤ 1 / 100 := by
    refine (pow_le_pow_of_le_one c0.le (by norm_num) (show 55 ≤ 2 * d + 1 by omega)).trans ?_
    norm_num
  refine (telescope J A (2 * d + 1) hR hAJ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 100 / 99)
  have e : (d : ℝ) ≤ (J : ℝ) / (A + 1) := by
    have hA1r : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hA1r]
    have : d * (A + 1) ≤ J := by
      refine le_trans ?_ hAJ
      have : d ≤ d * A := Nat.le_mul_of_pos_right d (by omega)
      have e1 : d * (A + 1) = d * A + d := by ring
      have e2 : (2 * d + 1) * A = d * A + d * A + A := by ring
      omega
    exact_mod_cast this
  refine (Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e).trans_eq ?_
  rw [Real.rpow_natCast]

private lemma window_failure (n k p b : ℕ) (hn : k < n) (hp : k < p)
    (hfail : b < (n.descFactorial (k + 1)).factorization p) :
    ∃ i ∈ range (k + 1), b < (n - i).factorization p := by
  have hne : ∀ i ∈ range (k + 1), n - i ≠ 0 := by
    intro i hi
    have := mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hne] at hfail
  obtain ⟨i, hi, hpos⟩ : ∃ i ∈ range (k + 1), (n - i).factorization p ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by omega)
  have honly : ∀ j ∈ range (k + 1), j ≠ i → (n - j).factorization p = 0 := by
    intro j hj hji
    by_contra hj0
    have hdi : p ∣ n - i := Nat.dvd_of_factorization_pos hpos
    have hdj : p ∣ n - j := Nat.dvd_of_factorization_pos hj0
    have hik := mem_range.mp hi
    have hjk := mem_range.mp hj
    rcases lt_or_gt_of_ne hji with h | h
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdj hdi)
      omega
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdi hdj)
      omega
  rw [sum_eq_single_of_mem i hi honly] at hfail
  exact ⟨i, hi, hfail⟩

private lemma medium_prime_bound (k M B Q T d : ℕ) (hkM : k + 1 < M) (hB : 2 ≤ B) (hkB : k ≤ B)
    (hQ : 0 < Q) (hT : Q ^ (2 * d + 1) ≤ T) (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < T ∧ ∃ p ∈ Ioc B Q, p.Prime ∧
      (M * (t + 1) - 1).centralBinom.factorization p
        < ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p) :
    (E.card : ℝ) ≤ 160 * (k + 1) * (5 / 6 : ℝ) ^ d * T := by
  have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  by_cases hd : d ≤ 26
  · have hsub : E ⊆ range T := fun t ht => mem_range.mpr (hE t ht).1
    have h1 : (E.card : ℝ) ≤ T := by
      have := card_le_card hsub
      rw [card_range] at this
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ 160 * (5 / 6 : ℝ) ^ d := by
      have m := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num) hd
      have n : (1 : ℝ) ≤ 160 * (5 / 6 : ℝ) ^ 26 := by norm_num
      linarith
    have h3 : (1 : ℝ) ≤ 160 * (k + 1) * (5 / 6 : ℝ) ^ d := by
      have := mul_le_mul h2 hk1 (by norm_num) (by positivity)
      nlinarith
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right h3 hTr
    linarith
  have hd27 : 27 ≤ d := by omega
  set P := (Ioc B Q).filter Nat.Prime with hP
  have facts : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ Q ∧ k < p ∧ p.Coprime M ∧
      2 * d + 1 ≤ Nat.log p T ∧ p ^ Nat.log p T ≤ T := by
    intro p hp
    obtain ⟨hI, hpp⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
    have hT0 : T ≠ 0 := by
      have : 0 < Q ^ (2 * d + 1) := pow_pos hQ _
      omega
    refine ⟨hpp, by omega, h2, by omega, ?_, ?_, Nat.pow_log_le_self p hT0⟩
    · apply (Nat.Prime.coprime_iff_not_dvd hpp).mpr
      intro hdv
      have := hsm p hpp hdv
      omega
    · exact Nat.le_log_of_pow_le hpp.one_lt ((Nat.pow_le_pow_left h2 _).trans hT)
  let U : ℕ → ℕ → Finset ℕ := fun p i =>
    ((Icc 1 (Nat.log p T / 2)).biUnion (fun v =>
      (range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
        ((range (Nat.log p T - v)).filter (fun j =>
          p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)))
      ∪ (range T).filter (fun t => p ^ (Nat.log p T / 2 + 1) ∣ M * (t + 1) - 1 - i)
  have cover : E ⊆ P.biUnion (fun p => (range (k + 1)).biUnion (U p)) := by
    intro t ht
    obtain ⟨htT, p, hpI, hpp, hfail⟩ := hE t ht
    have hpP : p ∈ P := mem_filter.mpr ⟨hpI, hpp⟩
    obtain ⟨_, _, _, hkp, _, _, _⟩ := facts p hpP
    set n := M * (t + 1) - 1 with hn
    have hkn : k < n := by
      have := Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega)
      omega
    obtain ⟨i, hi, hv⟩ := window_failure n k p _ hkn hkp hfail
    have hik := mem_range.mp hi
    refine mem_biUnion.mpr ⟨p, hpP, mem_biUnion.mpr ⟨i, hi, ?_⟩⟩
    set v := (n - i).factorization p with hvdef
    have hdvd : p ^ v ∣ n - i := Nat.ordProj_dvd (n - i) p
    by_cases hdeep : Nat.log p T / 2 < v
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_range.mpr htT, (pow_dvd_pow p (by omega)).trans hdvd⟩
    · apply mem_union_left
      have hv1 : 1 ≤ v := by omega
      refine mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv1, by omega⟩,
        mem_filter.mpr ⟨mem_range.mpr htT, hdvd, ?_⟩⟩
      have hdec : n = i + p ^ v * ((n - i) / p ^ v) := by
        rw [Nat.mul_div_cancel' hdvd]
        omega
      have hupper := upper_le (L := Nat.log p T - v) hpp hv1 (show i < p by omega) hdec
      change ((range (Nat.log p T - v)).filter (fun j =>
        p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤
          n.centralBinom.factorization p at hupper
      omega
  have count : (E.card : ℝ) ≤ ∑ p ∈ P, ∑ i ∈ range (k + 1),
      ((∑ v ∈ Icc 1 (Nat.log p T / 2),
        (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
          ((range (Nat.log p T - v)).filter (fun j =>
            p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ))
        + (((range T).filter (fun t => p ^ (Nat.log p T / 2 + 1) ∣ M * (t + 1) - 1 - i)).card : ℝ)) := by
    have h1 : E.card ≤ ∑ p ∈ P, ∑ i ∈ range (k + 1),
        ((∑ v ∈ Icc 1 (Nat.log p T / 2),
          ((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
            ((range (Nat.log p T - v)).filter (fun j =>
              p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card)
          + ((range T).filter (fun t => p ^ (Nat.log p T / 2 + 1) ∣ M * (t + 1) - 1 - i)).card) := by
      refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum (fun p _ => ?_)))
      refine card_biUnion_le.trans (sum_le_sum (fun i _ => ?_))
      exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
    exact_mod_cast h1
  have each : ∀ p ∈ P, ∑ i ∈ range (k + 1),
      ((∑ v ∈ Icc 1 (Nat.log p T / 2),
        (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
          ((range (Nat.log p T - v)).filter (fun j =>
            p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ))
        + (((range T).filter (fun t => p ^ (Nat.log p T / 2 + 1) ∣ M * (t + 1) - 1 - i)).card : ℝ))
      ≤ (15 * (T : ℝ) * (k + 1)) * ((5 / 6 : ℝ) ^ (Nat.log p T) / p) := by
    intro p hp
    obtain ⟨hpp, h3, _, _, hcop, hlog, hpow⟩ := facts p hp
    have h1 : ∀ i ∈ range (k + 1),
        ((∑ v ∈ Icc 1 (Nat.log p T / 2),
          (((range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
            ((range (Nat.log p T - v)).filter (fun j =>
              p < 2 * ((M * (t + 1) - 1 - i) / p ^ v / p ^ j % p))).card ≤ v - 1)).card : ℝ))
          + (((range T).filter (fun t => p ^ (Nat.log p T / 2 + 1) ∣ M * (t + 1) - 1 - i)).card : ℝ))
        ≤ 15 * (T : ℝ) * (5 / 6 : ℝ) ^ (Nat.log p T) / p := by
      intro i hi
      have := mem_range.mp hi
      exact pair_bound M T p i hpp h3 hcop (by omega) (Nat.log p T) (by omega) hpow
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have total := prime_sum T Q d P
    (fun p hp => ⟨(facts p hp).1, (facts p hp).2.1, (facts p hp).2.2.1⟩) hQ hT hd27
  refine count.trans ((sum_le_sum each).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left total (by positivity)).trans ?_
  have hnn : (0 : ℝ) ≤ (T : ℝ) * (k + 1) * (5 / 6 : ℝ) ^ d := by positivity
  nlinarith

private lemma telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T / d ^ 2 * d ≤ T / d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B + L := by omega
    have ht : T / d ^ 2 + T / d ≤ T / (B + L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T / d ^ 2 * (B + L) + T / d * (B + L) := Nat.add_mul _ _ _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B + L ≤ d)).trans hc) _
        _ = T / d * d := by change _ = T / d * (B + L + 1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤ T / B + (L + 1)
    omega

private lemma square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M * T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B + j + 1).Prime then
      (range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD (B + j + 1) ^ 2])
    else ∅
  let bad := (range (k + 1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T / B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M * (t + 1) - 1 - i := by omega
    have hcut : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p - (B + 1)
    have hj : B + j + 1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j, L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]; rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    have hle : i + 1 ≤ M * (t + 1) := by omega
    have hsub : M * (t + 1) - (i + 1) = M * (t + 1) - 1 - i := by omega
    exact ((Nat.modEq_iff_dvd' hle).mpr (hsub.symm ▸ hsq)).symm

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 K
  let k := K
  let B := 2 * k + 2
  let M := B.factorial ^ (k + 1)
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  have hkB : k ≤ B := by dsimp [B]; omega
  have hkltB : k < B := by dsimp [B]; omega
  have hkM : k + 1 < M := by
    have h1' : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2' : 2 ≤ B.factorial := hB2.trans (Nat.self_le_factorial B)
    have h3' : 2 ^ (k + 1) ≤ M := Nat.pow_le_pow_left h2' (k + 1)
    omega
  have hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := fun p hp hd =>
    hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
  obtain ⟨s, hs, h_sieve⟩ := h2 k
  obtain ⟨c, hc, h_smooth⟩ := h1 k s hs
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < c / (640 * ((k : ℝ) + 1)) by positivity) (show (5 / 6 : ℝ) < 1 by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_gt (12 * ((k : ℝ) + 1) / c + 1)
  have hAReal : (0 : ℝ) < A := by
    linarith [show 0 ≤ 12 * ((k : ℝ) + 1) / c by positivity]
  have hAscale : 12 * ((k : ℝ) + 1) < c * A := by
    have h := (div_lt_iff₀ hc).mp (show 12 * ((k : ℝ) + 1) / c < A by linarith)
    linarith
  let r := 2 * d + 1
  have hr : 0 < r := by dsimp [r]; omega
  obtain ⟨L0, hL0⟩ := h_sieve r hr
  let L := max L0 (max ((max B A) ^ r) (max (M * A ^ 2 + A + 2) 2))
  obtain ⟨T, hTL, hScard⟩ := h_smooth L
  have hTL0 : L0 ≤ T := (le_max_left _ _).trans hTL
  have hTpow : (max B A) ^ r ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hTL
  have hTscale : M * A ^ 2 + A + 2 ≤ T :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hTL
  have hT2 : 2 ≤ T :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hTL
  have hTpos : 0 < T := by omega
  let Q := Nat.nthRoot r T
  have hmax_Q : max B A ≤ Q := (Nat.le_nthRoot_iff hr.ne').mpr hTpow
  have hBQ : B ≤ Q := (le_max_left _ _).trans hmax_Q
  have hAQ : A ≤ Q := (le_max_right _ _).trans hmax_Q
  have hQpos : 0 < Q := by omega
  have hQpow : Q ^ (2 * d + 1) ≤ T := Nat.pow_nthRoot_le (Or.inl hr.ne')
  let S := (Ico (T / 2) T).filter fun t =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ s ≤ T
  let badLarge := S.filter fun t => ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ T < p ^ r ∧ p ^ s ≤ T ∧
    p ∣ M * (t + 1) - 1 - i ∧
    ∀ j ∈ Icc 1 (Nat.log p (2 * (M * (t + 1) - 1))), 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j
  have hbadLarge : 2 * badLarge.card ≤ S.card := hL0 T hTL0
  have hS_rem : S.card ≤ 2 * (S \ badLarge).card := by
    have h1' := card_le_card_sdiff_add_card (s := S) (t := badLarge)
    omega
  have hGoodCard : c * (T : ℝ) / 2 ≤ ((S \ badLarge).card : ℝ) := by
    have hSreal : (S.card : ℝ) ≤ 2 * ((S \ badLarge).card : ℝ) := by exact_mod_cast hS_rem
    change c * (T : ℝ) ≤ (S.card : ℝ) at hScard
    linarith
  let E := (range T).filter fun t => ∃ p ∈ Ioc B Q, p.Prime ∧
    (M * (t + 1) - 1).centralBinom.factorization p <
      ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p
  have hEsize : (E.card : ℝ) < c * (T : ℝ) / 4 := by
    have hE := medium_prime_bound k M B Q T d hkM hB2 hkB hQpos hQpow hsm E
      (fun t ht => ⟨mem_range.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)
    have hcoef : 160 * ((k : ℝ) + 1) * (5 / 6 : ℝ) ^ d < c / 4 := by
      rw [lt_div_iff₀ (show (0 : ℝ) < 640 * ((k : ℝ) + 1) by positivity)] at hd
      linarith
    have hTreal : (0 : ℝ) < T := by exact_mod_cast hTpos
    nlinarith
  obtain ⟨badSq, hSqCard, hSqBad⟩ := square_sieve (M := M) (T := T) (B := Q) (k := k)
    (by omega) hkM (fun p hp hpM => (hsm p hp hpM).trans hBQ)
  have hSqSize : (badSq.card : ℝ) < c * (T : ℝ) / 4 := by
    have hDiv : A * (T / Q) ≤ T :=
      (Nat.mul_le_mul_right (T / Q) hAQ).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    have hSqrt : A * Nat.sqrt (M * T) ≤ T := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by omega) (Nat.zero_le T)
      have hn : Nat.sqrt (M * T) ^ 2 ≤ M * T := by simpa [sq] using Nat.sqrt_le (M * T)
      calc
        _ = A ^ 2 * Nat.sqrt (M * T) ^ 2 := by rw [mul_pow]
        _ ≤ A ^ 2 * (M * T) := Nat.mul_le_mul_left _ hn
        _ = (M * A ^ 2) * T := by ring
        _ ≤ T ^ 2 := by
          rw [_root_.sq T]
          have hScale : M * A ^ 2 ≤ T :=
            (Nat.le_add_right (M * A ^ 2) A).trans ((Nat.le_add_right _ 2).trans hTscale)
          exact Nat.mul_le_mul_right T hScale
    have hSum : A * (T / Q + Nat.sqrt (M * T) + 1) ≤ 3 * T := by
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    have hScard' : A * badSq.card ≤ 3 * (k + 1) * T := calc
      _ ≤ A * ((k + 1) * (T / Q + Nat.sqrt (M * T) + 1)) := Nat.mul_le_mul_left _ hSqCard
      _ = (k + 1) * (A * (T / Q + Nat.sqrt (M * T) + 1)) := by ring
      _ ≤ (k + 1) * (3 * T) := Nat.mul_le_mul_left _ hSum
      _ = _ := by ring
    have hScast : (A : ℝ) * badSq.card ≤ 3 * ((k : ℝ) + 1) * T := by exact_mod_cast hScard'
    apply (mul_lt_mul_iff_of_pos_left hAReal).mp
    have hlt := mul_lt_mul_of_pos_right hAscale (show 0 < (T : ℝ) by exact_mod_cast hTpos)
    nlinarith
  have hUnion : ((E ∪ badSq).card : ℝ) ≤ (E.card : ℝ) + badSq.card := by
    exact_mod_cast card_union_le E badSq
  have hNot : ¬ (S \ badLarge) ⊆ E ∪ badSq := by
    intro h
    have hc' : ((S \ badLarge).card : ℝ) ≤ (E ∪ badSq).card := by exact_mod_cast card_le_card h
    linarith
  obtain ⟨t, ht_good, ht_clean⟩ := Finset.not_subset.mp hNot
  obtain ⟨htS, ht_not_badLarge⟩ := mem_sdiff.mp ht_good
  obtain ⟨htIco, ht_smooth⟩ := mem_filter.mp htS
  have htT : t < T := (mem_Ico.mp htIco).2
  have ht_not_E : t ∉ E := fun h => ht_clean (mem_union_left _ h)
  have ht_not_Sq : t ∉ badSq := fun h => ht_clean (mem_union_right _ h)
  let n := M * (t + 1) - 1
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k < n := by dsimp [n]; omega
  have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
  refine ⟨k, le_rfl, n, hkn, ?_, ?_⟩
  · have hfac_dvd : (k + 1).factorial ∣ M :=
      (Nat.factorial_dvd_factorial (by omega : k + 1 ≤ B)).trans (dvd_pow_self _ (Nat.succ_ne_zero k))
    rw [hn1]
    exact dvd_mul_of_dvd_left hfac_dvd (t + 1)
  · intro i hi p hp
    by_cases hpB : p ≤ B
    · by_cases hpk1 : p ≤ k + 1
      · have hpM : p ^ (k + 1) ∣ M :=
          pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (by omega : p ≤ B)) (k + 1)
        exact small_prime_eliminated hp hi hkn (hn1 ▸ hpM.mul_right (t + 1))
      · have hpM : p ∣ M :=
          (hp.dvd_factorial.mpr hpB).trans (dvd_pow_self _ (Nat.succ_ne_zero k))
        rw [buffer_prime_eliminated hkn (by omega) hi (hn1 ▸ hpM.mul_right (t + 1))]
        exact Nat.zero_le _
    · by_cases hpQ : p ≤ Q
      · by_contra! hf
        have hdesc : n.centralBinom.factorization p < (n.descFactorial (k + 1)).factorization p :=
          lt_of_lt_of_le hf (factorization_sub_le_descFactorial hkn hi)
        exact ht_not_E (mem_filter.mpr ⟨mem_range.mpr htT, p, mem_Ioc.mpr ⟨by omega, hpQ⟩, hp, hdesc⟩)
      · by_cases hdvd : p ∣ n - i
        · have hnot_sq : ¬ p ^ 2 ∣ n - i := fun hsq =>
            ht_not_Sq (hSqBad t htT i hi p hp (by omega) hsq)
          have hfac_le1 : (n - i).factorization p ≤ 1 := by
            by_contra! hgt
            exact hnot_sq ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
          have hps : p ^ s ≤ T := ht_smooth i hi p hp hdvd
          have hpr : T < p ^ r := by
            by_contra! hle
            exact absurd ((Nat.le_nthRoot_iff hr.ne').mpr hle) (not_le_of_gt (by omega : Q < p))
          have hex : ∃ j ∈ Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j) := by
            by_contra! hno
            exact ht_not_badLarge (mem_filter.mpr ⟨htS, i, hi, p, hp, hpr, hps, hdvd, hno⟩)
          obtain ⟨j, hjIcc, hj_carry⟩ := hex
          have hcb := carry_divides hp (mem_Icc.mp hjIcc).1 hj_carry
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
          exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R2_H2_R1

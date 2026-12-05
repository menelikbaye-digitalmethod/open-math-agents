import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2
import Mathlib

-- Credit: @Squee451

/-!
# Density Zero of Repeated-Prime Central Binomial Exceptions (`Erdos396.erdos_396.R1.H2.R4.H3.R2.H2.R2.H2`)

We prove unconditionally that for every window length `L` and target factor `K`, there exists `B`
such that for all `N ≥ B`, the set of `m < N` admitting `1 ≤ j ≤ L` and a prime `p > 2 * L` with
`2 ≤ (m + j).factorization p` and `(m + j).centralBinom.factorization p < (m + j).factorization p`
has cardinality at most `N / K`.

## Proof Strategy
1. **Shift Reduction:** Union-bounding over `1 ≤ j ≤ L` shifts `m ↦ m + j` into `Ico 1 (N + L)`,
   reducing `H2` to proving `A * |S_bad(M)| ≤ M` for arbitrary `A ≥ 1` and sufficiently large `M`.
2. **Digit `p - 1` Carry Lemma (`carry_of_digit_eq_pred`):** For any prime `p` and digit index `s`,
   if `(n / p ^ s) % p = p - 1`, then `s + 1 ≤ Nat.log p (n + n)` and
   `p ^ (s + 1) ≤ 2 * (n % p ^ (s + 1))`. Consequently, if `n.centralBinom.factorization p < E₀`,
   Kummer's theorem (`Nat.factorization_choose'`) forces at least one of the `E₀` disjoint digit
   blocks `[b * R, (b + 1) * R)` (`0 ≤ b < E₀`) to avoid the digit `p - 1` completely.
3. **Three-Part Budget (`P₀ = 4 * A`, `E₀ = 4 * A * P₀`, `R = 8 * A * P₀ ^ 2 * E₀`):**
   - Large primes `p > P₀` (`p ^ 2 ∣ n`): at most `∑_{d ∈ Ioc P₀ M} M / d ^ 2 ≤ M / P₀ = M / (4 * A)`.
   - Small primes `p ≤ P₀` with `n.factorization p ≥ E₀` (`p ^ E₀ ∣ n`): at most `P₀ * (M / 2 ^ E₀) ≤ M / (4 * A)`.
   - Small primes `p ≤ P₀` with `< E₀` carries: union-bounding over `p ≤ P₀` and `b < E₀`, exact
     block counting gives `(M / p ^ ((b + 1) * R) + 1) * p ^ (b * R) * (p - 1) ^ R`, bounded via
     Bernoulli's inequality by `M / (4 * A)` for all sufficiently large `M`.
-/

open scoped Classical BigOperators

namespace OMA_Erdos396_RepeatedPrimeExc

def noMaxDigit (p S R x : ℕ) : Prop :=
  ∀ r < R, (x / p ^ (S + r)) % p ≠ p - 1

private lemma digit_mod_pow_eq (p k u x q : ℕ) (hp : 0 < p) :
    ((x + p ^ (k + 1 + u) * q) / p ^ k) % p = (x / p ^ k) % p := by
  have hk_pos : 0 < p ^ k := pow_pos hp k
  have hrew : x + p ^ (k + 1 + u) * q = x + p ^ k * (p * (p ^ u * q)) := by
    rw [pow_add, pow_add, pow_one]
    ring
  rw [hrew, Nat.add_mul_div_left _ _ hk_pos,
    show x / p ^ k + p * (p ^ u * q) = x / p ^ k + p * (p ^ u * q) from rfl,
    Nat.add_mul_mod_self_left]

private lemma carry_of_digit_eq_pred {n p s : ℕ} (hp : p.Prime)
    (hdig : (n / p ^ s) % p = p - 1) :
    s + 1 ∈ Finset.Ico 1 (Nat.log p (n + n) + 1) ∧
      p ^ (s + 1) ≤ n % p ^ (s + 1) + n % p ^ (s + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  let r := n % p ^ (s + 1)
  let q := n / p ^ (s + 1)
  have hr_lt : r < p ^ (s + 1) := Nat.mod_lt n (pow_pos hp.pos (s + 1))
  have hn_decomp : r + p ^ (s + 1) * q = n := by
    dsimp [r, q]
    rw [add_comm]
    exact Nat.div_add_mod n (p ^ (s + 1))
  have hr_div_lt : r / p ^ s < p := by
    by_contra hge
    have h1 : p * p ^ s ≤ (r / p ^ s) * p ^ s := Nat.mul_le_mul_right (p ^ s) (by omega)
    have h2 : (r / p ^ s) * p ^ s ≤ r := Nat.div_mul_le_self r (p ^ s)
    have h3 : p ^ (s + 1) = p * p ^ s := by rw [pow_succ]; ring
    omega
  have hr_div_eq : r / p ^ s = p - 1 := by
    have hmod := digit_mod_pow_eq p s 0 r q hp.pos
    simp only [add_zero] at hmod
    rw [hn_decomp, hdig] at hmod
    rw [Nat.mod_eq_of_lt hr_div_lt] at hmod
    exact hmod.symm
  have hr_ge : (p - 1) * p ^ s ≤ r := by
    rw [← hr_div_eq]
    exact Nat.div_mul_le_self r (p ^ s)
  have hp_le : p * p ^ s ≤ 2 * ((p - 1) * p ^ s) := by
    have h2p : p ≤ 2 * (p - 1) := by omega
    calc
      p * p ^ s ≤ (2 * (p - 1)) * p ^ s := Nat.mul_le_mul_right (p ^ s) h2p
      _ = 2 * ((p - 1) * p ^ s) := by ring
  have hcar : p ^ (s + 1) ≤ r + r := by
    calc
      p ^ (s + 1) = p * p ^ s := by rw [pow_succ]; ring
      _ ≤ 2 * ((p - 1) * p ^ s) := hp_le
      _ ≤ 2 * r := Nat.mul_le_mul_left 2 hr_ge
      _ = r + r := by ring
  have hr_le_n : r ≤ n := Nat.mod_le n (p ^ (s + 1))
  have hpow_le_2n : p ^ (s + 1) ≤ n + n := hcar.trans (Nat.add_le_add hr_le_n hr_le_n)
  have hs_log : s + 1 ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hpow_le_2n
  exact ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos s, Nat.lt_succ_of_le hs_log⟩, hcar⟩

private lemma exists_block_noMaxDigit {n p E R : ℕ} (hp : p.Prime) (_hR : 0 < R)
    (hcb : n.centralBinom.factorization p < E) :
    ∃ b < E, noMaxDigit p (b * R) R n := by
  by_contra hall
  push Not at hall
  have hex : ∀ b : Fin E, ∃ r < R, (n / p ^ (b.1 * R + r)) % p = p - 1 := by
    intro b
    have hb := hall b.1 b.2
    unfold noMaxDigit at hb
    push Not at hb
    exact hb
  choose rFn hr_lt hr_dig using hex
  let Cset := (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
    (fun t => p ^ t ≤ n % p ^ t + n % p ^ t)
  have hcb_eq : n.centralBinom.factorization p = Cset.card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (n + n)))]
  let idx : Fin E → ℕ := fun b => b.1 * R + rFn b + 1
  have hmaps : Set.MapsTo idx ((Finset.univ : Finset (Fin E)) : Set (Fin E)) (↑Cset : Set ℕ) := by
    intro b _
    obtain ⟨hmem, hcar⟩ := carry_of_digit_eq_pred hp (hr_dig b)
    exact Finset.mem_filter.mpr ⟨hmem, hcar⟩
  have hinj : Set.InjOn idx ((Finset.univ : Finset (Fin E)) : Set (Fin E)) := by
    intro b1 _ b2 _ heq
    dsimp [idx] at heq
    have hr1 := hr_lt b1
    have hr2 := hr_lt b2
    apply Fin.ext
    rcases lt_trichotomy b1.1 b2.1 with hlt | heq_v | hgt
    · have hle : (b1.1 + 1) * R ≤ b2.1 * R := Nat.mul_le_mul_right R hlt
      nlinarith
    · exact heq_v
    · have hle : (b2.1 + 1) * R ≤ b1.1 * R := Nat.mul_le_mul_right R hgt
      nlinarith
  have hcard_le := Finset.card_le_card_of_injOn idx hmaps hinj
  rw [Finset.card_fin, ← hcb_eq] at hcard_le
  omega

private lemma card_filter_noMaxDigit (p S : ℕ) (hp : 2 ≤ p) :
    ∀ R : ℕ,
      ((Finset.range (p ^ (S + R))).filter (fun x => noMaxDigit p S R x)).card =
        p ^ S * (p - 1) ^ R
  | 0 => by
    have htrue : ∀ x, noMaxDigit p S 0 x := fun _ r hr => absurd hr (Nat.not_lt_zero r)
    have hfilt : (Finset.range (p ^ (S + 0))).filter (fun x => noMaxDigit p S 0 x) =
        Finset.range (p ^ S) := by
      ext x; simp [htrue x]
    rw [hfilt, Finset.card_range, pow_zero, mul_one]
  | R + 1 => by
    let Q := p ^ (S + R)
    have hQ_pos : 0 < Q := pow_pos (by omega) (S + R)
    have hpow_succ : p ^ (S + (R + 1)) = Q * p := by
      dsimp [Q]
      rw [← add_assoc, pow_add, pow_one]
    rw [hpow_succ]
    let Bset := (Finset.range Q).filter (fun y => noMaxDigit p S R y)
    let Pset := Bset ×ˢ Finset.range (p - 1)
    have hbij : Pset.card =
        ((Finset.range (Q * p)).filter (fun x => noMaxDigit p S (R + 1) x)).card := by
      refine Finset.card_bij (fun yq _ => yq.1 + Q * yq.2) ?_ ?_ ?_
      · intro ⟨y, q⟩ hyq
        obtain ⟨hyB, hq_mem⟩ := Finset.mem_product.mp hyq
        obtain ⟨hy_mem, hy_ok⟩ := Finset.mem_filter.mp hyB
        have hy_lt : y < Q := Finset.mem_range.mp hy_mem
        have hq_lt : q < p - 1 := Finset.mem_range.mp hq_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have hqp : q + 1 ≤ p := by omega
          calc
            y + Q * q < Q + Q * q := by omega
            _ = Q * (q + 1) := by ring
            _ ≤ Q * p := Nat.mul_le_mul_left Q hqp
        · intro r hr
          by_cases hrR : r < R
          · have hu : S + R = (S + r) + 1 + (R - 1 - r) := by omega
            have hd := digit_mod_pow_eq p (S + r) (R - 1 - r) y q (by omega)
            rw [← hu] at hd
            change ((y + Q * q) / p ^ (S + r)) % p ≠ p - 1
            dsimp [Q]
            rw [hd]
            exact hy_ok r hrR
          · have hr_eq : r = R := by omega
            subst hr_eq
            change ((y + Q * q) / Q) % p ≠ p - 1
            rw [Nat.add_mul_div_left y q hQ_pos, Nat.div_eq_of_lt hy_lt, zero_add,
              Nat.mod_eq_of_lt (by omega : q < p)]
            omega
      · intro ⟨y1, q1⟩ hyq1 ⟨y2, q2⟩ hyq2 heq
        dsimp at heq
        have hy1_lt : y1 < Q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hyq1).1).1
        have hy2_lt : y2 < Q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hyq2).1).1
        have hdiv : (y1 + Q * q1) / Q = (y2 + Q * q2) / Q := congrArg (· / Q) heq
        rw [Nat.add_mul_div_left y1 q1 hQ_pos, Nat.add_mul_div_left y2 q2 hQ_pos,
          Nat.div_eq_of_lt hy1_lt, Nat.div_eq_of_lt hy2_lt, zero_add, zero_add] at hdiv
        subst hdiv
        exact Prod.ext (by omega) rfl
      · intro x hx
        obtain ⟨hx_mem, hx_ok⟩ := Finset.mem_filter.mp hx
        have hx_lt : x < Q * p := Finset.mem_range.mp hx_mem
        let y := x % Q
        let q := x / Q
        have hy_lt : y < Q := Nat.mod_lt x hQ_pos
        have hdecomp : y + Q * q = x := Nat.mod_add_div x Q
        have hq_lt_p : q < p := by
          by_contra hge
          have h1 : Q * p ≤ Q * q := Nat.mul_le_mul_left Q (by omega)
          omega
        have hq_ne : q ≠ p - 1 := by
          have hrR := hx_ok R (by omega)
          change (x / Q) % p ≠ p - 1 at hrR
          rwa [Nat.mod_eq_of_lt hq_lt_p] at hrR
        refine ⟨(y, q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, ?_⟩,
          Finset.mem_range.mpr (by omega)⟩, hdecomp⟩
        intro r hr
        have hu : S + R = (S + r) + 1 + (R - 1 - r) := by omega
        have hd := digit_mod_pow_eq p (S + r) (R - 1 - r) y q (by omega)
        rw [← hu] at hd
        have hx_r := hx_ok r (by omega)
        rw [← hdecomp] at hx_r
        dsimp [Q] at hx_r
        rwa [hd] at hx_r
    rw [← hbij]
    dsimp [Pset, Bset]
    rw [Finset.card_product, card_filter_noMaxDigit p S hp R, Finset.card_range, pow_succ]
    ring

private lemma card_range_noMaxDigit_le (M p S R : ℕ) (hp : 2 ≤ p) :
    ((Finset.range M).filter (fun n => noMaxDigit p S R n)).card ≤
      (M / p ^ (S + R) + 1) * (p ^ S * (p - 1) ^ R) := by
  let Q := p ^ (S + R)
  have hQ_pos : 0 < Q := pow_pos (by omega) (S + R)
  let Bset := (Finset.range Q).filter (fun y => noMaxDigit p S R y)
  let Tset := Finset.range (M / Q + 1) ×ˢ Bset
  have hle : ((Finset.range M).filter (fun n => noMaxDigit p S R n)).card ≤ Tset.card := by
    refine Finset.card_le_card_of_injOn (fun n => (n / Q, n % Q)) ?_ ?_
    · intro n hn
      obtain ⟨hn_mem, hn_ok⟩ := Finset.mem_filter.mp hn
      have hn_lt : n < M := Finset.mem_range.mp hn_mem
      have hq_le : n / Q ≤ M / Q := Nat.div_le_div_right hn_lt.le
      dsimp
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hQ_pos), ?_⟩⟩
      intro r hr
      have hu : S + R = (S + r) + 1 + (R - 1 - r) := by omega
      have hd := digit_mod_pow_eq p (S + r) (R - 1 - r) (n % Q) (n / Q) (by omega)
      rw [← hu] at hd
      have hdecomp : n % Q + p ^ (S + R) * (n / Q) = n := Nat.mod_add_div n Q
      rw [hdecomp] at hd
      rw [← hd]
      exact hn_ok r hr
    · intro n1 _ n2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := Nat.mod_add_div n1 Q
      have h2 := Nat.mod_add_div n2 Q
      rw [heq.1, heq.2] at h1
      exact h1.symm.trans h2
  refine hle.trans ?_
  dsimp [Tset, Bset]
  rw [Finset.card_product, Finset.card_range, card_filter_noMaxDigit p S hp R]

private lemma card_Ico_dvd_le (M D : ℕ) (hD : 0 < D) :
    ((Finset.Ico 1 M).filter (fun n => D ∣ n)).card ≤ M / D := by
  have hle : ((Finset.Ico 1 M).filter (fun n => D ∣ n)).card ≤ (Finset.range (M / D)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / D - 1) ?_ ?_
    · intro n hn
      obtain ⟨hn_ico, hdvd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := Finset.mem_Ico.mp hn_ico
      obtain ⟨k, rfl⟩ := hdvd
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      have hk_le : k ≤ M / D := by
        have hdiv := Nat.div_le_div_right (c := D) hnM.le
        rwa [Nat.mul_div_cancel_left k hD] at hdiv
      dsimp
      rw [Nat.mul_div_cancel_left k hD]
      exact Finset.mem_range.mpr (by omega)
    · intro n1 hn1 n2 hn2 heq
      dsimp at heq
      obtain ⟨h1_ico, hd1⟩ := Finset.mem_filter.mp hn1
      obtain ⟨h2_ico, hd2⟩ := Finset.mem_filter.mp hn2
      have hpos1 : 1 ≤ n1 / D := by
        obtain ⟨k1, rfl⟩ := hd1
        rw [Nat.mul_div_cancel_left k1 hD]
        have := (Finset.mem_Ico.mp h1_ico).1
        by_contra h0; have : k1 = 0 := by omega
        subst this; omega
      have hpos2 : 1 ≤ n2 / D := by
        obtain ⟨k2, rfl⟩ := hd2
        rw [Nat.mul_div_cancel_left k2 hD]
        have := (Finset.mem_Ico.mp h2_ico).1
        by_contra h0; have : k2 = 0 := by omega
        subst this; omega
      have hq_eq : n1 / D = n2 / D := by omega
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq_eq]
  simpa using hle

private lemma sum_inv_sq_step (P0 : ℕ) (hP0 : 1 ≤ P0) :
    ∀ k : ℕ,
      (∑ d ∈ Finset.Ioc P0 (P0 + k), (1 : ℝ) / (d : ℝ) ^ 2) ≤
        1 / (P0 : ℝ) - 1 / ((P0 + k : ℕ) : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [show P0 + (k + 1) = (P0 + k) + 1 by omega,
      Finset.sum_Ioc_succ_top (by omega : P0 ≤ P0 + k)]
    have ih := sum_inv_sq_step P0 hP0 k
    let x : ℝ := ((P0 + k : ℕ) : ℝ)
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx1_pos : 0 < x + 1 := by linarith
    have hcast : (((P0 + k + 1 : ℕ)) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    rw [hcast]
    have hstep : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
      rw [div_sub_div _ _ hx_pos.ne' hx1_pos.ne', one_mul, mul_one, add_sub_cancel_left]
      apply one_div_le_one_div_of_le (mul_pos hx_pos hx1_pos)
      nlinarith
    linarith

private lemma sum_inv_sq_Ioc_le (P0 M : ℕ) (hP0 : 1 ≤ P0) :
    (∑ d ∈ Finset.Ioc P0 M, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 / (P0 : ℝ) := by
  by_cases hle : M ≤ P0
  · have hemp : Finset.Ioc P0 M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have h := sum_inv_sq_step P0 hP0 (M - P0)
    rw [show P0 + (M - P0) = M by omega] at h
    have hnonneg : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

private lemma bernoulli_ge {x : ℝ} (hx : 0 ≤ x) :
    ∀ R : ℕ, 1 + (R : ℝ) * x ≤ (1 + x) ^ R
  | 0 => by simp
  | R + 1 => by
    have ih := bernoulli_ge hx R
    have hmul : (1 + (R : ℝ) * x) * (1 + x) ≤ (1 + x) ^ R * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ]
    push_cast
    have hrx : 0 ≤ (R : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma nat_lt_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_lt_two_pow n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [pow_succ]
    omega

private lemma bad_single_density_zero (L A : ℕ) (hL : 1 ≤ L) (hA : 1 ≤ A) :
    ∃ M0 : ℕ, ∀ M ≥ M0,
      A * ((Finset.Ico 1 M).filter fun n =>
        ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
          2 ≤ n.factorization p ∧
          n.centralBinom.factorization p < n.factorization p).card ≤ M := by
  let P0 : ℕ := 4 * A
  have hP0_pos : 1 ≤ P0 := by dsimp [P0]; omega
  let E0 : ℕ := 4 * A * P0
  have hE0_pos : 1 ≤ E0 := by dsimp [E0]; nlinarith
  let R : ℕ := 8 * A * P0 ^ 2 * E0
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let C_const : ℕ := P0 * E0 * P0 ^ (E0 * R)
  let M0 : ℕ := 8 * A * C_const + P0 + 1
  refine ⟨M0, fun M hM => ?_⟩
  let S_bad := (Finset.Ico 1 M).filter fun n =>
    ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
      2 ≤ n.factorization p ∧
      n.centralBinom.factorization p < n.factorization p
  -- Three covering finsets:
  let S1 := (Finset.Ioc P0 M).biUnion fun d =>
    (Finset.Ico 1 M).filter (fun n => d ^ 2 ∣ n)
  let PrimesSmall := (Finset.Icc 3 P0).filter Nat.Prime
  let S2 := PrimesSmall.biUnion fun p =>
    (Finset.Ico 1 M).filter (fun n => p ^ E0 ∣ n)
  let S3 := PrimesSmall.biUnion fun p =>
    (Finset.range E0).biUnion fun b =>
      (Finset.range M).filter (fun n => noMaxDigit p (b * R) R n)
  have hsub : S_bad ⊆ S1 ∪ (S2 ∪ S3) := by
    intro n hn
    obtain ⟨hn_ico, p, hp, hpL, hfac2, hcb_lt⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Ico.mp hn_ico
    have hn_ne : n ≠ 0 := by omega
    have hp3 : 3 ≤ p := by omega
    by_cases hp_big : P0 < p
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hp_big, ?_⟩,
        Finset.mem_filter.mpr ⟨hn_ico, (hp.pow_dvd_iff_le_factorization hn_ne).mpr hfac2⟩⟩
      have hdvd2 : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn_ne).mpr hfac2
      have hle_n : p ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd2
      have hp_le_sq : p ≤ p ^ 2 := by nlinarith
      omega
    · apply Finset.mem_union_right
      have hp_mem : p ∈ PrimesSmall :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hp⟩
      by_cases he_big : E0 ≤ n.factorization p
      · apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_filter.mpr
          ⟨hn_ico, (hp.pow_dvd_iff_le_factorization hn_ne).mpr he_big⟩⟩
      · apply Finset.mem_union_right
        have hcb_E0 : n.centralBinom.factorization p < E0 := by omega
        obtain ⟨b, hb_lt, hnomax⟩ := exists_block_noMaxDigit hp hR_pos hcb_E0
        refine Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hb_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnM, hnomax⟩⟩⟩
  have hcard_union : S_bad.card ≤ S1.card + S2.card + S3.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le S1 (S2 ∪ S3)
    have h3 := Finset.card_union_le S2 S3
    omega
  have hPrimes_card : PrimesSmall.card ≤ P0 := by
    have hsubP : PrimesSmall ⊆ Finset.Icc 1 P0 := by
      intro p hp
      obtain ⟨h1, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h1).1; omega, (Finset.mem_Icc.mp h1).2⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsubP
  -- Bound `S1.card` in `ℝ`:
  have hS1_real : (S1.card : ℝ) ≤ (M : ℝ) / (4 * (A : ℝ)) := by
    have h1 : S1.card ≤ ∑ d ∈ Finset.Ioc P0 M, ((Finset.Ico 1 M).filter (fun n => d ^ 2 ∣ n)).card :=
      Finset.card_biUnion_le
    have h2 : (S1.card : ℝ) ≤ ∑ d ∈ Finset.Ioc P0 M, (M : ℝ) / (d : ℝ) ^ 2 := by
      refine (Nat.cast_le.mpr h1).trans ?_
      push_cast
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_gt : 0 < d := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hd).1
      have hd_pos : 0 < d ^ 2 := pow_pos hd_gt 2
      have hc := card_Ico_dvd_le M (d ^ 2) hd_pos
      have hdiv_r : ((M / d ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd_gt) 2)]
        exact_mod_cast Nat.div_mul_le_self M (d ^ 2)
      exact (Nat.cast_le.mpr hc).trans hdiv_r
    have h3 : (∑ d ∈ Finset.Ioc P0 M, (M : ℝ) / (d : ℝ) ^ 2) =
        (M : ℝ) * ∑ d ∈ Finset.Ioc P0 M, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have h4 := sum_inv_sq_Ioc_le P0 M hP0_pos
    have h5 : (M : ℝ) * (∑ d ∈ Finset.Ioc P0 M, (1 : ℝ) / (d : ℝ) ^ 2) ≤ (M : ℝ) * (1 / (P0 : ℝ)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have hP0_eq : (P0 : ℝ) = 4 * (A : ℝ) := by dsimp [P0]; push_cast; ring
    rw [hP0_eq, mul_one_div] at h5
    linarith [h2, h3, h5]
  -- Bound `S2.card` in `ℝ`:
  have hS2_real : (S2.card : ℝ) ≤ (M : ℝ) / (4 * (A : ℝ)) := by
    have h1 : S2.card ≤ ∑ p ∈ PrimesSmall, ((Finset.Ico 1 M).filter (fun n => p ^ E0 ∣ n)).card :=
      Finset.card_biUnion_le
    have hterm : ∀ p ∈ PrimesSmall,
        (((Finset.Ico 1 M).filter (fun n => p ^ E0 ∣ n)).card : ℝ) ≤ (M : ℝ) / ((4 * A * P0 : ℕ) : ℝ) := by
      intro p hp_mem
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
      have hpow_ge : 4 * A * P0 ≤ p ^ E0 := by
        calc
          4 * A * P0 = E0 := rfl
          _ ≤ 2 ^ E0 := nat_lt_two_pow E0
          _ ≤ p ^ E0 := Nat.pow_le_pow_left (by omega) E0
      have hc := card_Ico_dvd_le M (p ^ E0) (pow_pos (by omega) E0)
      have hdiv_le : M / p ^ E0 ≤ M / (4 * A * P0) :=
        Nat.div_le_div_left hpow_ge (by positivity : 0 < 4 * A * P0)
      have hc2 : ((Finset.Ico 1 M).filter (fun n => p ^ E0 ∣ n)).card ≤ M / (4 * A * P0) :=
        hc.trans hdiv_le
      refine (Nat.cast_le.mpr hc2).trans ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((4 * A * P0 : ℕ) : ℝ))]
      exact_mod_cast Nat.div_mul_le_self M (4 * A * P0)
    have h2 : (S2.card : ℝ) ≤ ∑ _p ∈ PrimesSmall, (M : ℝ) / ((4 * A * P0 : ℕ) : ℝ) :=
      (Nat.cast_le.mpr h1).trans (by rw [Nat.cast_sum]; exact Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (PrimesSmall.card : ℝ) * ((M : ℝ) / ((4 * A * P0 : ℕ) : ℝ)) ≤
        (P0 : ℝ) * ((M : ℝ) / ((4 * A * P0 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPrimes_card) (by positivity)
    have hcancel : (P0 : ℝ) * ((M : ℝ) / ((4 * A * P0 : ℕ) : ℝ)) = (M : ℝ) / (4 * (A : ℝ)) := by
      have hA_ne : (A : ℝ) ≠ 0 := by positivity
      have hP0_ne : (P0 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    linarith
  -- Bound `S3.card` in `ℝ`:
  have hS3_real : (S3.card : ℝ) ≤ (M : ℝ) / (4 * (A : ℝ)) := by
    have h1 : S3.card ≤ ∑ p ∈ PrimesSmall, ∑ b ∈ Finset.range E0,
        ((Finset.range M).filter (fun n => noMaxDigit p (b * R) R n)).card := by
      refine Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
    let B_bound : ℝ := (M : ℝ) / (8 * (A : ℝ) * (P0 : ℝ) * (E0 : ℝ)) + ((P0 ^ (E0 * R) : ℕ) : ℝ)
    have hterm : ∀ p ∈ PrimesSmall, ∀ b ∈ Finset.range E0,
        (((Finset.range M).filter (fun n => noMaxDigit p (b * R) R n)).card : ℝ) ≤ B_bound := by
      intro p hp_mem b hb_mem
      have hp_icc := (Finset.mem_filter.mp hp_mem).1
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp_icc).1
      have hp_le_P0 : p ≤ P0 := (Finset.mem_Icc.mp hp_icc).2
      have hb_lt : b < E0 := Finset.mem_range.mp hb_mem
      have hc := card_range_noMaxDigit_le M p (b * R) R (by omega)
      have hSR_eq : b * R + R = (b + 1) * R := by ring
      rw [hSR_eq] at hc
      -- Bound `(M / p ^ ((b + 1) * R) + 1) * (p ^ (b * R) * (p - 1) ^ R)` in `ℝ`:
      let Q := p ^ ((b + 1) * R)
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
      have hdiv_r : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ hQ_pos]
        exact_mod_cast Nat.div_mul_le_self M Q
      have hc_r : (((Finset.range M).filter (fun n => noMaxDigit p (b * R) R n)).card : ℝ) ≤
          ((M : ℝ) / (Q : ℝ) + 1) * (((p ^ (b * R) * (p - 1) ^ R : ℕ)) : ℝ) := by
        refine (Nat.cast_le.mpr hc).trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hratio_id : ((M : ℝ) / (Q : ℝ)) * (((p ^ (b * R) * (p - 1) ^ R : ℕ)) : ℝ) =
          (M : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ R := by
        dsimp [Q]
        have hpow_split : p ^ ((b + 1) * R) = p ^ (b * R) * p ^ R := by
          rw [add_mul, one_mul, pow_add]
        rw [hpow_split]
        have hp_ne : (p : ℝ) ≠ 0 := by positivity
        have hpb_ne : ((p : ℝ) ^ (b * R)) ≠ 0 := pow_ne_zero _ hp_ne
        push_cast
        rw [div_pow]
        field_simp
      -- Bernoulli bound `((p - 1) / p) ^ R ≤ 1 / (8 * A * P0 * E0)`:
      have hbern : (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ R ≤ 1 / (8 * (A : ℝ) * (P0 : ℝ) * (E0 : ℝ)) := by
        have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          have : 1 ≤ p - 1 := by omega
          positivity
        have hp1_le_P0 : ((p - 1 : ℕ) : ℝ) ≤ (P0 : ℝ) := by
          have : p - 1 ≤ P0 := by omega
          exact_mod_cast this
        have hinv_ge : 1 + (1 : ℝ) / (P0 : ℝ) ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
            have : (p - 1) + 1 = p := by omega
            exact_mod_cast this.symm
          rw [hp_eq, add_div, div_self hp1_pos.ne']
          have h1div : (1 : ℝ) / (P0 : ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hp1_pos hp1_le_P0
          linarith
        have hpow_ge : 1 + (R : ℝ) * ((1 : ℝ) / (P0 : ℝ)) ≤ ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ R :=
          (bernoulli_ge (by positivity : (0 : ℝ) ≤ 1 / (P0 : ℝ)) R).trans
            (pow_le_pow_left₀ (by positivity) hinv_ge R)
        have hR_val : (R : ℝ) * ((1 : ℝ) / (P0 : ℝ)) = 8 * (A : ℝ) * (P0 : ℝ) * (E0 : ℝ) := by
          have hP0_ne : (P0 : ℝ) ≠ 0 := by positivity
          dsimp [R]
          push_cast
          field_simp
        have hden_ge : 8 * (A : ℝ) * (P0 : ℝ) * (E0 : ℝ) ≤ ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ R := by
          linarith
        have hpos_den : (0 : ℝ) < 8 * (A : ℝ) * (P0 : ℝ) * (E0 : ℝ) := by positivity
        have hinv_pow : (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ R = 1 / (((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ R) := by
          rw [div_pow, div_pow, one_div, inv_div]
        rw [hinv_pow]
        exact one_div_le_one_div_of_le hpos_den hden_ge
      have hrem_le : p ^ (b * R) * (p - 1) ^ R ≤ P0 ^ (E0 * R) := by
        calc
          p ^ (b * R) * (p - 1) ^ R ≤ p ^ (b * R) * p ^ R :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) R)
          _ = p ^ ((b + 1) * R) := by rw [add_mul, one_mul, pow_add]
          _ ≤ P0 ^ ((b + 1) * R) := Nat.pow_le_pow_left hp_le_P0 _
          _ ≤ P0 ^ (E0 * R) := Nat.pow_le_pow_right hP0_pos (Nat.mul_le_mul_right R (by omega : b + 1 ≤ E0))
      have hrem_r : (((p ^ (b * R) * (p - 1) ^ R : ℕ)) : ℝ) ≤ ((P0 ^ (E0 * R) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hrem_le
      have hmul_M : (M : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ R ≤
          (M : ℝ) * (1 / (8 * (A : ℝ) * (P0 : ℝ) * (E0 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbern (by positivity)
      dsimp [B_bound]
      rw [add_one_mul, hratio_id] at hc_r
      rw [mul_one_div] at hmul_M
      linarith [hc_r, hmul_M, hrem_r]
    have h2 : (S3.card : ℝ) ≤ ∑ _p ∈ PrimesSmall, ∑ _b ∈ Finset.range E0, B_bound := by
      refine (Nat.cast_le.mpr h1).trans ?_
      push_cast
      exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun b hb => hterm p hp b hb
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have hB_nonneg : 0 ≤ B_bound := by dsimp [B_bound]; positivity
    have h3 : (PrimesSmall.card : ℝ) * ((E0 : ℝ) * B_bound) ≤ (P0 : ℝ) * ((E0 : ℝ) * B_bound) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPrimes_card) (mul_nonneg (by positivity) hB_nonneg)
    have hexpand : (P0 : ℝ) * ((E0 : ℝ) * B_bound) =
        (M : ℝ) / (8 * (A : ℝ)) + (C_const : ℝ) := by
      dsimp [B_bound, C_const]
      have hA_ne : (A : ℝ) ≠ 0 := by positivity
      have hP0_ne : (P0 : ℝ) ≠ 0 := by positivity
      have hE0_ne : (E0 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have hC_le : (C_const : ℝ) ≤ (M : ℝ) / (8 * (A : ℝ)) := by
      have hM_ge : 8 * A * C_const ≤ M := by dsimp [M0] at hM; omega
      have hM_r : (8 : ℝ) * (A : ℝ) * (C_const : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (A : ℝ))]
      linarith
    have hhalf : (M : ℝ) / (8 * (A : ℝ)) + (M : ℝ) / (8 * (A : ℝ)) = (M : ℝ) / (4 * (A : ℝ)) := by
      have hA_ne : (A : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    linarith
  -- Combine all three bounds:
  have htot_r : (A : ℝ) * (S_bad.card : ℝ) ≤ (M : ℝ) := by
    have hcu_r : (S_bad.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
      exact_mod_cast hcard_union
    have hsum_34 : (S_bad.card : ℝ) ≤ 3 * ((M : ℝ) / (4 * (A : ℝ))) := by linarith
    have hmul_A : (A : ℝ) * (S_bad.card : ℝ) ≤ (A : ℝ) * (3 * ((M : ℝ) / (4 * (A : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsum_34 (by positivity)
    have hsimp_A : (A : ℝ) * (3 * ((M : ℝ) / (4 * (A : ℝ)))) = 3 * (M : ℝ) / 4 := by
      have hA_ne : (A : ℝ) ≠ 0 := by positivity
      field_simp
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
    linarith
  exact_mod_cast htot_r

end OMA_Erdos396_RepeatedPrimeExc

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2.H2 := by
  intro L K
  by_cases hK : K = 0
  · subst hK
    exact ⟨0, fun N _ => by simp⟩
  by_cases hL : L = 0
  · subst hL
    refine ⟨0, fun N _ => ?_⟩
    have hemp : ((Finset.range N).filter fun m =>
        ∃ j : ℕ, 0 < j ∧ j ≤ 0 ∧ ∃ p : ℕ, p.Prime ∧ 2 * 0 < p ∧
          2 ≤ (m + j).factorization p ∧
          (m + j).centralBinom.factorization p < (m + j).factorization p) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨j, hj1, hj0, _⟩
      omega
    rw [hemp, Finset.card_empty, mul_zero]
    exact Nat.zero_le N
  obtain ⟨M0, hM0⟩ := OMA_Erdos396_RepeatedPrimeExc.bad_single_density_zero
    L (2 * K * L) (by omega) (Nat.succ_le_of_lt (mul_pos (mul_pos (by omega) (by omega)) (by omega)))
  refine ⟨max L M0, fun N hN => ?_⟩
  have hNL : L ≤ N := le_trans (le_max_left L M0) hN
  have hNM0 : M0 ≤ N + L := le_trans (le_max_right L M0) (by omega)
  let BadProp : ℕ → Prop := fun n =>
    ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
      2 ≤ n.factorization p ∧
      n.centralBinom.factorization p < n.factorization p
  let S_bad := (Finset.Ico 1 (N + L)).filter BadProp
  let E_win := (Finset.range N).filter fun m =>
    ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ BadProp (m + j)
  have hwin_sub : E_win ⊆ (Finset.Icc 1 L).biUnion fun j =>
      (Finset.range N).filter (fun m => BadProp (m + j)) := by
    intro m hm
    obtain ⟨hm_N, j, hj1, hjL, hbp⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjL⟩,
      Finset.mem_filter.mpr ⟨hm_N, hbp⟩⟩
  have hshift_le : ∀ j ∈ Finset.Icc 1 L,
      ((Finset.range N).filter (fun m => BadProp (m + j))).card ≤ S_bad.card := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
    refine Finset.card_le_card_of_injOn (fun m => m + j) ?_ (fun m1 _ m2 _ h => by dsimp at h; omega)
    intro m hm
    dsimp
    obtain ⟨hm_N, hbp⟩ := Finset.mem_filter.mp hm
    have hm_lt : m < N := Finset.mem_range.mp hm_N
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hbp⟩
  have hE_le : E_win.card ≤ L * S_bad.card := by
    calc
      E_win.card ≤ ((Finset.Icc 1 L).biUnion fun j =>
          (Finset.range N).filter (fun m => BadProp (m + j))).card := Finset.card_le_card hwin_sub
      _ ≤ ∑ j ∈ Finset.Icc 1 L, ((Finset.range N).filter (fun m => BadProp (m + j))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc 1 L, S_bad.card := Finset.sum_le_sum hshift_le
      _ = L * S_bad.card := by
          rw [Finset.sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, smul_eq_mul]
  have hsingle := hM0 (N + L) hNM0
  change (2 * K * L) * S_bad.card ≤ N + L at hsingle
  have h2K : 2 * (K * E_win.card) ≤ 2 * N := by
    calc
      2 * (K * E_win.card) = 2 * K * E_win.card := by ring
      _ ≤ 2 * K * (L * S_bad.card) := Nat.mul_le_mul_left (2 * K) hE_le
      _ = (2 * K * L) * S_bad.card := by ring
      _ ≤ N + L := hsingle
      _ ≤ 2 * N := by omega
  change K * E_win.card ≤ N
  omega

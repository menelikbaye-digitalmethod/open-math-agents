import OMAStatements.S_oeis_a318496
import Mathlib

namespace OMA.A318496Proof

open OMA.S_oeis_a318496
open PowerSeries

/-! ### Part 1: Elementary `p`-adic valuation lower bounds for arithmetic progressions -/

/-- Number of indices `j ∈ range k` such that `M ∣ a * j + b` is at least `k / M` whenever
`Nat.Coprime a M` and `1 ≤ M`. -/
private lemma card_arithProg_dvd_ge {a b M k : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime a M) :
    k / M ≤ (Finset.filter (fun j : ℕ => M ∣ a * j + b) (Finset.range k)).card := by
  haveI : NeZero M := ⟨by omega⟩
  -- For each block q ∈ range (k / M), there exists a unique j in [q * M, (q + 1) * M) with M ∣ a * j + b
  let ua : (ZMod M)ˣ := ZMod.unitOfCoprime a hcop
  let r0 : ZMod M := -(b : ZMod M) * (ua⁻¹ : (ZMod M)ˣ)
  let pick : ℕ → ℕ := fun q => q * M + r0.val
  have hpick_dvd : ∀ q : ℕ, M ∣ a * pick q + b := by
    intro q
    rw [← ZMod.natCast_eq_zero_iff]
    dsimp only [pick]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    have hau : (a : ZMod M) = (ua : ZMod M) := (ZMod.coe_unitOfCoprime a hcop).symm
    have hinv : (ua : ZMod M) * (ua⁻¹ : (ZMod M)ˣ) = 1 := Units.mul_inv ua
    dsimp only [r0]
    calc (a : ZMod M) * (-(b : ZMod M) * (ua⁻¹ : (ZMod M)ˣ)) + (b : ZMod M)
        = -(b : ZMod M) * ((ua : ZMod M) * (ua⁻¹ : (ZMod M)ˣ)) + (b : ZMod M) := by rw [hau]; ring
      _ = -(b : ZMod M) * 1 + (b : ZMod M) := by rw [hinv]
      _ = 0 := by ring
  have hsub : (Finset.range (k / M)).image pick ⊆
      Finset.filter (fun j : ℕ => M ∣ a * j + b) (Finset.range k) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpick_dvd q⟩
    have hr := r0.val_lt
    have hmul : (q + 1) * M ≤ (k / M) * M := Nat.mul_le_mul_right M hq
    have hdiv : (k / M) * M ≤ k := Nat.div_mul_le_self k M
    dsimp only [pick]
    nlinarith
  have hinj : Function.Injective pick := by
    intro q1 q2 heq
    dsimp only [pick] at heq
    have : q1 * M = q2 * M := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  calc k / M = (Finset.range (k / M)).card := (Finset.card_range _).symm
    _ = ((Finset.range (k / M)).image pick).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.filter (fun j : ℕ => M ∣ a * j + b) (Finset.range k)).card := Finset.card_le_card hsub

/-- Express `padicValNat p n` as the number of `r ∈ Ico 1 B` with `p ^ r ∣ n` (for large `B`). -/
private lemma padicValNat_eq_card_pow_dvd {p n B : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hB : n < p ^ B) :
    padicValNat p n = (Finset.filter (fun r => p ^ r ∣ n) (Finset.Ico 1 B)).card := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hv_lt : padicValNat p n < B := by
    by_contra hge
    have hle : p ^ B ≤ p ^ padicValNat p n := Nat.pow_le_pow_right hp.pos (by omega)
    have hdvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
    have hle2 : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    omega
  have hset : Finset.filter (fun r => p ^ r ∣ n) (Finset.Ico 1 B) =
      Finset.Ico 1 (padicValNat p n + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, hdvd⟩
      have hle := (padicValNat_dvd_iff_le hn).mp hdvd
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by omega⟩, (padicValNat_dvd_iff_le hn).mpr (by omega)⟩
  rw [hset, Nat.card_Ico]
  omega

private lemma padicValNat_finset_prod {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Legendre-style lower bound: for any prime `p ∤ a` and `b ≥ 1`,
`v_p (k!) ≤ v_p (∏ j ∈ range k, (a * j + b))`. -/
private lemma padicValNat_factorial_le_arithProg {p a b k : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime a p) (hb : 1 ≤ b) :
    padicValNat p (Nat.factorial k) ≤ padicValNat p (∏ j ∈ Finset.range k, (a * j + b)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let B := (a * k + b) + k + 2
  have hlt_pow : ∀ m : ℕ, m < p ^ m := fun m => Nat.lt_pow_self hp.one_lt
  have hBk : Nat.log p k < B := by
    have := Nat.log_le_self p k; omega
  have hfac : padicValNat p (Nat.factorial k) = ∑ r ∈ Finset.Ico 1 B, k / p ^ r := by
    rw [padicValNat_factorial hBk]
  have hprod_ne : ∀ j ∈ Finset.range k, a * j + b ≠ 0 := fun j _ => by omega
  have hprod_val : padicValNat p (∏ j ∈ Finset.range k, (a * j + b)) =
      ∑ j ∈ Finset.range k, padicValNat p (a * j + b) :=
    padicValNat_finset_prod (Finset.range k) (fun j => a * j + b) hprod_ne
  have hterm_eq : ∀ j ∈ Finset.range k,
      padicValNat p (a * j + b) = (Finset.filter (fun r => p ^ r ∣ a * j + b) (Finset.Ico 1 B)).card := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hle : a * j + b < B := by
      have : a * j ≤ a * k := Nat.mul_le_mul_left a (le_of_lt hjk)
      omega
    exact padicValNat_eq_card_pow_dvd hp (by omega) (lt_trans hle (hlt_pow B))
  rw [hfac, hprod_val, Finset.sum_congr rfl hterm_eq]
  -- Swap sum over j and r!
  have hswap : ∑ j ∈ Finset.range k, (Finset.filter (fun r => p ^ r ∣ a * j + b) (Finset.Ico 1 B)).card =
      ∑ r ∈ Finset.Ico 1 B, (Finset.filter (fun j => p ^ r ∣ a * j + b) (Finset.range k)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  exact card_arithProg_dvd_ge (Nat.one_le_pow r p hp.pos) (hcop.pow_right r)

/-- Strict 5-adic excess for `(12j + 1)(12j + 5)`: for ALL `m ≥ 1`,
`2 * v_5(m!) + 1 ≤ v_5(∏ j ∈ range m, (12*j + 1)) + v_5(∏ j ∈ range m, (12*j + 5))`! -/
private lemma five_adic_excess {m : ℕ} (hm : 1 ≤ m) :
    2 * padicValNat 5 (Nat.factorial m) + 1 ≤
      padicValNat 5 (∏ j ∈ Finset.range m, (12 * j + 1)) +
      padicValNat 5 (∏ j ∈ Finset.range m, (12 * j + 5)) := by
  have hp5 : Nat.Prime 5 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hcop12 : Nat.Coprime 12 5 := by decide
  -- Pick r = Nat.log 5 m + 1 >= 1 so 5^(r-1) <= m < 5^r
  let r := Nat.log 5 m + 1
  have hr1 : 1 ≤ r := by omega
  have h5_le : 5 ^ (r - 1) ≤ m := by
    simp only [r, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self 5 (by omega)
  have hm_lt : m < 5 ^ r := Nat.lt_pow_succ_log_self (by omega) m
  let B := 12 * m + 5 + r + 2
  have hlt_pow : ∀ n : ℕ, n < 5 ^ n := fun n => Nat.lt_pow_self (by omega)
  have hfac : padicValNat 5 (Nat.factorial m) = ∑ t ∈ Finset.Ico 1 B, m / 5 ^ t :=
    padicValNat_factorial (by omega)
  have hv_sum : ∀ b : ℕ, 1 ≤ b → b ≤ 5 →
      padicValNat 5 (∏ j ∈ Finset.range m, (12 * j + b)) =
        ∑ t ∈ Finset.Ico 1 B, (Finset.filter (fun j => 5 ^ t ∣ 12 * j + b) (Finset.range m)).card := by
    intro b hb1 hb5
    rw [padicValNat_finset_prod (Finset.range m) (fun j => 12 * j + b) (fun j _ => by omega)]
    have hterm : ∀ j ∈ Finset.range m,
        padicValNat 5 (12 * j + b) = (Finset.filter (fun t => 5 ^ t ∣ 12 * j + b) (Finset.Ico 1 B)).card := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      exact padicValNat_eq_card_pow_dvd hp5 (by omega) (lt_trans (by omega) (hlt_pow B))
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hfac, hv_sum 1 (by omega) (by omega), hv_sum 5 (by omega) (by omega),
      ← Finset.sum_add_distrib, Finset.mul_sum]
  -- At every t ∈ Ico 1 B, LHS term <= RHS term; and at t = r, LHS term = 0 while RHS term >= 1!
  have hr_mem : r ∈ Finset.Ico 1 B := Finset.mem_Ico.mpr ⟨hr1, by omega⟩
  have hge_all : ∀ t ∈ Finset.Ico 1 B,
      2 * (m / 5 ^ t) ≤
        (Finset.filter (fun j => 5 ^ t ∣ 12 * j + 1) (Finset.range m)).card +
        (Finset.filter (fun j => 5 ^ t ∣ 12 * j + 5) (Finset.range m)).card := by
    intro t ht
    have h1 := card_arithProg_dvd_ge (a := 12) (b := 1) (Nat.one_le_pow t 5 (by omega)) (hcop12.pow_right t) (k := m)
    have h2 := card_arithProg_dvd_ge (a := 12) (b := 5) (Nat.one_le_pow t 5 (by omega)) (hcop12.pow_right t) (k := m)
    omega
  have hstrict_r :
      2 * (m / 5 ^ r) + 1 ≤
        (Finset.filter (fun j => 5 ^ r ∣ 12 * j + 1) (Finset.range m)).card +
        (Finset.filter (fun j => 5 ^ r ∣ 12 * j + 5) (Finset.range m)).card := by
    rw [Nat.div_eq_of_lt hm_lt, mul_zero, zero_add]
    have hpow_mod : ∀ s : ℕ, 5 ^ (2 * s) % 12 = 1 ∧ 5 ^ (2 * s + 1) % 12 = 5 := by
      intro s
      induction s with
      | zero => decide
      | succ s ih =>
        have h1 : 5 ^ (2 * (s + 1)) = 25 * 5 ^ (2 * s) := by ring
        have h2 : 5 ^ (2 * (s + 1) + 1) = 25 * 5 ^ (2 * s + 1) := by ring
        rw [h1, h2]; omega
    by_cases heven : r % 2 = 0
    · -- r = 2s: j = (5^r - 1) / 12 < 5^(r-1) <= m gives 12*j + 1 = 5^r!
      have hmod1 : 5 ^ r % 12 = 1 := by
        have hr2 : r = 2 * (r / 2) := by omega
        rw [hr2]; exact (hpow_mod (r / 2)).1
      let j := (5 ^ r - 1) / 12
      have h5r_eq : 5 ^ r = 5 * 5 ^ (r - 1) := by
        have : r = (r - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hj_lt : j < m := by dsimp only [j]; omega
      have hj_eq : 12 * j + 1 = 5 ^ r := by dsimp only [j]; omega
      have hpos : 1 ≤ (Finset.filter (fun j => 5 ^ r ∣ 12 * j + 1) (Finset.range m)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, by rw [hj_eq]⟩⟩
      omega
    · -- r = 2s + 1: j = (5^r - 5) / 12 < 5^(r-1) <= m gives 12*j + 5 = 5^r!
      have hmod5 : 5 ^ r % 12 = 5 := by
        have hr2 : r = 2 * (r / 2) + 1 := by omega
        rw [hr2]; exact (hpow_mod (r / 2)).2
      let j := (5 ^ r - 5) / 12
      have h5r_eq : 5 ^ r = 5 * 5 ^ (r - 1) := by
        have : r = (r - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hj_lt : j < m := by dsimp only [j]; omega
      have hj_eq : 12 * j + 5 = 5 ^ r := by dsimp only [j]; omega
      have hpos : 1 ≤ (Finset.filter (fun j => 5 ^ r ∣ 12 * j + 5) (Finset.range m)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, by rw [hj_eq]⟩⟩
      omega
  rw [← Finset.add_sum_erase _ _ hr_mem, ← Finset.add_sum_erase _ _ hr_mem]
  have hrest :
      ∑ x ∈ (Finset.Ico 1 B).erase r, 2 * (m / 5 ^ x) ≤
      ∑ x ∈ (Finset.Ico 1 B).erase r,
        ((Finset.filter (fun j => 5 ^ x ∣ 12 * j + 1) (Finset.range m)).card +
         (Finset.filter (fun j => 5 ^ x ∣ 12 * j + 5) (Finset.range m)).card) :=
    Finset.sum_le_sum fun t ht => hge_all t (Finset.mem_of_mem_erase ht)
  omega

/-- Strict upper bound on `padicValNat p (k!)` for `k ≥ 1`: `(p - 1) * v_p(k!) ≤ k - 1`. -/
private lemma padicValNat_factorial_bound {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p - 1) * padicValNat p (Nat.factorial k) + 1 ≤ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  -- Use Mathlib's Legendre digit-sum identity: (p - 1) * v_p(k!) = k - (p.digits k).sum
  have hleg := sub_one_mul_padicValNat_factorial (p := p) k
  -- Wait: use Nat.digits_sum_pos for k >= 1!
  have hsum_pos : 1 ≤ (Nat.digits p k).sum := by
    have hne : Nat.digits p k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast : (Nat.digits p k).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero p (by omega)
    have hmem : (Nat.digits p k).getLast hne ∈ Nat.digits p k := List.getLast_mem hne
    have hle : (Nat.digits p k).getLast hne ≤ (Nat.digits p k).sum := List.le_sum_of_mem hmem
    omega
  omega

/-- Helper: `a ∣ b` in `ℕ` from `v_p(a) ≤ v_p(b)` for all primes `p` (when `b ≠ 0`). -/
private lemma nat_dvd_of_padicValNat_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p a ≤ padicValNat p b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Part 2: Coefficient sequences `bCoeff` and `cCoeff`, and their 30-divisibility -/

private lemma padicValNat_eq_of_pow_dvd {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ^ k ∣ n) (h2 : ¬ p ^ (k + 1) ∣ n) : padicValNat p n = k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hle1 : k ≤ padicValNat p n := (padicValNat_dvd_iff_le hn).mp h1
  have hle2 : ¬ k + 1 ≤ padicValNat p n := fun h => h2 ((padicValNat_dvd_iff_le hn).mpr h)
  omega

private def bNum (k : ℕ) : ℕ := (∏ j ∈ Finset.range k, (4 * j + 1)) * 30 ^ k

private lemma bNum_dvd (k : ℕ) (hk : 1 ≤ k) : 30 * Nat.factorial k ∣ bNum k := by
  apply nat_dvd_of_padicValNat_le (by positivity) (by
    unfold bNum; apply mul_ne_zero; · exact Finset.prod_ne_zero_iff.mpr fun j _ => by omega
    · positivity)
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hprod_ne : (∏ j ∈ Finset.range k, (4 * j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by omega
  unfold bNum
  rw [padicValNat.mul (by omega) (Nat.factorial_ne_zero k),
      padicValNat.mul hprod_ne (by positivity),
      padicValNat.pow 30 k]
  by_cases hp2 : p = 2
  · subst hp2
    have hv30 : padicValNat 2 30 = 1 :=
      padicValNat_eq_of_pow_dvd (by decide) (by omega) (by decide) (by decide)
    have hbd := padicValNat_factorial_bound (by decide : Nat.Prime 2) hk
    rw [hv30]; omega
  · have hcop4 : Nat.Coprime 4 p := by
      have : Nat.Coprime 2 p := (Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr (by omega)
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using this.pow_left 2
    have hprog := padicValNat_factorial_le_arithProg hp hcop4 (by omega : 1 ≤ 1) (k := k)
    have hmul : padicValNat p 30 ≤ k * padicValNat p 30 := Nat.le_mul_of_pos_left _ hk
    omega

private def cNum (m : ℕ) : ℕ :=
  (∏ j ∈ Finset.range m, (12 * j + 1)) * (∏ j ∈ Finset.range m, (12 * j + 5)) * 12 ^ m

private lemma cNum_dvd (m : ℕ) (hm : 1 ≤ m) : 30 * (Nat.factorial m) ^ 2 ∣ cNum m := by
  have hne1 : (∏ j ∈ Finset.range m, (12 * j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by omega
  have hne2 : (∏ j ∈ Finset.range m, (12 * j + 5)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by omega
  apply nat_dvd_of_padicValNat_le (by positivity) (by unfold cNum; positivity)
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  unfold cNum
  rw [padicValNat.mul (by omega) (by positivity),
      padicValNat.pow (Nat.factorial m) 2,
      padicValNat.mul (mul_ne_zero hne1 hne2) (by positivity),
      padicValNat.mul hne1 hne2,
      padicValNat.pow 12 m]
  by_cases hp2 : p = 2
  · subst hp2
    have hv30 : padicValNat 2 30 = 1 :=
      padicValNat_eq_of_pow_dvd (by decide) (by omega) (by decide) (by decide)
    have hv12 : padicValNat 2 12 = 2 :=
      padicValNat_eq_of_pow_dvd (by decide) (by omega) (by decide) (by decide)
    have hbd := padicValNat_factorial_bound (by decide : Nat.Prime 2) hm
    rw [hv30, hv12]; omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hv30 : padicValNat 3 30 = 1 :=
        padicValNat_eq_of_pow_dvd (by decide) (by omega) (by decide) (by decide)
      have hv12 : padicValNat 3 12 = 1 :=
        padicValNat_eq_of_pow_dvd (by decide) (by omega) (by decide) (by decide)
      have hbd := padicValNat_factorial_bound (by decide : Nat.Prime 3) hm
      rw [hv30, hv12]; omega
    · by_cases hp5 : p = 5
      · subst hp5
        have hv30 : padicValNat 5 30 = 1 :=
          padicValNat_eq_of_pow_dvd (by decide) (by omega) (by decide) (by decide)
        have hex := five_adic_excess hm
        rw [hv30]; omega
      · -- p >= 7: padicValNat p 30 = 0 and Nat.Coprime 12 p!
        have hv30 : padicValNat p 30 = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hd
          have h30 : p ∣ 2 * 3 * 5 := by simpa using hd
          rcases hp.dvd_mul.mp h30 with h23 | h5
          · rcases hp.dvd_mul.mp h23 with h2 | h3
            · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2)
            · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3)
          · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5)
        have hcop12 : Nat.Coprime 12 p := by
          have hc2 : Nat.Coprime 2 p := (Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr (by omega)
          have hc3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
          have : 12 = 2 ^ 2 * 3 := by norm_num
          rw [this]; exact (hc2.pow_left 2).mul_left hc3
        have h1 := padicValNat_factorial_le_arithProg hp hcop12 (by omega : 1 ≤ 1) (k := m)
        have h2 := padicValNat_factorial_le_arithProg hp hcop12 (by omega : 1 ≤ 5) (k := m)
        rw [hv30]; omega

private def bCoeff (k : ℕ) : ℚ := (bNum k : ℚ) / (Nat.factorial k : ℚ)
private def cCoeff (m : ℕ) : ℚ := (cNum m : ℚ) / ((Nat.factorial m : ℚ) ^ 2)

private lemma bCoeff_zero : bCoeff 0 = 1 := by simp [bCoeff, bNum]
private lemma cCoeff_zero : cCoeff 0 = 1 := by simp [cCoeff, cNum]

private lemma bCoeff_succ (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * bCoeff (k + 1) = 30 * (4 * (k : ℚ) + 1) * bCoeff k := by
  unfold bCoeff bNum
  rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
  push_cast
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp

private lemma cCoeff_succ (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) ^ 2 * cCoeff (m + 1) =
      12 * (12 * (m : ℚ) + 1) * (12 * (m : ℚ) + 5) * cCoeff m := by
  unfold cCoeff cNum
  rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
  push_cast
  have hfac : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma bCoeff_mod30 {k : ℕ} (hk : 1 ≤ k) : ∃ q : ℤ, bCoeff k = 30 * (q : ℚ) := by
  rcases bNum_dvd k hk with ⟨q, hq⟩
  refine ⟨(q : ℤ), ?_⟩
  unfold bCoeff
  rw [hq]
  push_cast
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma cCoeff_mod30 {m : ℕ} (hm : 1 ≤ m) : ∃ q : ℤ, cCoeff m = 30 * (q : ℚ) := by
  rcases cNum_dvd m hm with ⟨q, hq⟩
  refine ⟨(q : ℤ), ?_⟩
  unfold cCoeff
  rw [hq]
  push_cast
  have hfac : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-! ### Part 3: Formal power series composition `compPS`, chain rule, and integrality/30-divisibility -/

/-- Formal composition `f(g(X))` assuming `coeff 0 g = 0`. -/
private noncomputable def compPS (f g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (g ^ k)

private lemma coeff_pow_eq_zero_of_lt {g : PowerSeries ℚ} (hg0 : coeff 0 g = 0) :
    ∀ {k n : ℕ}, n < k → coeff n (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (g ^ k) * coeff j g)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
    by_cases hni : n - i = 0
    · rw [hni, hg0, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_compPS_eq_sum {f g : PowerSeries ℚ} (hg0 : coeff 0 g = 0) (n M : ℕ) (hM : n ≤ M) :
    coeff n (compPS f g) = ∑ k ∈ Finset.range (M + 1), coeff k f * coeff n (g ^ k) := by
  simp only [compPS, coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  rw [coeff_pow_eq_zero_of_lt hg0 (by omega), mul_zero]

private lemma compPS_zero_coeff {f g : PowerSeries ℚ} (hg0 : coeff 0 g = 0) :
    coeff 0 (compPS f g) = coeff 0 f := by
  simp [compPS]

private lemma compPS_add {f₁ f₂ g : PowerSeries ℚ} :
    compPS (f₁ + f₂) g = compPS f₁ g + compPS f₂ g := by
  ext n; simp only [compPS, map_add, coeff_mk, add_mul, Finset.sum_add_distrib]

private lemma compPS_sub {f₁ f₂ g : PowerSeries ℚ} :
    compPS (f₁ - f₂) g = compPS f₁ g - compPS f₂ g := by
  ext n; simp only [compPS, map_sub, coeff_mk, sub_mul, Finset.sum_sub_distrib]

private lemma compPS_C_mul {c : ℚ} {f g : PowerSeries ℚ} :
    compPS (C c * f) g = C c * compPS f g := by
  ext n; simp only [compPS, coeff_C_mul, coeff_mk, mul_assoc, Finset.mul_sum]

private lemma compPS_X_mul {f g : PowerSeries ℚ} (hg0 : coeff 0 g = 0) :
    compPS (X * f) g = g * compPS f g := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i g * coeff j (compPS f g))]
  simp only [compPS, coeff_mk]
  -- Expand LHS = ∑_{k=0}^n coeff k (X * f) * coeff n (g^k) = ∑_{j=0}^{n-1} coeff j f * coeff n (g * g^j)
  cases n with
  | zero =>
    simp [hg0]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [coeff_zero_X_mul, zero_mul, add_zero, PowerSeries.coeff_succ_X_mul]
    have hRHS : ∑ i ∈ Finset.range (m + 2), coeff i g *
        ∑ k ∈ Finset.range (m + 1 - i + 1), coeff k f * coeff (m + 1 - i) (g ^ k) =
        ∑ i ∈ Finset.range (m + 2), coeff i g *
        ∑ k ∈ Finset.range (m + 1), coeff k f * coeff (m + 1 - i) (g ^ k) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hi0 : i = 0
      · subst hi0; rw [hg0, zero_mul, zero_mul]
      · congr 1
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
        rw [Finset.mem_range] at hk
        rw [coeff_pow_eq_zero_of_lt hg0 (by omega), mul_zero]
    rw [hRHS]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i g * coeff j (g ^ k)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma deriv_pow (g : PowerSeries ℚ) (k : ℕ) :
    derivative ℚ (g ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * g ^ k * derivative ℚ g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- Chain rule for `compPS`: `derivative (f(g)) = f'(g) * g'`. -/
private lemma deriv_compPS {f g : PowerSeries ℚ} (hg0 : coeff 0 g = 0) :
    derivative ℚ (compPS f g) = compPS (derivative ℚ f) g * derivative ℚ g := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (compPS (derivative ℚ f) g) * coeff j (derivative ℚ g))]
  simp only [compPS, coeff_mk]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, mul_zero, add_zero]
  rw [Finset.sum_mul]
  have hL : ∑ k ∈ Finset.range (n + 1), coeff (k + 1) f * coeff (n + 1) (g ^ (k + 1)) * ((n : ℚ) + 1) =
      ∑ k ∈ Finset.range (n + 1),
        coeff k (derivative ℚ f) * coeff n (g ^ k * derivative ℚ g) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd := congrArg (coeff n) (deriv_pow g k)
    rw [PowerSeries.coeff_derivative, mul_assoc, coeff_C_mul] at hd
    rw [PowerSeries.coeff_derivative]
    calc coeff (k + 1) f * coeff (n + 1) (g ^ (k + 1)) * ((n : ℚ) + 1)
        = coeff (k + 1) f * (coeff (n + 1) (g ^ (k + 1)) * ((n : ℚ) + 1)) := by ring
      _ = coeff (k + 1) f * (((k + 1 : ℕ) : ℚ) * coeff n (g ^ k * derivative ℚ g)) := by rw [hd]
      _ = coeff (k + 1) f * ((k : ℚ) + 1) * coeff n (g ^ k * derivative ℚ g) := by push_cast; ring
  rw [hL]
  -- Pad inner sum on RHS to range (n + 1) and swap sums
  have hR : ∑ i ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (i + 1), coeff k (derivative ℚ f) * coeff i (g ^ k)) *
        coeff (n - i) (derivative ℚ g) =
      ∑ i ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1), coeff k (derivative ℚ f) * coeff i (g ^ k)) *
        coeff (n - i) (derivative ℚ g) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hi; omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [coeff_pow_eq_zero_of_lt hg0 (by omega), mul_zero]
  rw [hR]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (g ^ k) * coeff j (derivative ℚ g)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Integrality predicate on `PowerSeries ℚ`: every coefficient is an integer. -/
private def IsIntPS (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ m : ℤ, coeff n f = (m : ℚ)

/-- `1 + 30 * X * ℤ⟦X⟧` predicate: constant term is `1`, and every higher coefficient is a multiple of `30`. -/
private def IsOneMod30PS (f : PowerSeries ℚ) : Prop :=
  coeff 0 f = 1 ∧ ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, coeff n f = 30 * (m : ℚ)

private lemma isIntPS_C_int (m : ℤ) : IsIntPS (C (m : ℚ)) := fun n => by
  cases n with
  | zero => exact ⟨m, by simp⟩
  | succ _ => exact ⟨0, by rw [PowerSeries.coeff_C]; simp⟩

private lemma isIntPS_X : IsIntPS (X : PowerSeries ℚ) := fun n => by
  by_cases h : n = 1
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [PowerSeries.coeff_X, h]⟩

private lemma isIntPS_add {f g : PowerSeries ℚ} (hf : IsIntPS f) (hg : IsIntPS g) : IsIntPS (f + g) := fun n => by
  obtain ⟨a, ha⟩ := hf n; obtain ⟨b, hb⟩ := hg n
  exact ⟨a + b, by simp [ha, hb]⟩

private lemma isIntPS_sub {f g : PowerSeries ℚ} (hf : IsIntPS f) (hg : IsIntPS g) : IsIntPS (f - g) := fun n => by
  obtain ⟨a, ha⟩ := hf n; obtain ⟨b, hb⟩ := hg n
  exact ⟨a - b, by simp [ha, hb]⟩

private lemma isIntPS_neg {f : PowerSeries ℚ} (hf : IsIntPS f) : IsIntPS (-f) := fun n => by
  obtain ⟨a, ha⟩ := hf n
  exact ⟨-a, by simp [ha]⟩

private lemma isIntPS_mul {f g : PowerSeries ℚ} (hf : IsIntPS f) (hg : IsIntPS g) : IsIntPS (f * g) := fun n => by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  have hterm : ∀ i : ℕ, ∃ m : ℤ, coeff i f * coeff (n - i) g = (m : ℚ) := fun i => by
    obtain ⟨a, ha⟩ := hf i; obtain ⟨b, hb⟩ := hg (n - i)
    exact ⟨a * b, by rw [ha, hb]; push_cast; rfl⟩
  choose m hm using hterm
  refine ⟨∑ i ∈ Finset.range (n + 1), m i, ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun i _ => hm i

private lemma isIntPS_pow {f : PowerSeries ℚ} (hf : IsIntPS f) (k : ℕ) : IsIntPS (f ^ k) := by
  induction k with
  | zero => exact isIntPS_C_int 1
  | succ k ih => rw [pow_succ]; exact isIntPS_mul ih hf

private lemma isIntPS_inv_of_const_one {f g : PowerSeries ℚ} (hf : IsIntPS f) (hf0 : coeff 0 f = 1)
    (hfg : f * g = 1) : IsIntPS g := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 := congrArg (coeff n) hfg
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)] at h0
    cases n with
    | zero =>
      simp only [Finset.sum_range_one, Nat.sub_zero, hf0, one_mul, PowerSeries.coeff_zero_one] at h0
      exact ⟨1, by simpa using h0⟩
    | succ m =>
      rw [Finset.sum_range_succ', hf0, one_mul, Nat.sub_zero] at h0
      simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h0
      have hterm : ∀ i ∈ Finset.range (m + 1), ∃ a : ℤ, coeff (i + 1) f * coeff (m + 1 - (i + 1)) g = (a : ℚ) := by
        intro i hi
        have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
        obtain ⟨a, ha⟩ := hf (i + 1)
        obtain ⟨b, hb⟩ := ih (m + 1 - (i + 1)) (by omega)
        exact ⟨a * b, by rw [ha, hb]; push_cast; rfl⟩
      have hsum : ∃ S : ℤ, ∑ i ∈ Finset.range (m + 1), coeff (i + 1) f * coeff (m + 1 - (i + 1)) g = (S : ℚ) := by
        classical
        have : ∀ i : ℕ, ∃ a : ℤ, (if i < m + 1 then coeff (i + 1) f * coeff (m + 1 - (i + 1)) g else 0) = (a : ℚ) := by
          intro i
          by_cases hi : i < m + 1
          · rw [if_pos hi]; exact hterm i (Finset.mem_range.mpr hi)
          · rw [if_neg hi]; exact ⟨0, by simp⟩
        choose a ha using this
        refine ⟨∑ i ∈ Finset.range (m + 1), a i, ?_⟩
        push_cast
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt := Finset.mem_range.mp hi
        have h := ha i
        rw [if_pos hlt] at h
        simpa [Nat.succ_sub_succ_eq_sub] using h
      obtain ⟨S, hS⟩ := hsum
      refine ⟨-S, ?_⟩
      push_cast; linarith

private lemma isOneMod30PS_comp {f g : PowerSeries ℚ} (hf : IsOneMod30PS f)
    (hg : IsIntPS g) (hg0 : coeff 0 g = 0) : IsOneMod30PS (compPS f g) := by
  refine ⟨by rw [compPS_zero_coeff hg0, hf.1], fun n hn => ?_⟩
  simp only [compPS, coeff_mk]
  have hnr : n + 1 = n + 1 := rfl
  cases n with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, mul_zero, add_zero]
    have hterm : ∀ k : ℕ, ∃ a : ℤ, coeff (k + 1) f * coeff (m + 1) (g ^ (k + 1)) = 30 * (a : ℚ) := by
      intro k
      obtain ⟨a, ha⟩ := hf.2 (k + 1) (by omega)
      obtain ⟨b, hb⟩ := isIntPS_pow hg (k + 1) (m + 1)
      exact ⟨a * b, by rw [ha, hb]; push_cast; ring⟩
    choose a ha using hterm
    refine ⟨∑ k ∈ Finset.range (m + 1), a k, ?_⟩
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => ha k

private lemma isOneMod30PS_mul {f g : PowerSeries ℚ} (hf : IsOneMod30PS f) (hg : IsOneMod30PS g) :
    IsOneMod30PS (f * g) := by
  refine ⟨by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hf.1, hg.1, one_mul],
    fun n hn => ?_⟩
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  cases n with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_zero, Nat.sub_self,
      hf.1, hg.1, one_mul, mul_one]
    obtain ⟨a, ha⟩ := hg.2 (m + 1) (by omega)
    obtain ⟨b, hb⟩ := hf.2 (m + 1) (by omega)
    have hmid : ∀ k : ℕ, ∃ c : ℤ,
        (if k < m then coeff (k + 1) f * coeff (m + 1 - (k + 1)) g else 0) = 30 * (c : ℚ) := by
      intro k
      by_cases hk : k < m
      · rw [if_pos hk]
        obtain ⟨x, hx⟩ := hf.2 (k + 1) (by omega)
        obtain ⟨y, hy⟩ := hg.2 (m + 1 - (k + 1)) (by omega)
        exact ⟨30 * x * y, by rw [hx, hy]; push_cast; ring⟩
      · rw [if_neg hk]; exact ⟨0, by simp⟩
    choose c hc using hmid
    refine ⟨(∑ k ∈ Finset.range m, c k) + a + b, ?_⟩
    have hsum : ∑ k ∈ Finset.range m, coeff (k + 1) f * coeff (m + 1 - (k + 1)) g =
        30 * ∑ k ∈ Finset.range m, (c k : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simpa [if_pos (Finset.mem_range.mp hk)] using hc k
    rw [hsum, ha, hb]
    push_cast; ring

/-! ### Part 4: Constructing the hypergeometric solution and proving `odeX A_cand = 0` -/

/-- Rescaled differential operator in `x = v / 16`:
`(-300 + 11340*X)*A + d/dX ((10*X - 999*X^2 + 11664*X^3) * A')`. -/
private noncomputable def odeX (A : PowerSeries ℚ) : PowerSeries ℚ :=
  (-300 + 11340 * X) * A +
    derivative ℚ ((10 * X - 999 * X ^ 2 + 11664 * X ^ 3) * derivative ℚ A)

/-- Uniqueness of solution to `odeX A = 0` with `coeff 0 A = 1`. -/
private lemma odeX_unique {A₁ A₂ : PowerSeries ℚ}
    (h0 : coeff 0 A₁ = coeff 0 A₂) (h1 : odeX A₁ = 0) (h2 : odeX A₂ = 0) : A₁ = A₂ := by
  let D := A₁ - A₂
  have hD0 : coeff 0 D = 0 := by dsimp only [D]; rw [map_sub, h0, sub_self]
  have hDode : odeX D = 0 := by
    unfold odeX at h1 h2 ⊢
    dsimp only [D]
    rw [mul_sub, map_sub, mul_sub, map_sub]
    linear_combination h1 - h2
  have hXmul : ∀ (k : ℕ) (f : PowerSeries ℚ) (r : ℕ),
      coeff r (X ^ k * f) = if k ≤ r then coeff (r - k) f else 0 := by
    intro k f
    induction k with
    | zero => intro r; simp
    | succ k ihk =>
      intro r
      rw [pow_succ', mul_assoc]
      cases r with
      | zero => simp
      | succ r' =>
        rw [PowerSeries.coeff_succ_X_mul, ihk r']
        by_cases h : k ≤ r'
        · rw [if_pos h, if_pos (by omega), show r' + 1 - (k + 1) = r' - k by omega]
        · rw [if_neg h, if_neg (by omega)]
  have hcoeff : ∀ n : ℕ, coeff n D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hD0
      | succ m =>
        have hm := congrArg (coeff m) hDode
        rw [map_zero] at hm
        unfold odeX at hm
        rw [map_add, PowerSeries.coeff_derivative] at hm
        have hP0 : coeff m ((-300 + 11340 * X) * D) =
            -300 * coeff m D + 11340 * (if m = 0 then 0 else coeff (m - 1) D) := by
          have : (-300 + 11340 * X) * D = C (-300) * D + C 11340 * (X * D) := by
            simp only [map_neg, show (C 300 : PowerSeries ℚ) = 300 from rfl,
              show (C 11340 : PowerSeries ℚ) = 11340 from rfl]; ring
          rw [this, map_add, coeff_C_mul, coeff_C_mul]
          cases m with
          | zero => simp
          | succ r => simp [PowerSeries.coeff_succ_X_mul]
        have hP2 : coeff (m + 1) ((10 * X - 999 * X ^ 2 + 11664 * X ^ 3) * derivative ℚ D) =
            10 * coeff m (derivative ℚ D) -
            999 * (if 2 ≤ m + 1 then coeff (m + 1 - 2) (derivative ℚ D) else 0) +
            11664 * (if 3 ≤ m + 1 then coeff (m + 1 - 3) (derivative ℚ D) else 0) := by
          have : (10 * X - 999 * X ^ 2 + 11664 * X ^ 3) * derivative ℚ D =
              C 10 * (X ^ 1 * derivative ℚ D) - C 999 * (X ^ 2 * derivative ℚ D) +
              C 11664 * (X ^ 3 * derivative ℚ D) := by
            simp only [show (C 10 : PowerSeries ℚ) = 10 from rfl,
              show (C 999 : PowerSeries ℚ) = 999 from rfl,
              show (C 11664 : PowerSeries ℚ) = 11664 from rfl]; ring
          rw [this, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
              hXmul 1, hXmul 2, hXmul 3]
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [hP0, hP2] at hm
        have hm0 : coeff m D = 0 := ih m (by omega)
        have hm1 : (if m = 0 then 0 else coeff (m - 1) D) = 0 := by
          split_ifs with h
          · rfl
          · exact ih (m - 1) (by omega)
        have hd1 : (if 2 ≤ m + 1 then coeff (m + 1 - 2) (derivative ℚ D) else 0) = 0 := by
          split_ifs with h
          · rw [PowerSeries.coeff_derivative, ih (m + 1 - 2 + 1) (by omega), zero_mul]
          · rfl
        have hd2 : (if 3 ≤ m + 1 then coeff (m + 1 - 3) (derivative ℚ D) else 0) = 0 := by
          split_ifs with h
          · rw [PowerSeries.coeff_derivative, ih (m + 1 - 3 + 1) (by omega), zero_mul]
          · rfl
        rw [hm0, hm1, hd1, hd2, PowerSeries.coeff_derivative] at hm
        have hm_pos : ((m : ℚ) + 1) ≠ 0 := by positivity
        have hmul0 : 10 * (coeff (m + 1) D * ((m : ℚ) + 1)) * ((m : ℚ) + 1) = 0 := by linarith
        have h1 : coeff (m + 1) D * (10 * ((m : ℚ) + 1) * ((m : ℚ) + 1)) = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_right (by positivity)
  exact sub_eq_zero.mp (PowerSeries.ext fun n => by simpa [D] using hcoeff n)

/-- Rescaling `T(v)` to `A(x) = ∑ (16^n * [v^n] T) x^n` maps `odeA318496 T = 0` to `odeX A = 0`. -/
private lemma odeX_rescale {T : PowerSeries ℚ} (hode : odeA318496 T = 0) :
    odeX (PowerSeries.mk fun n => coeff n T * 16 ^ n) = 0 := by
  let A : PowerSeries ℚ := PowerSeries.mk fun n => coeff n T * 16 ^ n
  have h16 : ∀ n : ℕ, coeff n A = coeff n T * 16 ^ n := fun n => by simp [A]
  ext m
  have hm := congrArg (coeff m) hode
  rw [map_zero] at hm
  unfold odeA318496 at hm
  unfold odeX
  rw [map_add, PowerSeries.coeff_derivative] at hm ⊢
  have hXmul : ∀ (k : ℕ) (f : PowerSeries ℚ) (r : ℕ),
      coeff r (X ^ k * f) = if k ≤ r then coeff (r - k) f else 0 := by
    intro k f r
    induction k generalizing r with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', mul_assoc]
      cases r with
      | zero => simp
      | succ r' =>
        rw [PowerSeries.coeff_succ_X_mul, ihk r']
        by_cases h : k ≤ r'
        · rw [if_pos h, if_pos (by omega), show r' + 1 - (k + 1) = r' - k by omega]
        · rw [if_neg h, if_neg (by omega)]
  -- Expand LHS of hm (in T) and goal (in A)
  have hT_P0 : 15 * (189 * X - 80) * T = C (-1200) * T + C 2835 * (X ^ 1 * T) := by
    simp only [map_neg, show (C 1200 : PowerSeries ℚ) = 1200 from rfl,
      show (C 2835 : PowerSeries ℚ) = 2835 from rfl]; ring
  have hT_P2 : 4 * X * (27 * X - 5) * (27 * X - 32) * derivative ℚ T =
      C 640 * (X ^ 1 * derivative ℚ T) - C 3996 * (X ^ 2 * derivative ℚ T) +
      C 2916 * (X ^ 3 * derivative ℚ T) := by
    simp only [show (C 640 : PowerSeries ℚ) = 640 from rfl,
      show (C 3996 : PowerSeries ℚ) = 3996 from rfl,
      show (C 2916 : PowerSeries ℚ) = 2916 from rfl]; ring
  have hA_P0 : (-300 + 11340 * X) * A = C (-300) * A + C 11340 * (X ^ 1 * A) := by
    simp only [map_neg, show (C 300 : PowerSeries ℚ) = 300 from rfl,
      show (C 11340 : PowerSeries ℚ) = 11340 from rfl]; ring
  have hA_P2 : (10 * X - 999 * X ^ 2 + 11664 * X ^ 3) * derivative ℚ A =
      C 10 * (X ^ 1 * derivative ℚ A) - C 999 * (X ^ 2 * derivative ℚ A) +
      C 11664 * (X ^ 3 * derivative ℚ A) := by
    simp only [show (C 10 : PowerSeries ℚ) = 10 from rfl,
      show (C 999 : PowerSeries ℚ) = 999 from rfl,
      show (C 11664 : PowerSeries ℚ) = 11664 from rfl]; ring
  rw [hT_P0, hT_P2] at hm
  rw [hA_P0, hA_P2, map_zero]
  simp only [map_add, map_sub, coeff_C_mul, hXmul, PowerSeries.coeff_derivative, h16] at hm ⊢
  simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel] at hm ⊢
  have hpow1 : (16 : ℚ) ^ (m + 1) = 16 * 16 ^ m := by ring
  cases m with
  | zero =>
    simp only [Nat.not_le_of_lt (by omega : 0 < 1), Nat.not_le_of_lt (by omega : 1 < 2),
      Nat.not_le_of_lt (by omega : 1 < 3), ↓reduceIte, mul_zero, add_zero, sub_zero,
      Nat.cast_zero, zero_add, pow_zero, pow_one] at hm ⊢
    linarith
  | succ r =>
    cases r with
    | zero =>
      simp only [show 1 ≤ 1 by omega, show 2 ≤ 2 by omega, Nat.not_le_of_lt (by omega : 2 < 3),
        ↓reduceIte, mul_zero, add_zero, Nat.sub_self, zero_add, Nat.cast_zero, Nat.cast_one] at hm ⊢
      norm_num at hm ⊢
      linarith
    | succ s =>
      simp only [show 1 ≤ s + 2 by omega, show 2 ≤ s + 3 by omega, show 3 ≤ s + 3 by omega,
        ↓reduceIte, show s + 2 - 1 = s + 1 by omega, show s + 3 - 2 = s + 1 by omega,
        show s + 3 - 3 = s by omega] at hm ⊢
      have hscale : 4 * (coeff (s + 2) T * 16 ^ (s + 2) * (-300) +
          11340 * (coeff (s + 1) T * 16 ^ (s + 1)) +
          (10 * (coeff (s + 3) T * 16 ^ (s + 3) * (((s + 2 : ℕ) : ℚ) + 1)) -
            999 * (coeff (s + 2) T * 16 ^ (s + 2) * (((s + 1 : ℕ) : ℚ) + 1)) +
            11664 * (coeff (s + 1) T * 16 ^ (s + 1) * ((s : ℚ) + 1))) *
            (((s + 2 : ℕ) : ℚ) + 1)) =
        16 ^ (s + 2) * (-1200 * coeff (s + 2) T + 2835 * coeff (s + 1) T +
          (640 * (coeff (s + 3) T * (((s + 2 : ℕ) : ℚ) + 1)) -
            3996 * (coeff (s + 2) T * (((s + 1 : ℕ) : ℚ) + 1)) +
            2916 * (coeff (s + 1) T * ((s : ℚ) + 1))) * (((s + 2 : ℕ) : ℚ) + 1)) := by
        have hp1 : (16 : ℚ) ^ (s + 3) = 16 * 16 ^ (s + 2) := by ring
        have hp2 : (16 : ℚ) ^ (s + 2) = 16 * 16 ^ (s + 1) := by ring
        rw [hp1, hp2]; ring
      rw [hm, mul_zero] at hscale
      linear_combination hscale / 4

/-- Base power series `W0(y) = (1 - 120*y)^(-1/4) = ∑ bCoeff(k) y^k`. -/
private noncomputable def W0_ps : PowerSeries ℚ := PowerSeries.mk bCoeff

/-- Base hypergeometric series `F0(t) = 2F1(1/12, 5/12; 1; 1728*t) = ∑ cCoeff(m) t^m`. -/
private noncomputable def F0_ps : PowerSeries ℚ := PowerSeries.mk cCoeff

private lemma W0_ode : (1 - 120 * X) * derivative ℚ W0_ps = 30 * W0_ps := by
  ext k
  have h1 : (1 - 120 * X) * derivative ℚ W0_ps =
      derivative ℚ W0_ps - C 120 * (X * derivative ℚ W0_ps) := by
    simp only [show (C 120 : PowerSeries ℚ) = 120 from rfl]; ring
  rw [h1, map_sub, coeff_C_mul, show (30 * W0_ps : PowerSeries ℚ) = C 30 * W0_ps from rfl, coeff_C_mul]
  cases k with
  | zero =>
    simp only [PowerSeries.coeff_derivative, W0_ps, coeff_mk, coeff_zero_X_mul, mul_zero, sub_zero,
      Nat.cast_zero, zero_add, mul_one]
    have h := bCoeff_succ 0
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, mul_zero] at h
    linarith
  | succ k =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, W0_ps, coeff_mk]
    have h := bCoeff_succ (k + 1)
    push_cast at h ⊢
    linarith

private lemma F0_ode :
    X * (1 - 1728 * X) * derivative ℚ (derivative ℚ F0_ps) +
    (1 - 2592 * X) * derivative ℚ F0_ps - 60 * F0_ps = 0 := by
  ext m
  have h1 : X * (1 - 1728 * X) * derivative ℚ (derivative ℚ F0_ps) =
      X * derivative ℚ (derivative ℚ F0_ps) - C 1728 * (X * (X * derivative ℚ (derivative ℚ F0_ps))) := by
    simp only [show (C 1728 : PowerSeries ℚ) = 1728 from rfl]; ring
  have h2 : (1 - 2592 * X) * derivative ℚ F0_ps =
      derivative ℚ F0_ps - C 2592 * (X * derivative ℚ F0_ps) := by
    simp only [show (C 2592 : PowerSeries ℚ) = 2592 from rfl]; ring
  have h3 : (60 * F0_ps : PowerSeries ℚ) = C 60 * F0_ps := rfl
  rw [h1, h2, h3, map_zero, map_sub, map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  cases m with
  | zero =>
    simp only [coeff_zero_X_mul, mul_zero, sub_zero, zero_add, PowerSeries.coeff_derivative,
      F0_ps, coeff_mk, Nat.cast_zero, zero_add, mul_one]
    have h := cCoeff_succ 0
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, one_mul, mul_zero] at h
    linarith
  | succ m =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, F0_ps, coeff_mk]
    cases m with
    | zero =>
      simp only [coeff_zero_X_mul, mul_zero, sub_zero]
      have h0 := cCoeff_succ 0
      have h1' := cCoeff_succ 1
      norm_num at h0 h1' ⊢
      linarith
    | succ r =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_mk]
      have hr := cCoeff_succ (r + 2)
      have hr1 : ((r + 2 + 1 : ℕ) : ℚ) = (r : ℚ) + 3 := by push_cast; ring
      have hr2 : ((r + 2 : ℕ) : ℚ) = (r : ℚ) + 2 := by push_cast; ring
      rw [hr1, hr2] at hr
      push_cast
      linear_combination hr

/-- Helper: `derivative ℚ (X ^ (m + 1))` for explicit polynomial differentiation. -/
private lemma deriv_X_pow_nat (m : ℕ) :
    derivative ℚ ((X : PowerSeries ℚ) ^ (m + 1)) = C ((m + 1 : ℕ) : ℚ) * X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, derivative_X]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- Abstract algebraic assembly: given all derivative/polynomial identities, `odeX (W * H) = 0`. -/
private lemma odeX_assembly
    (Q_ps Qinv P2_ps P0_ps Fdz_ps Nz_ps R_ps z_ps W_ps H_ps H1_ps H2_ps : PowerSeries ℚ)
    (hP2_eq : P2_ps = 10 * X - 999 * X ^ 2 + 11664 * X ^ 3)
    (hP0_eq : P0_ps = -300 + 11340 * X)
    (hNz_def : Nz_ps = -P2_ps * Fdz_ps)
    (hz_def : z_ps = Nz_ps * Qinv ^ 3)
    (hQQinv : Q_ps * Qinv = 1)
    (hQ0 : coeff 0 Q_ps = 1)
    (hR0 : coeff 0 R_ps = 1)
    (hP2_ne : P2_ps ≠ 0)
    (hW_ode : 4 * Q_ps * derivative ℚ W_ps = -derivative ℚ Q_ps * W_ps)
    (hW_ode2 : 16 * Q_ps ^ 2 * derivative ℚ (derivative ℚ W_ps) =
      (5 * (derivative ℚ Q_ps) ^ 2 - 4 * Q_ps * derivative ℚ (derivative ℚ Q_ps)) * W_ps)
    (hz_deriv : derivative ℚ z_ps = -30 * Fdz_ps * R_ps * Qinv ^ 4)
    (hM_eq : Q_ps ^ 3 - 1728 * Nz_ps = R_ps ^ 2)
    (hH_ode : Nz_ps * R_ps ^ 2 * H2_ps + Q_ps ^ 3 * (Q_ps ^ 3 - 2592 * Nz_ps) * H1_ps -
      60 * Q_ps ^ 6 * H_ps = 0)
    (hid_H : P2_ps * (5 * (derivative ℚ Q_ps) ^ 2 - 4 * Q_ps * derivative ℚ (derivative ℚ Q_ps)) -
      4 * derivative ℚ P2_ps * Q_ps * derivative ℚ Q_ps + 16 * P0_ps * Q_ps ^ 2 - 864000 * Fdz_ps = 0)
    (hid_H1 : -3 * P2_ps * derivative ℚ Q_ps * R_ps + 2 * P2_ps * Q_ps * derivative ℚ R_ps +
      51840 * Nz_ps = 0)
    (hP2_z' : P2_ps * derivative ℚ z_ps = 30 * z_ps * R_ps * Qinv)
    (hP2_z'' : P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps =
      30 * derivative ℚ z_ps * R_ps * Qinv + 30 * z_ps * derivative ℚ R_ps * Qinv -
      30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps)
    (hH' : derivative ℚ H_ps = H1_ps * derivative ℚ z_ps)
    (hH1' : derivative ℚ H1_ps = H2_ps * derivative ℚ z_ps) :
    odeX (W_ps * H_ps) = 0 := by
  let A_ps := W_ps * H_ps
  have hunit : IsUnit (16 * Q_ps ^ 2 * R_ps ^ 2) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    have : coeff 0 (16 * Q_ps ^ 2 * R_ps ^ 2) = 16 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_pow, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hQ0, hR0,
        show coeff 0 (16 : PowerSeries ℚ) = 16 from by
          rw [show (16 : PowerSeries ℚ) = C 16 from rfl, coeff_zero_C]]
      norm_num
    rw [this]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hzero : 16 * Q_ps ^ 2 * R_ps ^ 2 * odeX A_ps = 0 := by
    have hexp : odeX A_ps =
        (P2_ps * derivative ℚ (derivative ℚ W_ps) + derivative ℚ P2_ps * derivative ℚ W_ps + P0_ps * W_ps) * H_ps +
        (2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps +
          W_ps * (P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps)) * H1_ps +
        W_ps * P2_ps * (derivative ℚ z_ps) ^ 2 * H2_ps := by
      unfold odeX
      rw [← hP0_eq, ← hP2_eq]
      have hA' : derivative ℚ A_ps = derivative ℚ W_ps * H_ps + W_ps * (H1_ps * derivative ℚ z_ps) := by
        dsimp only [A_ps]; rw [Derivation.leibniz, hH']; simp only [smul_eq_mul]; ring
      have hA'' : derivative ℚ (derivative ℚ A_ps) =
          derivative ℚ (derivative ℚ W_ps) * H_ps +
          2 * derivative ℚ W_ps * H1_ps * derivative ℚ z_ps +
          W_ps * (H2_ps * (derivative ℚ z_ps) ^ 2 + H1_ps * derivative ℚ (derivative ℚ z_ps)) := by
        rw [hA', map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hH', hH1']
        simp only [smul_eq_mul]; ring
      rw [Derivation.leibniz, hA'', hA']
      simp only [smul_eq_mul]; dsimp only [A_ps]; ring
    rw [hexp]
    have hP2_z'2 : P2_ps * (derivative ℚ z_ps) ^ 2 = -900 * Fdz_ps * Qinv ^ 8 * (Nz_ps * R_ps ^ 2) := by
      rw [hz_deriv, hNz_def]; ring
    have hH2_elim : P2_ps * (derivative ℚ z_ps) ^ 2 * H2_ps =
        -900 * Fdz_ps * Qinv ^ 2 * (60 * H_ps - (1 - 2592 * z_ps) * H1_ps) := by
      rw [hP2_z'2, mul_assoc]
      have hsub : Nz_ps * R_ps ^ 2 * H2_ps = 60 * Q_ps ^ 6 * H_ps - Q_ps ^ 3 * (Q_ps ^ 3 - 2592 * Nz_ps) * H1_ps := by
        linear_combination hH_ode
      rw [hsub]
      have hQ6 : Q_ps ^ 6 * Qinv ^ 8 = Qinv ^ 2 := by
        calc Q_ps ^ 6 * Qinv ^ 8 = (Q_ps * Qinv) ^ 6 * Qinv ^ 2 := by ring
          _ = Qinv ^ 2 := by rw [hQQinv]; ring
      have hQ3z : Q_ps ^ 3 * Nz_ps * Qinv ^ 8 = z_ps * Qinv ^ 2 := by
        rw [hz_def]
        calc Q_ps ^ 3 * Nz_ps * Qinv ^ 8 = (Q_ps * Qinv) ^ 3 * (Nz_ps * Qinv ^ 3) * Qinv ^ 2 := by ring
          _ = Nz_ps * Qinv ^ 3 * Qinv ^ 2 := by rw [hQQinv]; ring
      calc -900 * Fdz_ps * Qinv ^ 8 * (60 * Q_ps ^ 6 * H_ps - Q_ps ^ 3 * (Q_ps ^ 3 - 2592 * Nz_ps) * H1_ps)
          = -900 * Fdz_ps * (60 * (Q_ps ^ 6 * Qinv ^ 8) * H_ps -
              ((Q_ps ^ 6 * Qinv ^ 8) - 2592 * (Q_ps ^ 3 * Nz_ps * Qinv ^ 8)) * H1_ps) := by ring
        _ = -900 * Fdz_ps * Qinv ^ 2 * (60 * H_ps - (1 - 2592 * z_ps) * H1_ps) := by
            rw [hQ6, hQ3z]; ring
    have hterm_H : 16 * Q_ps ^ 2 *
        ((P2_ps * derivative ℚ (derivative ℚ W_ps) + derivative ℚ P2_ps * derivative ℚ W_ps + P0_ps * W_ps) +
          W_ps * (-900 * Fdz_ps * Qinv ^ 2 * 60)) = 0 := by
      have hQQ2 : Q_ps ^ 2 * Qinv ^ 2 = 1 := by
        calc Q_ps ^ 2 * Qinv ^ 2 = (Q_ps * Qinv) ^ 2 := by ring
          _ = 1 := by rw [hQQinv]; ring
      calc 16 * Q_ps ^ 2 *
            ((P2_ps * derivative ℚ (derivative ℚ W_ps) + derivative ℚ P2_ps * derivative ℚ W_ps + P0_ps * W_ps) +
              W_ps * (-900 * Fdz_ps * Qinv ^ 2 * 60))
          = P2_ps * (16 * Q_ps ^ 2 * derivative ℚ (derivative ℚ W_ps)) +
            4 * derivative ℚ P2_ps * Q_ps * (4 * Q_ps * derivative ℚ W_ps) +
            16 * P0_ps * Q_ps ^ 2 * W_ps - 864000 * Fdz_ps * (Q_ps ^ 2 * Qinv ^ 2) * W_ps := by ring
        _ = (P2_ps * (5 * (derivative ℚ Q_ps) ^ 2 - 4 * Q_ps * derivative ℚ (derivative ℚ Q_ps)) -
             4 * derivative ℚ P2_ps * Q_ps * derivative ℚ Q_ps +
             16 * P0_ps * Q_ps ^ 2 - 864000 * Fdz_ps) * W_ps := by
            rw [hW_ode2, hW_ode, hQQ2]; ring
        _ = 0 := by rw [hid_H, zero_mul]
    have hterm_H1 : 16 * Q_ps ^ 2 * R_ps ^ 2 *
        ((2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps +
          W_ps * (P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps)) +
          W_ps * (900 * Fdz_ps * Qinv ^ 2 * (1 - 2592 * z_ps))) = 0 := by
      rw [hP2_z'']
      have hstep1 : 30 * derivative ℚ z_ps * R_ps * Qinv +
          900 * Fdz_ps * Qinv ^ 2 * (1 - 2592 * z_ps) =
          -777600 * Fdz_ps * z_ps * Qinv ^ 2 := by
        rw [hz_deriv]
        have hR2 : R_ps ^ 2 * Qinv ^ 5 = Qinv ^ 2 - 1728 * z_ps * Qinv ^ 2 := by
          rw [← hM_eq, hz_def]
          calc (Q_ps ^ 3 - 1728 * Nz_ps) * Qinv ^ 5
              = (Q_ps * Qinv) ^ 3 * Qinv ^ 2 - 1728 * (Nz_ps * Qinv ^ 3) * Qinv ^ 2 := by ring
            _ = Qinv ^ 2 - 1728 * (Nz_ps * Qinv ^ 3) * Qinv ^ 2 := by rw [hQQinv]; ring
        calc 30 * (-30 * Fdz_ps * R_ps * Qinv ^ 4) * R_ps * Qinv +
              900 * Fdz_ps * Qinv ^ 2 * (1 - 2592 * z_ps)
            = -900 * Fdz_ps * (R_ps ^ 2 * Qinv ^ 5) + 900 * Fdz_ps * Qinv ^ 2 * (1 - 2592 * z_ps) := by ring
          _ = -900 * Fdz_ps * (Qinv ^ 2 - 1728 * z_ps * Qinv ^ 2) +
              900 * Fdz_ps * Qinv ^ 2 * (1 - 2592 * z_ps) := by rw [hR2]
          _ = -777600 * Fdz_ps * z_ps * Qinv ^ 2 := by ring
      have hstep2 : 2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps =
          2 * derivative ℚ W_ps * (30 * z_ps * R_ps * Qinv) := by
        rw [← hP2_z']; ring
      have hinner :
          (2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps +
            W_ps * (30 * derivative ℚ z_ps * R_ps * Qinv + 30 * z_ps * derivative ℚ R_ps * Qinv -
              30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps)) +
            W_ps * (900 * Fdz_ps * Qinv ^ 2 * (1 - 2592 * z_ps)) =
          W_ps * (30 * z_ps * derivative ℚ R_ps * Qinv -
            30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps -
            777600 * Fdz_ps * z_ps * Qinv ^ 2) +
          2 * derivative ℚ W_ps * (30 * z_ps * R_ps * Qinv) := by
        rw [hstep2]
        linear_combination W_ps * hstep1
      rw [hinner]
      have hmulP2 : P2_ps * (16 * Q_ps ^ 2 *
          (W_ps * (30 * z_ps * derivative ℚ R_ps * Qinv -
            30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps -
            777600 * Fdz_ps * z_ps * Qinv ^ 2) +
          2 * derivative ℚ W_ps * (30 * z_ps * R_ps * Qinv))) = 0 := by
        have hQQ1 : Q_ps ^ 2 * Qinv = Q_ps := by
          calc Q_ps ^ 2 * Qinv = Q_ps * (Q_ps * Qinv) := by ring
            _ = Q_ps := by rw [hQQinv, mul_one]
        have hQQ2 : Q_ps ^ 2 * Qinv ^ 2 = 1 := by
          calc Q_ps ^ 2 * Qinv ^ 2 = (Q_ps * Qinv) ^ 2 := by ring
            _ = 1 := by rw [hQQinv]; ring
        have hP2Fdz : P2_ps * Fdz_ps = -Nz_ps := by rw [hNz_def]; ring
        calc P2_ps * (16 * Q_ps ^ 2 *
              (W_ps * (30 * z_ps * derivative ℚ R_ps * Qinv -
                30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps -
                777600 * Fdz_ps * z_ps * Qinv ^ 2) +
              2 * derivative ℚ W_ps * (30 * z_ps * R_ps * Qinv)))
            = 240 * z_ps * (2 * P2_ps * (Q_ps ^ 2 * Qinv) * derivative ℚ R_ps * W_ps -
                2 * P2_ps * (Q_ps ^ 2 * Qinv ^ 2) * R_ps * derivative ℚ Q_ps * W_ps -
                51840 * (P2_ps * Fdz_ps) * (Q_ps ^ 2 * Qinv ^ 2) * W_ps +
                P2_ps * (Q_ps * Qinv) * R_ps * (4 * Q_ps * derivative ℚ W_ps)) := by ring
          _ = 240 * z_ps * W_ps * (-3 * P2_ps * derivative ℚ Q_ps * R_ps +
                2 * P2_ps * Q_ps * derivative ℚ R_ps + 51840 * Nz_ps) := by
              rw [hQQ1, hQQ2, hP2Fdz, hQQinv, hW_ode]; ring
          _ = 0 := by rw [hid_H1, mul_zero]
      have hinner0 := (mul_eq_zero.mp hmulP2).resolve_left hP2_ne
      calc 16 * Q_ps ^ 2 * R_ps ^ 2 *
            (W_ps * (30 * z_ps * derivative ℚ R_ps * Qinv -
              30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps -
              777600 * Fdz_ps * z_ps * Qinv ^ 2) +
            2 * derivative ℚ W_ps * (30 * z_ps * R_ps * Qinv))
          = R_ps ^ 2 * (16 * Q_ps ^ 2 *
            (W_ps * (30 * z_ps * derivative ℚ R_ps * Qinv -
              30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps -
              777600 * Fdz_ps * z_ps * Qinv ^ 2) +
            2 * derivative ℚ W_ps * (30 * z_ps * R_ps * Qinv))) := by ring
        _ = 0 := by rw [hinner0, mul_zero]
    have hreorg :
        16 * Q_ps ^ 2 * R_ps ^ 2 *
          ((P2_ps * derivative ℚ (derivative ℚ W_ps) + derivative ℚ P2_ps * derivative ℚ W_ps + P0_ps * W_ps) * H_ps +
           (2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps +
             W_ps * (P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps)) * H1_ps +
           W_ps * (P2_ps * (derivative ℚ z_ps) ^ 2 * H2_ps)) =
        R_ps ^ 2 * (16 * Q_ps ^ 2 *
          ((P2_ps * derivative ℚ (derivative ℚ W_ps) + derivative ℚ P2_ps * derivative ℚ W_ps + P0_ps * W_ps) +
            W_ps * (-900 * Fdz_ps * Qinv ^ 2 * 60))) * H_ps +
        (16 * Q_ps ^ 2 * R_ps ^ 2 *
          ((2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps +
            W_ps * (P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps)) +
            W_ps * (900 * Fdz_ps * Qinv ^ 2 * (1 - 2592 * z_ps)))) * H1_ps := by
      rw [hH2_elim]; ring
    calc 16 * Q_ps ^ 2 * R_ps ^ 2 *
          ((P2_ps * derivative ℚ (derivative ℚ W_ps) + derivative ℚ P2_ps * derivative ℚ W_ps + P0_ps * W_ps) * H_ps +
           (2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps +
             W_ps * (P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps)) * H1_ps +
           W_ps * P2_ps * (derivative ℚ z_ps) ^ 2 * H2_ps)
        = 16 * Q_ps ^ 2 * R_ps ^ 2 *
          ((P2_ps * derivative ℚ (derivative ℚ W_ps) + derivative ℚ P2_ps * derivative ℚ W_ps + P0_ps * W_ps) * H_ps +
           (2 * P2_ps * derivative ℚ W_ps * derivative ℚ z_ps +
             W_ps * (P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps)) * H1_ps +
           W_ps * (P2_ps * (derivative ℚ z_ps) ^ 2 * H2_ps)) := by ring
      _ = 0 := by rw [hreorg, hterm_H, hterm_H1]; ring
  exact (hunit.mul_right_eq_zero).mp hzero

/-- The explicit hypergeometric candidate `A_cand = W(x) * H(x)` satisfies `odeX A_cand = 0`
AND `IsOneMod30PS A_cand`! -/
private lemma exists_oneMod30_solution :
    ∃ A : PowerSeries ℚ, coeff 0 A = 1 ∧ odeX A = 0 ∧ IsOneMod30PS A := by
  let P_ps : PowerSeries ℚ := X - 27 * X ^ 2 - 1458 * X ^ 3
  let Q_ps : PowerSeries ℚ := 1 - 120 * P_ps
  let P2_ps : PowerSeries ℚ := 10 * X - 999 * X ^ 2 + 11664 * X ^ 3
  let P0_ps : PowerSeries ℚ := -300 + 11340 * X
  let Fdz_ps : PowerSeries ℚ := X ^ 2 * (432 * X - 5) * (27 * X - 2) ^ 4
  let Nz_ps : PowerSeries ℚ := -P2_ps * Fdz_ps
  let R_ps : PowerSeries ℚ :=
    1 - 180 * X + 10260 * X ^ 2 - 612360 * X ^ 3 + 25981560 * X ^ 4 + 68024448 * X ^ 5
  have hP0 : coeff 0 P_ps = 0 := by simp [P_ps]
  have hQ0 : coeff 0 Q_ps = 1 := by
    simp only [Q_ps, show (120 * P_ps : PowerSeries ℚ) = C 120 * P_ps from rfl,
      map_sub, coeff_zero_one, coeff_C_mul, hP0, mul_zero, sub_zero]
  have hQ_unit : IsUnit Q_ps := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hQ0]; exact isUnit_one)
  rcases hQ_unit with ⟨uQ, huQ⟩
  let Qinv : PowerSeries ℚ := (uQ⁻¹ : (PowerSeries ℚ)ˣ)
  have hQQinv : Q_ps * Qinv = 1 := by rw [← huQ]; exact Units.mul_inv uQ
  let z_ps : PowerSeries ℚ := Nz_ps * Qinv ^ 3
  have hz0 : coeff 0 z_ps = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    have hNz0 : constantCoeff Nz_ps = 0 := by
      simp [Nz_ps, P2_ps]
    rw [hNz0, zero_mul]
  let W_ps : PowerSeries ℚ := compPS W0_ps P_ps
  let H_ps : PowerSeries ℚ := compPS F0_ps z_ps
  let H1_ps : PowerSeries ℚ := compPS (derivative ℚ F0_ps) z_ps
  let H2_ps : PowerSeries ℚ := compPS (derivative ℚ (derivative ℚ F0_ps)) z_ps
  let A_ps : PowerSeries ℚ := W_ps * H_ps
  -- 1. Prove IsOneMod30PS A_ps!
  have hP_int : IsIntPS P_ps := by
    dsimp only [P_ps]
    have hX := isIntPS_X
    refine isIntPS_sub (isIntPS_sub hX ?_) ?_
    · exact isIntPS_mul (isIntPS_C_int 27) (isIntPS_pow hX 2)
    · exact isIntPS_mul (isIntPS_C_int 1458) (isIntPS_pow hX 3)
  have hQ_int : IsIntPS Q_ps := isIntPS_sub (isIntPS_C_int 1) (isIntPS_mul (isIntPS_C_int 120) hP_int)
  have hQinv_int : IsIntPS Qinv := isIntPS_inv_of_const_one hQ_int hQ0 hQQinv
  have hNz_int : IsIntPS Nz_ps := by
    dsimp only [Nz_ps, P2_ps, Fdz_ps]
    have hX := isIntPS_X
    have hP2 : IsIntPS (10 * X - 999 * X ^ 2 + 11664 * X ^ 3) :=
      isIntPS_add (isIntPS_sub (isIntPS_mul (isIntPS_C_int 10) hX)
        (isIntPS_mul (isIntPS_C_int 999) (isIntPS_pow hX 2)))
        (isIntPS_mul (isIntPS_C_int 11664) (isIntPS_pow hX 3))
    have hFdz : IsIntPS (X ^ 2 * (432 * X - 5) * (27 * X - 2) ^ 4) :=
      isIntPS_mul (isIntPS_mul (isIntPS_pow hX 2) (isIntPS_sub (isIntPS_mul (isIntPS_C_int 432) hX) (isIntPS_C_int 5)))
        (isIntPS_pow (isIntPS_sub (isIntPS_mul (isIntPS_C_int 27) hX) (isIntPS_C_int 2)) 4)
    exact isIntPS_mul (isIntPS_neg hP2) hFdz
  have hz_int : IsIntPS z_ps := isIntPS_mul hNz_int (isIntPS_pow hQinv_int 3)
  have hW0_30 : IsOneMod30PS W0_ps := ⟨by simp [W0_ps, bCoeff_zero], fun k hk => by simp [W0_ps]; exact bCoeff_mod30 hk⟩
  have hF0_30 : IsOneMod30PS F0_ps := ⟨by simp [F0_ps, cCoeff_zero], fun m hm => by simp [F0_ps]; exact cCoeff_mod30 hm⟩
  have hA_30 : IsOneMod30PS A_ps :=
    isOneMod30PS_mul (isOneMod30PS_comp hW0_30 hP_int hP0) (isOneMod30PS_comp hF0_30 hz_int hz0)
  -- 2. Prove odeX A_ps = 0 using our factored degree-7 and degree-10 polynomial identities!
  have hconst : ∀ (c : ℚ) (f : PowerSeries ℚ), derivative ℚ (C c * f) = C c * derivative ℚ f := by
    intro c f; rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hd2 : derivative ℚ ((X : PowerSeries ℚ) ^ 2) = 2 * X := by
    simpa [show (C 2 : PowerSeries ℚ) = 2 from rfl] using deriv_X_pow_nat 1
  have hd3 : derivative ℚ ((X : PowerSeries ℚ) ^ 3) = 3 * X ^ 2 := by
    simpa [show (C 3 : PowerSeries ℚ) = 3 from rfl] using deriv_X_pow_nat 2
  have hd4 : derivative ℚ ((X : PowerSeries ℚ) ^ 4) = 4 * X ^ 3 := by
    simpa [show (C 4 : PowerSeries ℚ) = 4 from rfl] using deriv_X_pow_nat 3
  have hd5 : derivative ℚ ((X : PowerSeries ℚ) ^ 5) = 5 * X ^ 4 := by
    simpa [show (C 5 : PowerSeries ℚ) = 5 from rfl] using deriv_X_pow_nat 4
  have hQ_exp : Q_ps = 1 - 120 * X + 3240 * X ^ 2 + 174960 * X ^ 3 := by dsimp only [Q_ps, P_ps]; ring
  have hQ' : derivative ℚ Q_ps = -120 + 6480 * X + 524880 * X ^ 2 := by
    rw [hQ_exp]
    have : (1 - 120 * X + 3240 * X ^ 2 + 174960 * X ^ 3 : PowerSeries ℚ) =
        1 - C 120 * X + C 3240 * X ^ 2 + C 174960 * X ^ 3 := by
      simp only [show (C 120 : PowerSeries ℚ) = 120 from rfl,
        show (C 3240 : PowerSeries ℚ) = 3240 from rfl,
        show (C 174960 : PowerSeries ℚ) = 174960 from rfl]
    rw [this, map_add, map_add, map_sub, derivative_one, hconst, hconst, hconst, derivative_X, hd2, hd3]
    simp only [show (C 120 : PowerSeries ℚ) = 120 from rfl,
      show (C 3240 : PowerSeries ℚ) = 3240 from rfl,
      show (C 174960 : PowerSeries ℚ) = 174960 from rfl]; ring
  have hQ'' : derivative ℚ (derivative ℚ Q_ps) = 6480 + 1049760 * X := by
    rw [hQ']
    have : (-120 + 6480 * X + 524880 * X ^ 2 : PowerSeries ℚ) =
        C (-120) + C 6480 * X + C 524880 * X ^ 2 := by
      simp only [map_neg, show (C 120 : PowerSeries ℚ) = 120 from rfl,
        show (C 6480 : PowerSeries ℚ) = 6480 from rfl,
        show (C 524880 : PowerSeries ℚ) = 524880 from rfl]
    rw [this, map_add, map_add, derivative_C, hconst, hconst, derivative_X, hd2]
    simp only [show (C 6480 : PowerSeries ℚ) = 6480 from rfl,
      show (C 524880 : PowerSeries ℚ) = 524880 from rfl]; ring
  have hP2' : derivative ℚ P2_ps = 10 - 1998 * X + 34992 * X ^ 2 := by
    dsimp only [P2_ps]
    have : (10 * X - 999 * X ^ 2 + 11664 * X ^ 3 : PowerSeries ℚ) =
        C 10 * X - C 999 * X ^ 2 + C 11664 * X ^ 3 := by
      simp only [show (C 10 : PowerSeries ℚ) = 10 from rfl,
        show (C 999 : PowerSeries ℚ) = 999 from rfl,
        show (C 11664 : PowerSeries ℚ) = 11664 from rfl]
    rw [this, map_add, map_sub, hconst, hconst, hconst, derivative_X, hd2, hd3]
    simp only [show (C 10 : PowerSeries ℚ) = 10 from rfl,
      show (C 999 : PowerSeries ℚ) = 999 from rfl,
      show (C 11664 : PowerSeries ℚ) = 11664 from rfl]; ring
  have hR' : derivative ℚ R_ps =
      -180 + 20520 * X - 1837080 * X ^ 2 + 103926240 * X ^ 3 + 340122240 * X ^ 4 := by
    dsimp only [R_ps]
    have : (1 - 180 * X + 10260 * X ^ 2 - 612360 * X ^ 3 + 25981560 * X ^ 4 + 68024448 * X ^ 5 : PowerSeries ℚ) =
        1 - C 180 * X + C 10260 * X ^ 2 - C 612360 * X ^ 3 + C 25981560 * X ^ 4 + C 68024448 * X ^ 5 := by
      simp only [show (C 180 : PowerSeries ℚ) = 180 from rfl,
        show (C 10260 : PowerSeries ℚ) = 10260 from rfl,
        show (C 612360 : PowerSeries ℚ) = 612360 from rfl,
        show (C 25981560 : PowerSeries ℚ) = 25981560 from rfl,
        show (C 68024448 : PowerSeries ℚ) = 68024448 from rfl]
    rw [this, map_add, map_add, map_sub, map_add, map_sub, derivative_one,
        hconst, hconst, hconst, hconst, hconst, derivative_X, hd2, hd3, hd4, hd5]
    simp only [show (C 180 : PowerSeries ℚ) = 180 from rfl,
      show (C 10260 : PowerSeries ℚ) = 10260 from rfl,
      show (C 612360 : PowerSeries ℚ) = 612360 from rfl,
      show (C 25981560 : PowerSeries ℚ) = 25981560 from rfl,
      show (C 68024448 : PowerSeries ℚ) = 68024448 from rfl]; ring
  -- Derivative of W_ps: 4 * Q_ps * W_ps' = - Q_ps' * W_ps
  have hW_ode : 4 * Q_ps * derivative ℚ W_ps = -derivative ℚ Q_ps * W_ps := by
    have hcomp_ode : Q_ps * compPS (derivative ℚ W0_ps) P_ps = 30 * W_ps := by
      have h1 := congrArg (fun f => compPS f P_ps) W0_ode
      have hL : compPS ((1 - 120 * X) * derivative ℚ W0_ps) P_ps = Q_ps * compPS (derivative ℚ W0_ps) P_ps := by
        have : (1 - 120 * X) * derivative ℚ W0_ps = derivative ℚ W0_ps - C 120 * (X * derivative ℚ W0_ps) := by
          simp only [show (C 120 : PowerSeries ℚ) = 120 from rfl]; ring
        rw [this, compPS_sub, compPS_C_mul, compPS_X_mul hP0]
        simp only [show (C 120 : PowerSeries ℚ) = 120 from rfl, Q_ps]; ring
      have hR : compPS (30 * W0_ps) P_ps = 30 * W_ps := by
        rw [show (30 * W0_ps : PowerSeries ℚ) = C 30 * W0_ps from rfl, compPS_C_mul]
        rfl
      rw [hL, hR] at h1; exact h1
    have hP' : derivative ℚ Q_ps = -120 * derivative ℚ P_ps := by
      dsimp only [Q_ps]
      rw [show (1 - 120 * P_ps : PowerSeries ℚ) = 1 - C 120 * P_ps from rfl,
        map_sub, derivative_one, hconst]
      simp only [show (C 120 : PowerSeries ℚ) = 120 from rfl]; ring
    rw [deriv_compPS hP0, hP']
    calc 4 * Q_ps * (compPS (derivative ℚ W0_ps) P_ps * derivative ℚ P_ps)
        = 4 * (Q_ps * compPS (derivative ℚ W0_ps) P_ps) * derivative ℚ P_ps := by ring
      _ = 4 * (30 * W_ps) * derivative ℚ P_ps := by rw [hcomp_ode]
      _ = -(-120 * derivative ℚ P_ps) * W_ps := by ring
  -- Second derivative of W_ps: 16 * Q_ps^2 * W_ps'' = (5 * Q_ps'^2 - 4 * Q_ps * Q_ps'') * W_ps
  have hW_ode2 : 16 * Q_ps ^ 2 * derivative ℚ (derivative ℚ W_ps) =
      (5 * (derivative ℚ Q_ps) ^ 2 - 4 * Q_ps * derivative ℚ (derivative ℚ Q_ps)) * W_ps := by
    have hd := congrArg (derivative ℚ) hW_ode
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, map_neg] at hd
    have hd4c : derivative ℚ (4 : PowerSeries ℚ) = 0 := derivative_C
    rw [hd4c] at hd
    simp only [smul_eq_mul, mul_zero, add_zero] at hd
    calc 16 * Q_ps ^ 2 * derivative ℚ (derivative ℚ W_ps)
        = 4 * Q_ps * (4 * Q_ps * derivative ℚ (derivative ℚ W_ps)) := by ring
      _ = 4 * Q_ps * (-derivative ℚ Q_ps * derivative ℚ W_ps -
            derivative ℚ (derivative ℚ Q_ps) * W_ps - 4 * derivative ℚ Q_ps * derivative ℚ W_ps) := by
          congr 1; linear_combination hd
      _ = -5 * derivative ℚ Q_ps * (4 * Q_ps * derivative ℚ W_ps) -
            4 * Q_ps * derivative ℚ (derivative ℚ Q_ps) * W_ps := by ring
      _ = -5 * derivative ℚ Q_ps * (-derivative ℚ Q_ps * W_ps) -
            4 * Q_ps * derivative ℚ (derivative ℚ Q_ps) * W_ps := by rw [hW_ode]
      _ = (5 * (derivative ℚ Q_ps) ^ 2 - 4 * Q_ps * derivative ℚ (derivative ℚ Q_ps)) * W_ps := by ring
  -- Derivative of z_ps = Nz_ps * Qinv^3: Q_ps^4 * z_ps' = -30 * Fdz_ps * R_ps!
  have hNz_deriv : derivative ℚ Nz_ps * Q_ps - 3 * Nz_ps * derivative ℚ Q_ps = -30 * Fdz_ps * R_ps := by
    have hNz_exp : Nz_ps = -(10 * X - 999 * X ^ 2 + 11664 * X ^ 3) * (X ^ 2 * (432 * X - 5) * (27 * X - 2) ^ 4) := rfl
    have hP2_fact : P2_ps = X * (432 * X - 5) * (27 * X - 2) := by dsimp only [P2_ps]; ring
    have hFdz' : derivative ℚ Fdz_ps =
        2 * X * (432 * X - 5) * (27 * X - 2) ^ 4 +
        432 * X ^ 2 * (27 * X - 2) ^ 4 +
        108 * X ^ 2 * (432 * X - 5) * (27 * X - 2) ^ 3 := by
      dsimp only [Fdz_ps]
      have hdA1 : derivative ℚ (432 * X - 5 : PowerSeries ℚ) = 432 := by
        rw [show (432 * X - 5 : PowerSeries ℚ) = C 432 * X - C 5 from by
          simp only [show (C 432 : PowerSeries ℚ) = 432 from rfl, show (C 5 : PowerSeries ℚ) = 5 from rfl],
          map_sub, hconst, derivative_X, derivative_C]
        simp only [show (C 432 : PowerSeries ℚ) = 432 from rfl]; ring
      have hdA2 : derivative ℚ (27 * X - 2 : PowerSeries ℚ) = 27 := by
        rw [show (27 * X - 2 : PowerSeries ℚ) = C 27 * X - C 2 from by
          simp only [show (C 27 : PowerSeries ℚ) = 27 from rfl, show (C 2 : PowerSeries ℚ) = 2 from rfl],
          map_sub, hconst, derivative_X, derivative_C]
        simp only [show (C 27 : PowerSeries ℚ) = 27 from rfl]; ring
      rw [Derivation.leibniz, Derivation.leibniz, deriv_pow, hd2, hdA1, hdA2]
      simp only [smul_eq_mul, show (C ((3 + 1 : ℕ) : ℚ) : PowerSeries ℚ) = 4 from by
        rw [show ((3 + 1 : ℕ) : ℚ) = 4 by norm_num]; rfl]
      ring
    have hNz' : derivative ℚ Nz_ps = -derivative ℚ P2_ps * Fdz_ps - P2_ps * derivative ℚ Fdz_ps := by
      dsimp only [Nz_ps]
      rw [Derivation.leibniz, map_neg]
      simp only [smul_eq_mul]; ring
    rw [hNz', hFdz', hP2', hQ', hQ_exp]
    dsimp only [P2_ps, Fdz_ps, Nz_ps, R_ps]
    ring
  have hz_deriv : derivative ℚ z_ps = -30 * Fdz_ps * R_ps * Qinv ^ 4 := by
    have hdQinv : derivative ℚ (Qinv ^ 3) = -3 * Qinv ^ 4 * derivative ℚ Q_ps := by
      have hd1 := congrArg (derivative ℚ) hQQinv
      rw [Derivation.leibniz, derivative_one] at hd1
      simp only [smul_eq_mul] at hd1
      have hdQinv1 : derivative ℚ Qinv = -Qinv ^ 2 * derivative ℚ Q_ps := by
        calc derivative ℚ Qinv = (Q_ps * Qinv) * derivative ℚ Qinv := by rw [hQQinv, one_mul]
          _ = Qinv * (Q_ps * derivative ℚ Qinv) := by ring
          _ = Qinv * (-Qinv * derivative ℚ Q_ps) := by congr 1; linear_combination hd1
          _ = -Qinv ^ 2 * derivative ℚ Q_ps := by ring
      rw [deriv_pow Qinv 2, hdQinv1]
      simp only [show (C ((2 + 1 : ℕ) : ℚ) : PowerSeries ℚ) = 3 from by
        rw [show ((2 + 1 : ℕ) : ℚ) = 3 by norm_num]; rfl]; ring
    dsimp only [z_ps]
    rw [Derivation.leibniz, hdQinv]
    simp only [smul_eq_mul]
    calc Nz_ps * (-3 * Qinv ^ 4 * derivative ℚ Q_ps) + Qinv ^ 3 * derivative ℚ Nz_ps
        = Nz_ps * (-3 * Qinv ^ 4 * derivative ℚ Q_ps) + (Q_ps * Qinv) * Qinv ^ 3 * derivative ℚ Nz_ps := by rw [hQQinv, one_mul]
      _ = (derivative ℚ Nz_ps * Q_ps - 3 * Nz_ps * derivative ℚ Q_ps) * Qinv ^ 4 := by ring
      _ = -30 * Fdz_ps * R_ps * Qinv ^ 4 := by rw [hNz_deriv]
  -- Algebraic identity M = Q_ps^3 - 1728 * Nz_ps = R_ps^2!
  have hM_eq : Q_ps ^ 3 - 1728 * Nz_ps = R_ps ^ 2 := by
    rw [hQ_exp]; dsimp only [Nz_ps, P2_ps, Fdz_ps, R_ps]; ring
  -- Hypergeometric ODE composed with z_ps:
  -- Nz_ps * R_ps^2 * H2_ps + Q_ps^3 * (Q_ps^3 - 2592 * Nz_ps) * H1_ps - 60 * Q_ps^6 * H_ps = 0
  have hH_ode : Nz_ps * R_ps ^ 2 * H2_ps + Q_ps ^ 3 * (Q_ps ^ 3 - 2592 * Nz_ps) * H1_ps -
      60 * Q_ps ^ 6 * H_ps = 0 := by
    have hcomp := congrArg (fun f => compPS f z_ps) F0_ode
    have h0 : compPS (0 : PowerSeries ℚ) z_ps = 0 := by ext n; simp [compPS]
    rw [h0] at hcomp
    have h1 : compPS (X * (1 - 1728 * X) * derivative ℚ (derivative ℚ F0_ps)) z_ps =
        z_ps * (1 - 1728 * z_ps) * H2_ps := by
      have : X * (1 - 1728 * X) * derivative ℚ (derivative ℚ F0_ps) =
          X * derivative ℚ (derivative ℚ F0_ps) - C 1728 * (X * (X * derivative ℚ (derivative ℚ F0_ps))) := by
        simp only [show (C 1728 : PowerSeries ℚ) = 1728 from rfl]; ring
      rw [this, compPS_sub, compPS_C_mul, compPS_X_mul hz0, compPS_X_mul hz0, compPS_X_mul hz0]
      simp only [show (C 1728 : PowerSeries ℚ) = 1728 from rfl, H2_ps]; ring
    have h2 : compPS ((1 - 2592 * X) * derivative ℚ F0_ps) z_ps = (1 - 2592 * z_ps) * H1_ps := by
      have : (1 - 2592 * X) * derivative ℚ F0_ps =
          derivative ℚ F0_ps - C 2592 * (X * derivative ℚ F0_ps) := by
        simp only [show (C 2592 : PowerSeries ℚ) = 2592 from rfl]; ring
      rw [this, compPS_sub, compPS_C_mul, compPS_X_mul hz0]
      simp only [show (C 2592 : PowerSeries ℚ) = 2592 from rfl, H1_ps]; ring
    have h3 : compPS (60 * F0_ps) z_ps = 60 * H_ps := by
      rw [show (60 * F0_ps : PowerSeries ℚ) = C 60 * F0_ps from rfl, compPS_C_mul]; rfl
    rw [compPS_sub, compPS_add, h1, h2, h3] at hcomp
    have hzQ3 : Q_ps ^ 3 * z_ps = Nz_ps := by
      dsimp only [z_ps]
      calc Q_ps ^ 3 * (Nz_ps * Qinv ^ 3) = Nz_ps * (Q_ps * Qinv) ^ 3 := by ring
        _ = Nz_ps := by rw [hQQinv]; ring
    have hmul := congrArg (fun f => Q_ps ^ 6 * f) hcomp
    rw [mul_zero] at hmul
    calc Nz_ps * R_ps ^ 2 * H2_ps + Q_ps ^ 3 * (Q_ps ^ 3 - 2592 * Nz_ps) * H1_ps - 60 * Q_ps ^ 6 * H_ps
        = Nz_ps * (Q_ps ^ 3 - 1728 * Nz_ps) * H2_ps + Q_ps ^ 3 * (Q_ps ^ 3 - 2592 * Nz_ps) * H1_ps -
            60 * Q_ps ^ 6 * H_ps := by rw [← hM_eq]
      _ = (Q_ps ^ 3 * z_ps) * (Q_ps ^ 3 - 1728 * (Q_ps ^ 3 * z_ps)) * H2_ps +
            Q_ps ^ 3 * (Q_ps ^ 3 - 2592 * (Q_ps ^ 3 * z_ps)) * H1_ps - 60 * Q_ps ^ 6 * H_ps := by rw [hzQ3]
      _ = Q_ps ^ 6 * (z_ps * (1 - 1728 * z_ps) * H2_ps + (1 - 2592 * z_ps) * H1_ps - 60 * H_ps) := by ring
      _ = 0 := hmul
  -- Tiny degree-7 and degree-10 polynomial identities!
  have hid_H : P2_ps * (5 * (derivative ℚ Q_ps) ^ 2 - 4 * Q_ps * derivative ℚ (derivative ℚ Q_ps)) -
      4 * derivative ℚ P2_ps * Q_ps * derivative ℚ Q_ps + 16 * P0_ps * Q_ps ^ 2 - 864000 * Fdz_ps = 0 := by
    rw [hQ'', hQ', hP2', hQ_exp]; dsimp only [P2_ps, P0_ps, Fdz_ps]; ring
  have hid_H1 : -3 * P2_ps * derivative ℚ Q_ps * R_ps + 2 * P2_ps * Q_ps * derivative ℚ R_ps +
      51840 * Nz_ps = 0 := by
    rw [hQ', hR', hQ_exp]; dsimp only [P2_ps, R_ps, Nz_ps, Fdz_ps]; ring
  -- Express P2_ps * z_ps' = 30 * Nz_ps * R_ps * Qinv^4 = 30 * z_ps * R_ps * Qinv!
  have hP2_z' : P2_ps * derivative ℚ z_ps = 30 * z_ps * R_ps * Qinv := by
    rw [hz_deriv]; dsimp only [z_ps, Nz_ps]; ring
  -- Differentiate P2_ps * z_ps' = 30 * z_ps * R_ps * Qinv to get P2_ps * z_ps'' + P2_ps' * z_ps'!
  have hP2_z'' : P2_ps * derivative ℚ (derivative ℚ z_ps) + derivative ℚ P2_ps * derivative ℚ z_ps =
      30 * derivative ℚ z_ps * R_ps * Qinv + 30 * z_ps * derivative ℚ R_ps * Qinv -
      30 * z_ps * R_ps * Qinv ^ 2 * derivative ℚ Q_ps := by
    have hd := congrArg (derivative ℚ) hP2_z'
    have hdQinv1 : derivative ℚ Qinv = -Qinv ^ 2 * derivative ℚ Q_ps := by
      have hd1 := congrArg (derivative ℚ) hQQinv
      rw [Derivation.leibniz, derivative_one] at hd1
      simp only [smul_eq_mul] at hd1
      calc derivative ℚ Qinv = (Q_ps * Qinv) * derivative ℚ Qinv := by rw [hQQinv, one_mul]
        _ = Qinv * (Q_ps * derivative ℚ Qinv) := by ring
        _ = Qinv * (-Qinv * derivative ℚ Q_ps) := by congr 1; linear_combination hd1
        _ = -Qinv ^ 2 * derivative ℚ Q_ps := by ring
    rw [Derivation.leibniz] at hd
    conv at hd =>
      rhs
      rw [show (30 * z_ps * R_ps * Qinv : PowerSeries ℚ) = C 30 * (z_ps * (R_ps * Qinv)) from by
        simp only [show (C 30 : PowerSeries ℚ) = 30 from rfl]; ring,
        hconst, Derivation.leibniz, Derivation.leibniz, hdQinv1]
    simp only [smul_eq_mul, show (C 30 : PowerSeries ℚ) = 30 from rfl] at hd
    linear_combination hd
  -- Also note: P2_ps * (z_ps')^2 = -900 * Fdz_ps * R_ps^2 * z_ps * Qinv^5? Even cleaner:
  -- Compute 16 * Q_ps^2 * R_ps * odeX A_ps!
  have hH' : derivative ℚ H_ps = H1_ps * derivative ℚ z_ps := deriv_compPS hz0
  have hH1' : derivative ℚ H1_ps = H2_ps * derivative ℚ z_ps := deriv_compPS hz0
  have hR0 : coeff 0 R_ps = 1 := by simp [R_ps]
  have hP2_ne : P2_ps ≠ 0 := by
    intro h
    have h1 := congrArg (coeff 1) h
    have hP2_1 : coeff 1 P2_ps = 10 := by
      have : P2_ps = C 10 * X - C 999 * X ^ 2 + C 11664 * X ^ 3 := by
        dsimp only [P2_ps]
        simp only [show (C 10 : PowerSeries ℚ) = 10 from rfl,
          show (C 999 : PowerSeries ℚ) = 999 from rfl,
          show (C 11664 : PowerSeries ℚ) = 11664 from rfl]
      rw [this, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    rw [hP2_1, map_zero] at h1
    norm_num at h1
  have hodeA : odeX A_ps = 0 :=
    odeX_assembly Q_ps Qinv P2_ps P0_ps Fdz_ps Nz_ps R_ps z_ps W_ps H_ps H1_ps H2_ps
      rfl rfl rfl rfl hQQinv hQ0 hR0 hP2_ne hW_ode hW_ode2 hz_deriv hM_eq hH_ode
      hid_H hid_H1 hP2_z' hP2_z'' hH' hH1'
  exact ⟨A_ps, hA_30.1, hodeA, hA_30⟩

theorem solve :
    ∀ T : PowerSeries ℚ,
      constantCoeff T = 1 →
      odeA318496 T = 0 →
      ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, coeff n T * 16 ^ n = 30 * (k : ℚ) := by
  intro T hT0 hTode n hn
  obtain ⟨A_cand, hA0, hAode, hA30⟩ := exists_oneMod30_solution
  let A_T : PowerSeries ℚ := PowerSeries.mk fun m => coeff m T * 16 ^ m
  have hAT0 : coeff 0 A_T = 1 := by
    simp [A_T, PowerSeries.coeff_zero_eq_constantCoeff, hT0]
  have hAT_eq : A_T = A_cand :=
    odeX_unique (hAT0.trans hA0.symm) (odeX_rescale hTode) hAode
  have hcoeff := hA30.2 n hn
  rw [← hAT_eq] at hcoeff
  simpa [A_T] using hcoeff

end OMA.A318496Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a318496.main :=
  OMA.A318496Proof.solve

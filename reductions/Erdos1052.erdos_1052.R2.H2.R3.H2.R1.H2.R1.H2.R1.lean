import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1

-- uses note #240562
-- uses note #240587

/-!
# Parent-reciprocal decay and core-divisor vs simple-merge dichotomy on the `3 mod 4` branch

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H2` (counting primes `q ∈ T` admitting
a mixed-multiplier parent `1 + s = m * q` above some cutoff `L < m`) by proving unconditionally
(`H1`):

1. **Scale amplification and uniform rational parent-reciprocal decay** (formalizing and
   extending notes `#240562` and `#240587`): for every `q ∈ T`, `r = ordCompl[2] (1 + q)` satisfies
   `13 ≤ r`, `128 ∣ 1 + q`, and `118 * (1 + r) ≤ q`, so any parent `1 + s = m * q` with `L < m`
   satisfies `118 * (L + 1) * (1 + r) ≤ 1 + s`. Using `∑_{x ∈ S} (1 : ℚ) / (1 + x) ≤ 1` and
   injectivity of `q ↦ ordCompl[2] (1 + q)`, any parent-witness map `par` on any subset `F ⊆ T`
   satisfies `∑_{q ∈ F} (1 : ℚ) / (1 + par q) ≤ 1 / (118 * (L + 1))`.
2. **Cofactor coprimality, parent uniqueness, and structural dichotomy**: writing `m = 2 ^ j * k`
   with `k = ordCompl[2] m`, we prove `1 ≤ j`, `1 < k`, `ordCompl[2] (1 + s) = q * k`,
   `Nat.Coprime q k`, `∀ z ∈ S.erase s, ¬ q ∣ 1 + z`, and show that either:
   - `k ∣ c` (`H2`: pure-core odd cofactor `1 + s = 2 ^ j * k * q` with `1 ≤ j`, `1 < k`, `k ∣ c`,
     and `L < 2 ^ j * k`), or
   - `k` shares a prime factor `w ∈ S` (`H3`: clean branching merge `q * w ∣ ordCompl[2] (1 + s)`
     with `w ≠ q`, `L < m`, and `s` the unique shift-parent in `S` of both `q` and `w`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget demand_inj)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide)

/-- Unconditional scale amplification, uniform rational parent-reciprocal decay, and cofactor
dichotomy into pure-core cofactors versus clean simple merges. -/
def H1 : Prop :=
  ∀ (c a L : ℕ) (S : Finset ℕ),
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let T := S.filter (fun q =>
      let r := ordCompl[2] (1 + q)
      r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
      r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
    S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (∀ F ⊆ T, ∀ par : ℕ → ℕ,
      (∀ q ∈ F, par q ∈ S ∧ ∃ m : ℕ, L < m ∧ 1 + par q = m * q) →
      ∑ q ∈ F, (1 : ℚ) / (1 + (par q : ℚ)) ≤ 1 / (118 * ((L : ℚ) + 1))) ∧
    (∀ q ∈ T, ∀ s ∈ S, ∀ m : ℕ, L < m → ordCompl[2] m ≠ 1 → 1 + s = m * q →
      118 * (L + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s ∧
      ((∃ j k : ℕ, 1 ≤ j ∧ 1 < k ∧ k ∣ c ∧ Nat.Coprime q k ∧
          L < 2 ^ j * k ∧ 1 + s = 2 ^ j * k * q ∧ ∀ z ∈ S.erase s, ¬ q ∣ 1 + z) ∨
       (∃ w ∈ S, w ≠ q ∧ q * w ∣ ordCompl[2] (1 + s) ∧
          ∀ z ∈ S.erase s, ¬ q ∣ 1 + z ∧ ¬ w ∣ 1 + z)))

/-- Bound `q ∈ T` jumping to `1 + s = 2 ^ j * k * q` with a pure-core odd cofactor `k ∣ c` (`1 < k`)
above some cutoff `L < 2 ^ j * k` depending only on `c`, equipped with uniform parent-reciprocal
decay. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (∀ F ⊆ T, ∀ par : ℕ → ℕ,
        (∀ q ∈ F, par q ∈ S ∧ ∃ m : ℕ, L < m ∧ 1 + par q = m * q) →
        ∑ q ∈ F, (1 : ℚ) / (1 + (par q : ℚ)) ≤ 1 / (118 * ((L : ℚ) + 1))) →
      (T.filter (fun q => ∃ s ∈ S, ∃ j k : ℕ,
        1 ≤ j ∧ 1 < k ∧ k ∣ c ∧ Nat.Coprime q k ∧ L < 2 ^ j * k ∧
        1 + s = 2 ^ j * k * q ∧
        118 * (L + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)).card ≤ K

/-- Bound `q ∈ T` merging at `s ∈ S` with a distinct simple prime `w ∈ S`
(`q * w ∣ ordCompl[2] (1 + s)`) via a multiplier `L < m` above some cutoff depending on `c`,
equipped with uniform parent-reciprocal decay. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (∀ F ⊆ T, ∀ par : ℕ → ℕ,
        (∀ q ∈ F, par q ∈ S ∧ ∃ m : ℕ, L < m ∧ 1 + par q = m * q) →
        ∑ q ∈ F, (1 : ℚ) / (1 + (par q : ℚ)) ≤ 1 / (118 * ((L : ℚ) + 1))) →
      (T.filter (fun q => ∃ s ∈ S, ∃ m w : ℕ,
        L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧
        118 * (L + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s ∧
        w ∈ S ∧ w ≠ q ∧ q * w ∣ ordCompl[2] (1 + s) ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z ∧ ¬ w ∣ 1 + z)).card ≤ K

/-- A product of distinct primes in a finite set is squarefree. -/
lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) :
    Squarefree (∏ s ∈ S, s) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hS x (Finset.mem_insert_self x s)
    have hs : ∀ t ∈ s, t.Prime := fun t ht => hS t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime x (∏ t ∈ s, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs t ht).dvd_iff_eq hx.ne_one).mp hd ▸ ht)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- Scale amplification from `r = ordCompl[2] (1 + q)` to `q` and to any parent `1 + s = m * q`
above `L`. -/
lemma child_scale_bound {q s m L : ℕ} (hrP : (ordCompl[2] (1 + q)).Prime)
    (h32 : 32 ∣ 1 + q) (hv : (1 + q).factorization 2 % 4 = 3)
    (hr3 : ordCompl[2] (1 + q) % 3 = 1)
    (hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 3)
    (hLm : L < m) (hjs : 1 + s = m * q) :
    118 * (L + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s := by
  let r := ordCompl[2] (1 + q)
  change r.Prime at hrP
  change r % 3 = 1 at hr3
  change r % 5 = 1 ∨ r % 5 = 3 at hr5
  have hr2_gt : 2 ≤ r := hrP.two_le
  have hr_odd : r % 2 = 1 := by
    rcases hrP.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hr13 : 13 ≤ r := by omega
  have hv5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).mp h32
  have hv7 : 7 ≤ (1 + q).factorization 2 := by omega
  have h128 : 128 ≤ 2 ^ (1 + q).factorization 2 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hv7
  have hsplit : 2 ^ (1 + q).factorization 2 * r = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h128r : 128 * r ≤ 1 + q := by
    rw [← hsplit]
    exact Nat.mul_le_mul_right r h128
  have hq_ge : 118 * (1 + r) ≤ q := by omega
  calc
    118 * (L + 1) * (1 + r) = (L + 1) * (118 * (1 + r)) := by ring
    _ ≤ (L + 1) * q := Nat.mul_le_mul_left (L + 1) hq_ge
    _ ≤ m * q := Nat.mul_le_mul_right q (by omega : L + 1 ≤ m)
    _ = 1 + s := hjs.symm

/-- Elementary inequality `1 + ∑_{x ∈ A} f x ≤ ∏_{x ∈ A} (1 + f x)` for nonnegative terms. -/
lemma one_add_sum_le_prod {A : Finset ℕ} (f : ℕ → ℚ) (hf : ∀ x ∈ A, 0 ≤ f x) :
    1 + ∑ x ∈ A, f x ≤ ∏ x ∈ A, (1 + f x) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx0 : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs_nn : ∀ y ∈ s, 0 ≤ f y := fun y hy => hf y (Finset.mem_insert_of_mem hy)
    have hsum0 : 0 ≤ ∑ y ∈ s, f y := Finset.sum_nonneg hs_nn
    have ih' := ih hs_nn
    nlinarith [mul_nonneg hx0 hsum0]

/-- Sum of shifted reciprocals `1 / (1 + p)` over the simple primes `S` is at most `1`. -/
lemma simple_shifted_reciprocal_sum_le_one {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hp : ∀ p ∈ S, p.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    ∑ p ∈ S, (1 : ℚ) / (1 + (p : ℚ)) ≤ 1 := by
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have hb_pos : 0 < b := Nat.mul_pos (by positivity) hc.pos
  have hb_le_u : b ≤ u := by
    calc
      b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
        (Nat.prod_factorization_pow_eq_self hb_pos.ne').symm
      _ ≤ ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) :=
        Finset.prod_le_prod' fun p _ => Nat.le_add_left _ 1
  have hprod_nat : ∏ p ∈ S, (1 + p) ≤ 2 * ∏ p ∈ S, p := by
    apply Nat.le_of_mul_le_mul_left _ hb_pos
    calc
      b * ∏ p ∈ S, (1 + p) ≤ u * ∏ p ∈ S, (1 + p) :=
        Nat.mul_le_mul_right _ hb_le_u
      _ = 2 * b * ∏ p ∈ S, p := hbal
      _ = b * (2 * ∏ p ∈ S, p) := by ring
  have hprodS_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hpS => by exact_mod_cast (hp p hpS).pos
  have hprod_rat : (∏ p ∈ S, (1 + (p : ℚ))) ≤ 2 * ∏ p ∈ S, (p : ℚ) := by
    have hcast : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) ≤ ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
      exact_mod_cast hprod_nat
    simpa [Nat.cast_prod] using hcast
  have hprod_eq : (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) * (∏ p ∈ S, (p : ℚ)) =
      ∏ p ∈ S, (1 + (p : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hpS
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p hpS).ne_zero
    field_simp [hp0]
    ring
  have hprod_le_two : ∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ)) ≤ 2 := by
    apply le_of_mul_le_mul_right _ hprodS_pos
    rw [hprod_eq]
    exact hprod_rat
  have hsum_inv : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ 1 := by
    have h1 := one_add_sum_le_prod (A := S) (fun p => (1 : ℚ) / (p : ℚ)) (fun _ _ => by positivity)
    linarith [h1, hprod_le_two]
  calc
    ∑ p ∈ S, (1 : ℚ) / (1 + (p : ℚ)) ≤ ∑ p ∈ S, (1 : ℚ) / (p : ℚ) := by
      apply Finset.sum_le_sum
      intro p hpS
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hp p hpS).pos
      exact one_div_le_one_div_of_le hp_pos (by linarith)
    _ ≤ 1 := hsum_inv

/-- Unique shift-parent property for any prime `x ∈ S` dividing `ordCompl[2] (1 + s)`. -/
lemma unique_parent_of_mem_S {S : Finset ℕ} {c s x : ℕ} (hc : c ≠ 0)
    (hp : ∀ z ∈ S, z.Prime) (hout : ∀ z ∈ S, ¬ z ∣ c)
    (hdiv : (∏ z ∈ S, ordCompl[2] (1 + z)) ∣ c * ∏ z ∈ S, z)
    (hsS : s ∈ S) (hxS : x ∈ S) (hxs : x ∣ ordCompl[2] (1 + s)) :
    ∀ z ∈ S.erase s, ¬ x ∣ 1 + z := by
  intro z hz hxz
  obtain ⟨hz_ne, hzS⟩ := Finset.mem_erase.mp hz
  have hx_odd : ¬ 2 ∣ x := fun h2 =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + s ≠ 0) (h2.trans hxs)
  have hxz_ord : x ∣ ordCompl[2] (1 + z) := Nat.dvd_ordCompl_of_dvd_not_dvd hxz hx_odd
  have hbud := demand_budget hc hp
    (fun u (_ : u ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1 + u ≠ 0)).ne') hdiv (hp x hxS)
  rw [Nat.factorization_eq_zero_of_not_dvd (hout x hxS), if_pos hxS] at hbud
  exact hz_ne (Finset.card_le_one.mp hbud z (Finset.mem_filter.mpr ⟨hzS, hxz_ord⟩)
    s (Finset.mem_filter.mpr ⟨hsS, hxs⟩))

/-- Proof of `H1`: unconditional rational parent-reciprocal decay and cofactor dichotomy. -/
theorem mixed_three_mod_four_reduction : H1 := by
  intro c a L S hc _ b u T hsub hp hbal
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hp1 : ∀ z ∈ S, z.Prime := fun z hz => (hp z hz).1
  have hout : ∀ z ∈ S, ¬ z ∣ c := fun z hz h => (hp z hz).2 (dvd_mul_of_dvd_right h _)
  have hdiv : (∏ z ∈ S, ordCompl[2] (1 + z)) ∣ c * ∏ z ∈ S, z := odd_demands_divide hbal
  let d (z : ℕ) := ordCompl[2] (1 + z)
  have hd_ne : ∀ z ∈ S, d z ≠ 0 := fun z _ => (Nat.ordCompl_pos 2 (by omega : 1 + z ≠ 0)).ne'
  refine ⟨?_, ?_⟩
  · intro F hFT par hpar
    have hinj : Set.InjOn d (F : Set ℕ) := by
      intro q1 hq1 q2 hq2 he
      obtain ⟨hq1S, hr1S, _⟩ := Finset.mem_filter.mp (hFT hq1)
      obtain ⟨hq2S, _⟩ := Finset.mem_filter.mp (hFT hq2)
      exact demand_inj hc0 hp1 hout hd_ne hdiv hq1S hq2S hr1S he
    have himg : F.image d ⊆ S := by
      intro r hr
      obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hr
      exact (Finset.mem_filter.mp (hFT hqF)).2.1
    have hpt (q : ℕ) (hqF : q ∈ F) :
        (1 : ℚ) / (1 + (par q : ℚ)) ≤
          (1 / (118 * ((L : ℚ) + 1))) * ((1 : ℚ) / (1 + (d q : ℚ))) := by
      obtain ⟨_, m, hLm, hms⟩ := hpar q hqF
      obtain ⟨_, hrS, h32, hv, hr3, _, hr5⟩ := Finset.mem_filter.mp (hFT hqF)
      have hscale := child_scale_bound (hp1 _ hrS) h32 hv hr3 hr5 hLm hms
      have hscaleQ : 118 * ((L : ℚ) + 1) * (1 + (d q : ℚ)) ≤ 1 + (par q : ℚ) := by
        have hcast : ((118 * (L + 1) * (1 + d q) : ℕ) : ℚ) ≤ ((1 + par q : ℕ) : ℚ) := by
          exact_mod_cast hscale
        simpa [d] using hcast
      have hposL : (0 : ℚ) < 118 * ((L : ℚ) + 1) * (1 + (d q : ℚ)) := by positivity
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le hposL hscaleQ
    have hsumS := simple_shifted_reciprocal_sum_le_one hc hp1 hbal
    calc
      ∑ q ∈ F, (1 : ℚ) / (1 + (par q : ℚ))
        ≤ ∑ q ∈ F, (1 / (118 * ((L : ℚ) + 1))) * ((1 : ℚ) / (1 + (d q : ℚ))) :=
          Finset.sum_le_sum hpt
      _ = (1 / (118 * ((L : ℚ) + 1))) * ∑ q ∈ F, (1 : ℚ) / (1 + (d q : ℚ)) :=
          (Finset.mul_sum ..).symm
      _ = (1 / (118 * ((L : ℚ) + 1))) * ∑ r ∈ F.image d, (1 : ℚ) / (1 + (r : ℚ)) := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 / (118 * ((L : ℚ) + 1))) * ∑ r ∈ S, (1 : ℚ) / (1 + (r : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      _ ≤ (1 / (118 * ((L : ℚ) + 1))) * 1 :=
          mul_le_mul_of_nonneg_left hsumS (by positivity)
      _ = 1 / (118 * ((L : ℚ) + 1)) := mul_one _
  · intro q hqT s hsS m hLm hmmix hms
    obtain ⟨hqS, hrS, h32, hv, hr3, _, hr5⟩ := Finset.mem_filter.mp hqT
    have hscale := child_scale_bound (hp1 _ hrS) h32 hv hr3 hr5 hLm hms
    refine ⟨hscale, ?_⟩
    have hm_pos : 0 < m := by
      by_contra hm0
      have hmz : m = 0 := by omega
      rw [hmz, zero_mul] at hms
      omega
    let j := m.factorization 2
    let k := ordCompl[2] m
    have hm_split : 2 ^ j * k = m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have hk_pos : 0 < k := Nat.ordCompl_pos 2 hm_pos.ne'
    have hk_gt1 : 1 < k := by omega
    have hk_odd : ¬ 2 ∣ k := Nat.not_dvd_ordCompl Nat.prime_two hm_pos.ne'
    have hq8 : q % 8 = 7 := by
      obtain ⟨t, ht⟩ := h32
      omega
    have hq_odd : ¬ 2 ∣ q := by omega
    have hj_ge1 : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      have hms' : 1 + s = k * q := by
        rw [hms, ← hm_split, hjz, pow_zero, one_mul]
      have hs3 : 3 ≤ s := (Finset.mem_Icc.mp (hsub hsS)).1
      have h2s : 2 ∣ 1 + s := by
        obtain ⟨t, ht⟩ := (hp1 s hsS).odd_of_ne_two (by omega)
        exact ⟨t + 1, by omega⟩
      rw [hms'] at h2s
      rcases Nat.prime_two.dvd_mul.mp h2s with h2k | h2q
      · exact hk_odd h2k
      · exact hq_odd h2q
    have hqk_odd : ¬ 2 ∣ q * k := fun h2 => by
      rcases Nat.prime_two.dvd_mul.mp h2 with h2q | h2k
      · exact hq_odd h2q
      · exact hk_odd h2k
    have hjs_eq : 1 + s = 2 ^ j * k * q := by rw [hms, ← hm_split]
    have hord_s : ordCompl[2] (1 + s) = q * k := by
      have h1 : 1 + s = 2 ^ j * (q * k) := by rw [hjs_eq]; ring
      calc
        ordCompl[2] (1 + s) = ordCompl[2] (2 ^ j * (q * k)) :=
          congrArg (fun n => ordCompl[2] n) h1
        _ = ordCompl[2] (q * k) := Nat.ordCompl_self_pow_mul (q * k) j Nat.prime_two
        _ = q * k := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (q * k) Nat.prime_two).mpr
          (Or.inr hqk_odd)
    have hq_dvd_s : q ∣ ordCompl[2] (1 + s) := hord_s ▸ dvd_mul_right q k
    have hdem_s : ordCompl[2] (1 + s) ∣ c * ∏ z ∈ S, z :=
      (Finset.dvd_prod_of_mem (fun z => ordCompl[2] (1 + z)) hsS).trans hdiv
    have hqP : q.Prime := hp1 q hqS
    have hq_cop_k : Nat.Coprime q k := by
      apply hqP.coprime_iff_not_dvd.mpr
      intro hqk
      have hqq_ord : q * q ∣ ordCompl[2] (1 + s) := by
        rw [hord_s]
        exact Nat.mul_dvd_mul_left q hqk
      have hcop_qc : Nat.Coprime (q * q) c :=
        (hqP.coprime_iff_not_dvd.mpr (hout q hqS)).mul_left
          (hqP.coprime_iff_not_dvd.mpr (hout q hqS))
      have hqq_prod : q * q ∣ ∏ z ∈ S, z := hcop_qc.dvd_of_dvd_mul_left (hqq_ord.trans hdem_s)
      exact hqP.not_isUnit (squarefree_prod_primes hp1 q hqq_prod)
    have hq_uniq : ∀ z ∈ S.erase s, ¬ q ∣ 1 + z :=
      unique_parent_of_mem_S hc0 hp1 hout hdiv hsS hqS hq_dvd_s
    by_cases hcopS : Nat.Coprime k (∏ z ∈ S, z)
    · left
      have hk_dvd_rhs : k ∣ c * ∏ z ∈ S, z :=
        (show k ∣ ordCompl[2] (1 + s) from hord_s ▸ dvd_mul_left k q).trans hdem_s
      have hk_dvd_c : k ∣ c := hcopS.dvd_of_dvd_mul_right hk_dvd_rhs
      have hLjk : L < 2 ^ j * k := hm_split.symm ▸ hLm
      exact ⟨j, k, hj_ge1, hk_gt1, hk_dvd_c, hq_cop_k, hLjk, hjs_eq, hq_uniq⟩
    · right
      have hex : ∃ w ∈ S, ¬ Nat.Coprime k w := by
        by_contra! hall
        exact hcopS (Nat.coprime_prod_right_iff.mpr hall)
      obtain ⟨w, hwS, hnotcop⟩ := hex
      have hwP : w.Prime := hp1 w hwS
      have hwk : w ∣ k := by
        by_contra hnw
        exact hnotcop (hwP.coprime_iff_not_dvd.mpr hnw).symm
      have hw_ne_q : w ≠ q := by
        intro heq
        rw [heq] at hwk
        exact (hqP.coprime_iff_not_dvd.mp hq_cop_k) hwk
      have hqw_ord : q * w ∣ ordCompl[2] (1 + s) := by
        rw [hord_s]
        exact Nat.mul_dvd_mul_left q hwk
      have hw_ord : w ∣ ordCompl[2] (1 + s) := (dvd_mul_left w q).trans hqw_ord
      have hw_uniq : ∀ z ∈ S.erase s, ¬ w ∣ 1 + z :=
        unique_parent_of_mem_S hc0 hp1 hout hdiv hsS hwS hw_ord
      exact ⟨w, hwS, hw_ne_q, hqw_ord, fun z hz => ⟨hq_uniq z hz, hw_uniq z hz⟩⟩

/-- Combining `H1`, `H2`, and `H3` yields `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H2`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨L2, K2, hK2⟩ := h2 c hc hpow
  obtain ⟨L3, K3, hK3⟩ := h3 c hc hpow
  let L := max L2 L3
  refine ⟨L, K2 + K3, ?_⟩
  intro a S b u T ha hcard hsub hp hbal
  obtain ⟨hrec2, _⟩ := h1 c a L2 S hc ha hsub hp hbal
  obtain ⟨hrec3, _⟩ := h1 c a L3 S hc ha hsub hp hbal
  obtain ⟨_, hdich⟩ := h1 c a L S hc ha hsub hp hbal
  let C2 := T.filter (fun q => ∃ s ∈ S, ∃ j k : ℕ,
    1 ≤ j ∧ 1 < k ∧ k ∣ c ∧ Nat.Coprime q k ∧ L2 < 2 ^ j * k ∧
    1 + s = 2 ^ j * k * q ∧
    118 * (L2 + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s ∧
    ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
  let C3 := T.filter (fun q => ∃ s ∈ S, ∃ m w : ℕ,
    L3 < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧
    118 * (L3 + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s ∧
    w ∈ S ∧ w ≠ q ∧ q * w ∣ ordCompl[2] (1 + s) ∧
    ∀ z ∈ S.erase s, ¬ q ∣ 1 + z ∧ ¬ w ∣ 1 + z)
  have hcov : T.filter (fun q => ∃ s ∈ S, ∃ m : ℕ,
      L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q) ⊆ C2 ∪ C3 := by
    intro q hq
    obtain ⟨hqT, s, hsS, m, hLm, hmmix, hms⟩ := Finset.mem_filter.mp hq
    obtain ⟨hscaleL, hcases⟩ := hdich q hqT s hsS m hLm hmmix hms
    rcases hcases with
        ⟨j, k, hj1, hk1, hkc, hqcop, hLjk, heq, hquniq⟩ |
        ⟨w, hwS, hwne, hqword, huniq⟩
    · apply Finset.mem_union_left
      have hle2 : 118 * (L2 + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 118
          (Nat.add_le_add_right (le_max_left L2 L3) 1))).trans hscaleL
      exact Finset.mem_filter.mpr ⟨hqT, s, hsS, j, k, hj1, hk1, hkc, hqcop,
        (le_max_left L2 L3).trans_lt hLjk, heq, hle2, hquniq⟩
    · apply Finset.mem_union_right
      have hle3 : 118 * (L3 + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 118
          (Nat.add_le_add_right (le_max_right L2 L3) 1))).trans hscaleL
      exact Finset.mem_filter.mpr ⟨hqT, s, hsS, m, w,
        (le_max_right L2 L3).trans_lt hLm, hmmix, hms, hle3, hwS, hwne, hqword, huniq⟩
  have hC2 : C2.card ≤ K2 := hK2 a S ha hcard hsub hp hbal hrec2
  have hC3 : C3.card ≤ K3 := hK3 a S ha hcard hsub hp hbal hrec3
  have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le C2 C3)
  change (T.filter (fun q => ∃ s ∈ S, ∃ m : ℕ, L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q)).card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1

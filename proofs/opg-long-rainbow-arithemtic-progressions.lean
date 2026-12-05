import OMAStatements.S_opg_long_rainbow_arithemtic_progressions

/-!
# Disproof of `T_k = Θ(k²)` for long rainbow arithmetic progressions

We construct explicit equinumerous `t`-colorings avoiding rainbow `k`-term arithmetic progressions
for `1 ≤ t ≤ C * k²` at a sufficiently large `k` depending on `C`, refuting the upper bound
`T_k = O(k²)`.
-/

namespace OMA.DisproofLongRainbowAP

open OMA.S_opg_long_rainbow_arithemtic_progressions

section EulerProduct

/-- All primes in `[1, y]`. -/
def primesUpTo (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter Nat.Prime

/-- Product of all primes up to `y`. -/
def primorial (y : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo y, p

lemma primorial_pos (y : ℕ) : 0 < primorial y := by
  unfold primorial
  refine Finset.prod_pos ?_
  intro p hp
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
  exact hp.2.pos

lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp hs =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine (Nat.coprime_primes hp_prime (hs_prime q hq)).2 ?_
      intro hpeq
      subst hpeq
      exact hp hq
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_prime,
      hs hs_prime, Finset.prod_insert hp]

lemma totient_primorial (y : ℕ) :
    (primorial y).totient = ∏ p ∈ primesUpTo y, (p - 1) := by
  unfold primorial
  refine totient_prod_primes (primesUpTo y) ?_
  intro p hp
  simp only [primesUpTo, Finset.mem_filter] at hp
  exact hp.2

lemma harmonic_two_pow (m : ℕ) :
    (1 : ℝ) + (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (n : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (n : ℝ) := by
      have hterm : ∀ n ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hle : (n : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2
        exact one_div_le_one_div_of_le hn_pos hle
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Icc]
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      rw [hcard] at hsum
      have hpow_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      have hhalf : ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        rw [pow_succ']
        field_simp
      linarith
    push_cast
    linarith

lemma geom_sum_one_sub (r : ℝ) (y : ℕ) :
    (1 - r) * ∑ e ∈ Finset.Icc 0 y, r ^ e = 1 - r ^ (y + 1) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hsplit : Finset.Icc 0 (y + 1) = insert (y + 1) (Finset.Icc 0 y) := by
      ext e
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : y + 1 ∉ Finset.Icc 0 y := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    ring

lemma geom_sum_prime_le (p y : ℕ) (hp : Nat.Prime p) :
    ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsub_pos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
    have : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]
      exact_mod_cast (by omega : 1 < p)
    linarith
  have hmul : (1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e ≤ 1 := by
    rw [geom_sum_one_sub]
    have hpow_nonneg : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (y + 1) := by positivity
    linarith
  have hdiv : ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := by
    exact (le_div_iff₀' hsub_pos).mpr hmul
  have heq : 1 / (1 - (1 : ℝ) / (p : ℝ)) = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hp1]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
  rw [heq] at hdiv
  exact hdiv

lemma harmonic_le_euler_prod (y : ℕ) :
    ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) ≤ (primorial y : ℝ) / ((primorial y).totient : ℝ) := by
  have hprod_le :
      ∏ p ∈ primesUpTo y, ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e ≤
        (primorial y : ℝ) / ((primorial y).totient : ℝ) := by
    have hterm_le : ∀ p ∈ primesUpTo y,
        ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      intro p hp
      simp only [primesUpTo, Finset.mem_filter] at hp
      exact geom_sum_prime_le p y hp.2
    have hterm_nonneg : ∀ p ∈ primesUpTo y,
        (0 : ℝ) ≤ ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e := by
      intro p _
      refine Finset.sum_nonneg fun e _ => by positivity
    calc
      ∏ p ∈ primesUpTo y, ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e
          ≤ ∏ p ∈ primesUpTo y, (p : ℝ) / ((p - 1 : ℕ) : ℝ) :=
        Finset.prod_le_prod hterm_nonneg hterm_le
      _ = (∏ p ∈ primesUpTo y, (p : ℝ)) / (∏ p ∈ primesUpTo y, ((p - 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_div_distrib]
      _ = (primorial y : ℝ) / ((primorial y).totient : ℝ) := by
        rw [totient_primorial]
        unfold primorial
        push_cast
        rfl
  let Φ : ℕ → (p : ℕ) → p ∈ primesUpTo y → ℕ := fun n p _ => n.factorization p
  have hΦ_mem : ∀ n ∈ Finset.Icc 1 y,
      Φ n ∈ (primesUpTo y).pi (fun _ => Finset.Icc 0 y) := by
    intro n hn
    simp only [Finset.mem_pi, Finset.mem_Icc]
    intro p hp
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_Icc] at hn
    refine ⟨Nat.zero_le _, ?_⟩
    have hpow_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn.1 hpow_dvd
    have hlt_pow : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    have h2_le_p : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp.2.two_le _
    show n.factorization p ≤ y
    omega
  have hΦ_prod : ∀ n ∈ Finset.Icc 1 y,
      (∏ p ∈ primesUpTo y, p ^ (n.factorization p)) = n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hne : n ≠ 0 := by omega
    have hsupp : n.factorization.support ⊆ primesUpTo y := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ n := Nat.le_of_dvd hn.1 hp_dvd
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.one_le, le_trans hp_le hn.2⟩, hp_prime⟩
    have hprod_eq :
        ∏ p ∈ primesUpTo y, p ^ (n.factorization p) =
          ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := by
      symm
      refine Finset.prod_subset hsupp ?_
      intro p _ hp_not
      have hz : n.factorization p = 0 := by
        simpa only [Finsupp.mem_support_iff, ne_eq, not_not] using hp_not
      rw [hz, pow_zero]
    rw [hprod_eq]
    exact Nat.prod_factorization_pow_eq_self hne
  have hΦ_inj : Set.InjOn Φ (Finset.Icc 1 y) := by
    intro a ha b hb hab
    have hfun : ∀ p ∈ primesUpTo y, a.factorization p = b.factorization p := by
      intro p hp
      exact congr_fun (congr_fun hab p) hp
    calc
      a = ∏ p ∈ primesUpTo y, p ^ (a.factorization p) := (hΦ_prod a ha).symm
      _ = ∏ p ∈ primesUpTo y, p ^ (b.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [hfun p hp]
      _ = b := hΦ_prod b hb
  have hΦ_val : ∀ n ∈ Finset.Icc 1 y,
      (∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (Φ n p.1 p.2)) = (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hprod_attach :
        (∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (Φ n p.1 p.2)) =
          ∏ p ∈ primesUpTo y, ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p) := by
      rw [← Finset.prod_attach (primesUpTo y) (fun p => ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p))]
    rw [hprod_attach]
    have hinv :
        (∏ p ∈ primesUpTo y, ((1 : ℝ) / (p : ℝ)) ^ (n.factorization p)) =
          1 / (∏ p ∈ primesUpTo y, ((p : ℝ) ^ (n.factorization p))) := by
      simp only [one_div, inv_pow, Finset.prod_inv_distrib]
    rw [hinv]
    have hcast : (∏ p ∈ primesUpTo y, ((p : ℝ) ^ (n.factorization p))) = (n : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) (hΦ_prod n hn)
      simpa using this
    rw [hcast]
  have hexpand :
      (∏ p ∈ primesUpTo y, ∑ e ∈ Finset.Icc 0 y, ((1 : ℝ) / (p : ℝ)) ^ e) =
        ∑ f ∈ (primesUpTo y).pi (fun _ => Finset.Icc 0 y),
          ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) :=
    Finset.prod_sum _ _ _
  have hsum_le :
      ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) ≤
        ∑ f ∈ (primesUpTo y).pi (fun _ => Finset.Icc 0 y),
          ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
    have hsub : (Finset.Icc 1 y).image Φ ⊆ (primesUpTo y).pi (fun _ => Finset.Icc 0 y) := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
      exact hΦ_mem n hn
    have hnonneg : ∀ f ∈ (primesUpTo y).pi (fun _ => Finset.Icc 0 y),
        (0 : ℝ) ≤ ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
      intro f _
      refine Finset.prod_nonneg fun p _ => by positivity
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ => hnonneg f hf
    rw [Finset.sum_image (fun a ha b hb hab => hΦ_inj ha hb hab)] at hle
    have hcongr :
        ∑ n ∈ Finset.Icc 1 y,
            ∏ p ∈ (primesUpTo y).attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (Φ n p.1 p.2) =
          ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => hΦ_val n hn
    linarith
  linarith

lemma totient_primorial_div_le (m : ℕ) :
    ((primorial (2 ^ m)).totient : ℝ) / (primorial (2 ^ m) : ℝ) ≤ 1 / (1 + (m : ℝ) / 2) := by
  have hH : (1 : ℝ) + (m : ℝ) / 2 ≤ (primorial (2 ^ m) : ℝ) / ((primorial (2 ^ m)).totient : ℝ) :=
    le_trans (harmonic_two_pow m) (harmonic_le_euler_prod (2 ^ m))
  have htot_pos : 0 < (primorial (2 ^ m)).totient := by
    rw [Nat.totient_pos]
    exact primorial_pos (2 ^ m)
  have htot_r : (0 : ℝ) < ((primorial (2 ^ m)).totient : ℝ) := by exact_mod_cast htot_pos
  have hpri_r : (0 : ℝ) < (primorial (2 ^ m) : ℝ) := by exact_mod_cast primorial_pos (2 ^ m)
  have hm_pos : (0 : ℝ) < 1 + (m : ℝ) / 2 := by positivity
  rw [div_le_div_iff₀ hpri_r hm_pos]
  have h1 : (1 + (m : ℝ) / 2) * ((primorial (2 ^ m)).totient : ℝ) ≤ (primorial (2 ^ m) : ℝ) := by
    exact (le_div_iff₀ htot_r).mp hH
  linarith

end EulerProduct

section StrideSet

lemma card_coprime_Icc_le (N P : ℕ) (hP : 0 < P) :
    ((Finset.Icc 1 N).filter fun v => Nat.Coprime v P).card ≤ (N / P + 1) * P.totient := by
  let Aset := (Finset.Icc 1 N).filter fun v => Nat.Coprime v P
  let Bset := Finset.range (N / P + 1) ×ˢ ((Finset.range P).filter fun r => P.Coprime r)
  let f : ℕ → ℕ × ℕ := fun v => (v / P, v % P)
  have hmaps : Set.MapsTo f Aset Bset := by
    intro v hv
    simp only [Aset, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hv
    simp only [Bset, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter, f]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hv.1.2), Nat.mod_lt v hP, ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hv.2.symm
  have hinj : Set.InjOn f Aset := by
    intro v₁ _ v₂ _ h
    simp only [f, Prod.mk.injEq] at h
    rw [← Nat.div_add_mod v₁ P, ← Nat.div_add_mod v₂ P, h.1, h.2]
  have hle : Aset.card ≤ Bset.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hB : Bset.card = (N / P + 1) * P.totient := by
    simp only [Bset, Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]
  exact le_trans hle hB.le

private lemma prod_pow_dvd_factorial (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p)
    (d B : ℕ) (hB : ∀ p ∈ F, p ^ (d.factorization p) ≤ B) :
    (∏ p ∈ F, p ^ (d.factorization p)) ∣ B.factorial := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hF p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hF q (Finset.mem_insert_of_mem hq)
    have hs_le : ∀ q ∈ s, q ^ (d.factorization q) ≤ B := fun q hq => hB q (Finset.mem_insert_of_mem hq)
    have hp_le : p ^ (d.factorization p) ≤ B := hB p (Finset.mem_insert_self p s)
    have hp_dvd : p ^ (d.factorization p) ∣ B.factorial :=
      Nat.dvd_factorial (pow_pos hp_prime.pos _) hp_le
    have hs_dvd : (∏ q ∈ s, q ^ (d.factorization q)) ∣ B.factorial := ih hs_prime hs_le
    have hcop : Nat.Coprime (p ^ (d.factorization p)) (∏ q ∈ s, q ^ (d.factorization q)) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ?_
      refine (Nat.coprime_primes hp_prime (hs_prime q hq)).2 ?_
      intro heq
      subst heq
      exact hp hq
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

private lemma card_multiples_Icc_le (N Q : ℕ) (hQ : 0 < Q) :
    ((Finset.Icc 1 N).filter fun d => Q ∣ d).card ≤ N / Q := by
  let Aset := (Finset.Icc 1 N).filter fun d => Q ∣ d
  let Bset := Finset.Icc 1 (N / Q)
  let f : ℕ → ℕ := fun d => d / Q
  have hmaps : Set.MapsTo f Aset Bset := by
    intro d hd
    simp only [Aset, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2 with ⟨q, rfl⟩
    have hq_pos : 1 ≤ q := by
      by_contra h
      have : q = 0 := by omega
      subst this
      omega
    simp only [Bset, Finset.mem_coe, Finset.mem_Icc, f]
    rw [Nat.mul_div_cancel_left q hQ]
    refine ⟨hq_pos, ?_⟩
    exact (Nat.le_div_iff_mul_le hQ).2 (by simpa [mul_comm] using hd.1.2)
  have hinj : Set.InjOn f Aset := by
    intro d₁ hd₁ d₂ hd₂ h
    simp only [Aset, Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
    rcases hd₁.2 with ⟨q₁, rfl⟩
    rcases hd₂.2 with ⟨q₂, rfl⟩
    simp only [f] at h
    rw [Nat.mul_div_cancel_left q₁ hQ, Nat.mul_div_cancel_left q₂ hQ] at h
    rw [h]
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Bset, Nat.card_Icc] using hle

private lemma linear_le_two_pow (A : ℕ) (hA : 1 ≤ A) : 64 * A ≤ 2 ^ (128 * A) := by
  induction A with
  | zero => omega
  | succ A ih =>
    by_cases h0 : A = 0
    · subst h0
      norm_num
    · have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr h0
      have ih' := ih hA1
      have hpow : 2 * 2 ^ (128 * A) ≤ 2 ^ (128 * (A + 1)) := by
        have : 128 * A + 1 ≤ 128 * (A + 1) := by omega
        calc
          2 * 2 ^ (128 * A) = 2 ^ (128 * A + 1) := by rw [pow_succ']
          _ ≤ 2 ^ (128 * (A + 1)) := Nat.pow_le_pow_right (by norm_num) this
      omega

lemma exists_stride_set (A k M : ℕ) (hA : 1 ≤ A) (hM : Nat.Prime M)
    (hk_lt : k < 4 * M) (h2M_le : 2 * M ≤ k)
    (hy2_lt : (2 ^ (128 * A)) ^ 2 < M)
    (h2W_le : 2 * ((2 ^ (128 * A)) ^ 2).factorial ≤ k)
    (h32Py_le : 32 * primorial (2 ^ (128 * A)) ≤ k) :
    ∃ S : Finset ℕ,
      (∀ s ∈ S, 1 ≤ s ∧ s ≤ ((2 ^ (128 * A)) ^ 2).factorial * (A * k) ∧ ¬ (M ∣ s)) ∧
      (∀ d ∈ Finset.Icc 1 (A * k), ¬ (M ∣ d) → ∃ s ∈ S, d ∣ s ∧ s / d ≤ k - M) ∧
      4 * S.card < M := by
  classical
  set y : ℕ := 2 ^ (128 * A)
  set Py : ℕ := primorial y
  set W : ℕ := (y ^ 2).factorial
  have hy_pos : 0 < y := by positivity
  have hW_pos : 0 < W := Nat.factorial_pos _
  have hPy_pos : 0 < Py := primorial_pos y
  have hk_pos : 0 < k := by omega
  have hM_ndvd_W : ¬ (M ∣ W) := by
    rw [Nat.Prime.dvd_factorial hM]
    omega
  let S_A : Finset ℕ :=
    ((Finset.Icc 1 (A * k)).filter fun v => Nat.Coprime v Py ∧ ¬ (M ∣ v)).image (fun v => W * v)
  let S_B : Finset ℕ :=
    (Finset.Icc 1 (A * k)).filter fun d =>
      ¬ (M ∣ d) ∧ ∃ p ∈ primesUpTo y, y ^ 2 < p ^ (d.factorization p)
  let S : Finset ℕ := S_A ∪ S_B
  refine ⟨S, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with hsA | hsB
    · rcases Finset.mem_image.mp hsA with ⟨v, hv, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hv
      refine ⟨Nat.mul_pos hW_pos hv.1.1, Nat.mul_le_mul_left W hv.1.2, ?_⟩
      intro hMmul
      rcases hM.dvd_mul.mp hMmul with hMW | hMv
      · exact hM_ndvd_W hMW
      · exact hv.2.2 hMv
    · simp only [S_B, Finset.mem_filter, Finset.mem_Icc] at hsB
      refine ⟨hsB.1.1, ?_, hsB.2.1⟩
      exact le_trans hsB.1.2 (Nat.le_mul_of_pos_left (A * k) hW_pos)
  · intro d hd hMd
    simp only [Finset.mem_Icc] at hd
    by_cases hcase : ∃ p ∈ primesUpTo y, y ^ 2 < p ^ (d.factorization p)
    · have hdB : d ∈ S_B := by
        simp only [S_B, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hd, hMd, hcase⟩
      refine ⟨d, Finset.mem_union_right _ hdB, dvd_rfl, ?_⟩
      rw [Nat.div_self hd.1]
      have : 2 ≤ M := hM.two_le
      omega
    · push Not at hcase
      let u_d : ℕ := ∏ p ∈ primesUpTo y, p ^ (d.factorization p)
      let v_d : ℕ := ∏ p ∈ d.factorization.support \ primesUpTo y, p ^ (d.factorization p)
      have hu_eq : u_d = ∏ p ∈ d.factorization.support ∩ primesUpTo y, p ^ (d.factorization p) := by
        symm
        refine Finset.prod_subset Finset.inter_subset_right ?_
        intro p hp hp_not
        have hnot_supp : p ∉ d.factorization.support := by
          intro hmem
          exact hp_not (Finset.mem_inter.mpr ⟨hmem, hp⟩)
        have hz : d.factorization p = 0 := by
          simpa only [Finsupp.mem_support_iff, ne_eq, not_not] using hnot_supp
        rw [hz, pow_zero]
      have huv : u_d * v_d = d := by
        rw [hu_eq]
        have hdisj : Disjoint (d.factorization.support ∩ primesUpTo y)
            (d.factorization.support \ primesUpTo y) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_inter, Finset.mem_sdiff] at hp1 hp2
          exact hp2.2 hp1.2
        have hunion : (d.factorization.support ∩ primesUpTo y) ∪
            (d.factorization.support \ primesUpTo y) = d.factorization.support := by
          ext p
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        rw [← Finset.prod_union hdisj, hunion]
        exact Nat.prod_factorization_pow_eq_self (by omega)
      have hu_dvd_W : u_d ∣ W := by
        refine prod_pow_dvd_factorial (primesUpTo y) ?_ d (y ^ 2) hcase
        intro p hp
        simp only [primesUpTo, Finset.mem_filter] at hp
        exact hp.2
      have hv_cop : Nat.Coprime v_d Py := by
        unfold Py primorial
        refine Nat.Coprime.prod_right fun q hq => ?_
        refine Nat.Coprime.prod_left fun p hp => ?_
        simp only [Finset.mem_sdiff] at hp
        simp only [primesUpTo, Finset.mem_filter] at hq
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp.1
        refine Nat.Coprime.pow_left _ ?_
        refine (Nat.coprime_primes hp_prime hq.2).2 ?_
        intro heq
        subst heq
        exact hp.2 (by simpa [primesUpTo] using hq)
      have hv_dvd_d : v_d ∣ d := ⟨u_d, by rw [← huv, mul_comm]⟩
      have hv_pos : 1 ≤ v_d := Nat.pos_of_ne_zero fun hz => by
        rw [hz, mul_zero] at huv
        omega
      have hv_le : v_d ≤ A * k := le_trans (Nat.le_of_dvd hd.1 hv_dvd_d) hd.2
      have hMv : ¬ (M ∣ v_d) := fun h => hMd (dvd_trans h hv_dvd_d)
      have hWv_mem : W * v_d ∈ S_A := by
        refine Finset.mem_image.mpr ⟨v_d, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hv_pos, hv_le⟩, hv_cop, hMv⟩
      refine ⟨W * v_d, Finset.mem_union_left _ hWv_mem, ?_, ?_⟩
      · rcases hu_dvd_W with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        calc
          W * v_d = (u_d * q) * v_d := by rw [hq]
          _ = (u_d * v_d) * q := by ring
          _ = d * q := by rw [huv]
      · rcases hu_dvd_W with ⟨q, hq⟩
        have hq_eq : W * v_d = d * q := by
          calc
            W * v_d = (u_d * q) * v_d := by rw [hq]
            _ = (u_d * v_d) * q := by ring
            _ = d * q := by rw [huv]
        rw [hq_eq, Nat.mul_div_cancel_left q hd.1]
        have hu_pos : 0 < u_d := Nat.pos_of_ne_zero fun hz => by
          rw [hz, zero_mul] at huv
          omega
        have hq_le_W : q ≤ W := by
          have : q ∣ W := ⟨u_d, by rw [hq, mul_comm]⟩
          exact Nat.le_of_dvd hW_pos this
        omega
  · have hSA_card : (S_A.card : ℝ) ≤ (k : ℝ) / 64 + (k : ℝ) / 32 := by
      have h1 : S_A.card ≤ ((Finset.Icc 1 (A * k)).filter fun v => Nat.Coprime v Py).card := by
        refine le_trans Finset.card_image_le (Finset.card_le_card ?_)
        intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.1⟩
      have h2 := le_trans h1 (card_coprime_Icc_le (A * k) Py hPy_pos)
      have h2r : (S_A.card : ℝ) ≤ ((A * k / Py + 1 : ℕ) : ℝ) * (Py.totient : ℝ) := by
        exact_mod_cast h2
      have hPy_r : (0 : ℝ) < (Py : ℝ) := by exact_mod_cast hPy_pos
      have hdiv_le : ((A * k / Py + 1 : ℕ) : ℝ) ≤ ((A * k : ℕ) : ℝ) / (Py : ℝ) + 1 := by
        have hcast : ((A * k / Py : ℕ) : ℝ) ≤ ((A * k : ℕ) : ℝ) / (Py : ℝ) := Nat.cast_div_le
        push_cast
        push_cast at hcast
        linarith
      have htot_nonneg : (0 : ℝ) ≤ (Py.totient : ℝ) := by positivity
      have h3 : (S_A.card : ℝ) ≤ (((A * k : ℕ) : ℝ) / (Py : ℝ) + 1) * (Py.totient : ℝ) :=
        le_trans h2r (mul_le_mul_of_nonneg_right hdiv_le htot_nonneg)
      have h4 : (((A * k : ℕ) : ℝ) / (Py : ℝ) + 1) * (Py.totient : ℝ) =
          ((A * k : ℕ) : ℝ) * ((Py.totient : ℝ) / (Py : ℝ)) + (Py.totient : ℝ) := by
        field_simp
      have htot_div := totient_primorial_div_le (128 * A)
      change ((Py.totient : ℝ) / (Py : ℝ)) ≤ 1 / (1 + ((128 * A : ℕ) : ℝ) / 2) at htot_div
      have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      have hden : (1 : ℝ) / (1 + ((128 * A : ℕ) : ℝ) / 2) ≤ 1 / (64 * (A : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast
        linarith
      have htot_div2 : (Py.totient : ℝ) / (Py : ℝ) ≤ 1 / (64 * (A : ℝ)) := le_trans htot_div hden
      have hAK_nonneg : (0 : ℝ) ≤ ((A * k : ℕ) : ℝ) := by positivity
      have hterm1 : ((A * k : ℕ) : ℝ) * ((Py.totient : ℝ) / (Py : ℝ)) ≤ (k : ℝ) / 64 := by
        have hmul := mul_le_mul_of_nonneg_left htot_div2 hAK_nonneg
        have heq : ((A * k : ℕ) : ℝ) * (1 / (64 * (A : ℝ))) = (k : ℝ) / 64 := by
          push_cast
          field_simp
        linarith
      have htot_le_Py : (Py.totient : ℝ) ≤ (Py : ℝ) := by exact_mod_cast Nat.totient_le Py
      have hPy_le_k32 : (Py : ℝ) ≤ (k : ℝ) / 32 := by
        have : (32 * Py : ℝ) ≤ (k : ℝ) := by exact_mod_cast h32Py_le
        linarith
      linarith
    have hSB_card : (S_B.card : ℝ) ≤ (k : ℝ) / 64 := by
      have hsub : S_B ⊆ (primesUpTo y).biUnion fun p =>
          (Finset.Icc 1 (A * k)).filter fun d => y ^ 2 < p ^ (d.factorization p) := by
        intro d hd
        simp only [S_B, Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd.2.2 with ⟨p, hp, hpow⟩
        refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hd.1, hpow⟩
      have hcard_bi : S_B.card ≤ ∑ p ∈ primesUpTo y,
          ((Finset.Icc 1 (A * k)).filter fun d => y ^ 2 < p ^ (d.factorization p)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hper_prime : ∀ p ∈ primesUpTo y,
          ((Finset.Icc 1 (A * k)).filter fun d => y ^ 2 < p ^ (d.factorization p)).card ≤
            (A * k) / y ^ 2 := by
        intro p hp
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
        have hex : ∃ e : ℕ, y ^ 2 < p ^ e := by
          refine ⟨y ^ 2 + 1, ?_⟩
          have h1 : y ^ 2 + 1 < 2 ^ (y ^ 2 + 1) := Nat.lt_two_pow_self
          have h2 : 2 ^ (y ^ 2 + 1) ≤ p ^ (y ^ 2 + 1) := Nat.pow_le_pow_left hp.2.two_le _
          omega
        let e₀ := Nat.find hex
        have he₀ : y ^ 2 < p ^ e₀ := Nat.find_spec hex
        have hQ_pos : 0 < p ^ e₀ := pow_pos hp.2.pos e₀
        have hsub_p : ((Finset.Icc 1 (A * k)).filter fun d => y ^ 2 < p ^ (d.factorization p)) ⊆
            ((Finset.Icc 1 (A * k)).filter fun d => p ^ e₀ ∣ d) := by
          intro d hd
          simp only [Finset.mem_filter] at hd ⊢
          refine ⟨hd.1, ?_⟩
          have he_le : e₀ ≤ d.factorization p := Nat.find_min' hex hd.2
          exact dvd_trans (Nat.pow_dvd_pow p he_le) (Nat.ordProj_dvd d p)
        have hmult := card_multiples_Icc_le (A * k) (p ^ e₀) hQ_pos
        have hdiv_le : (A * k) / (p ^ e₀) ≤ (A * k) / y ^ 2 :=
          Nat.div_le_div_left he₀.le (pow_pos hy_pos 2)
        exact le_trans (Finset.card_le_card hsub_p) (le_trans hmult hdiv_le)
      have hsum_le : S_B.card ≤ (primesUpTo y).card * ((A * k) / y ^ 2) := by
        have := Finset.sum_le_sum hper_prime
        rw [Finset.sum_const, smul_eq_mul] at this
        exact le_trans hcard_bi this
      have hprimes_le : (primesUpTo y).card ≤ y := by
        have h1 : primesUpTo y ⊆ Finset.Icc 1 y := Finset.filter_subset _ _
        have h2 := Finset.card_le_card h1
        simpa [Nat.card_Icc] using h2
      have hnat_le : S_B.card ≤ y * ((A * k) / y ^ 2) :=
        le_trans hsum_le (Nat.mul_le_mul_right _ hprimes_le)
      have hreal1 : (S_B.card : ℝ) ≤ (y : ℝ) * (((A * k : ℕ) : ℝ) / ((y ^ 2 : ℕ) : ℝ)) := by
        have h1 : (S_B.card : ℝ) ≤ ((y * ((A * k) / y ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat_le
        have h2 : (((A * k) / y ^ 2 : ℕ) : ℝ) ≤ ((A * k : ℕ) : ℝ) / ((y ^ 2 : ℕ) : ℝ) :=
          Nat.cast_div_le
        have hy_nonneg : (0 : ℝ) ≤ (y : ℝ) := by positivity
        calc
          (S_B.card : ℝ) ≤ (y : ℝ) * (((A * k) / y ^ 2 : ℕ) : ℝ) := by
            push_cast at h1
            exact h1
          _ ≤ (y : ℝ) * (((A * k : ℕ) : ℝ) / ((y ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hy_nonneg
      have hy_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
      have hreal2 : (y : ℝ) * (((A * k : ℕ) : ℝ) / ((y ^ 2 : ℕ) : ℝ)) =
          ((A * k : ℕ) : ℝ) / (y : ℝ) := by
        push_cast
        field_simp
      have h64A_le : (64 * A : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast linear_le_two_pow A hA
      have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      have hdiv_y : ((A * k : ℕ) : ℝ) / (y : ℝ) ≤ ((A * k : ℕ) : ℝ) / (64 * (A : ℝ)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by simpa using h64A_le)
      have hsimp : ((A * k : ℕ) : ℝ) / (64 * (A : ℝ)) = (k : ℝ) / 64 := by
        push_cast
        field_simp
      linarith
    have hS_le : (S.card : ℝ) ≤ (k : ℝ) / 16 := by
      have hcard_union : (S.card : ℝ) ≤ (S_A.card : ℝ) + (S_B.card : ℝ) := by
        exact_mod_cast Finset.card_union_le S_A S_B
      linarith
    have h16S : 16 * S.card ≤ k := by
      have : ((16 * S.card : ℕ) : ℝ) ≤ (k : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    omega

end StrideSet

section LaneMatching

lemma exists_disjoint_lane_pairs (M : ℕ) [NeZero M] (m : ℕ) (hm : 4 * m ≤ M)
    (s : Fin m → ZMod M) (hs : ∀ i, s i ≠ 0) :
    ∃ r : Fin m → ZMod M, Function.Injective (Sum.elim r fun i => r i + s i) := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro a b
    cases a with
    | inl i => exact Fin.elim0 i
    | inr i => exact Fin.elim0 i
  | succ m ih =>
    have hm' : 4 * m ≤ M := by omega
    have hs' : ∀ i : Fin m, s i.castSucc ≠ 0 := fun i => hs i.castSucc
    rcases ih hm' (fun i => s i.castSucc) hs' with ⟨r₀, hr₀⟩
    let phi : Fin m ⊕ Fin m → ZMod M := Sum.elim r₀ (fun i => r₀ i + s i.castSucc)
    let U : Finset (ZMod M) := Finset.univ.image phi
    let bad : Finset (ZMod M) := U ∪ U.image (fun y => y - s (Fin.last m))
    have hU_card : U.card ≤ 2 * m := by
      calc
        U.card ≤ (Finset.univ : Finset (Fin m ⊕ Fin m)).card := Finset.card_image_le
        _ = 2 * m := by
          rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
          ring
    have hbad_card : bad.card ≤ 4 * m := by
      calc
        bad.card ≤ U.card + (U.image (fun y => y - s (Fin.last m))).card := Finset.card_union_le _ _
        _ ≤ U.card + U.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 2 * m + 2 * m := Nat.add_le_add hU_card hU_card
        _ = 4 * m := by ring
    have hex : ∃ x : ZMod M, x ∉ bad := by
      by_contra hnot
      push Not at hnot
      have hsub : (Finset.univ : Finset (ZMod M)) ⊆ bad := fun y _ => hnot y
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, ZMod.card] at hle
      omega
    rcases hex with ⟨x, hx_not_bad⟩
    have hx_not_U : x ∉ U := fun h => hx_not_bad (Finset.mem_union_left _ h)
    have hx_plus_not_U : x + s (Fin.last m) ∉ U := by
      intro hmem
      have : x ∈ U.image (fun y => y - s (Fin.last m)) := by
        refine Finset.mem_image.mpr ⟨x + s (Fin.last m), hmem, ?_⟩
        ring
      exact hx_not_bad (Finset.mem_union_right _ this)
    let r : Fin (m + 1) → ZMod M := Fin.lastCases x r₀
    let f : Fin (m + 1) ⊕ Fin (m + 1) → ZMod M := Sum.elim r (fun i => r i + s i)
    have hr_last : r (Fin.last m) = x := by simp [r]
    have hr_cast : ∀ i : Fin m, r i.castSucc = r₀ i := fun i => by simp [r]
    have hphi_inl : ∀ i : Fin m, f (Sum.inl i.castSucc) = phi (Sum.inl i) := by
      intro i
      simp [f, phi, hr_cast]
    have hphi_inr : ∀ i : Fin m, f (Sum.inr i.castSucc) = phi (Sum.inr i) := by
      intro i
      simp [f, phi, hr_cast]
    have honly_x : ∀ b, f b = x → b = Sum.inl (Fin.last m) := by
      intro b hb
      cases b with
      | inl j =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast j =>
          exfalso
          apply hx_not_U
          rw [← hb, hphi_inl]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      | inr j =>
        cases j using Fin.lastCases with
        | last =>
          exfalso
          simp [f, hr_last] at hb
          exact hs (Fin.last m) hb
        | cast j =>
          exfalso
          apply hx_not_U
          rw [← hb, hphi_inr]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have honly_xp : ∀ b, f b = x + s (Fin.last m) → b = Sum.inr (Fin.last m) := by
      intro b hb
      cases b with
      | inl j =>
        cases j using Fin.lastCases with
        | last =>
          exfalso
          simp [f, hr_last] at hb
          exact hs (Fin.last m) hb
        | cast j =>
          exfalso
          apply hx_plus_not_U
          rw [← hb, hphi_inl]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      | inr j =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast j =>
          exfalso
          apply hx_plus_not_U
          rw [← hb, hphi_inr]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨r, ?_⟩
    intro a b hab
    change f a = f b at hab
    cases a with
    | inl ia =>
      cases ia using Fin.lastCases with
      | last =>
        have hax : f (Sum.inl (Fin.last m)) = x := by simp [f, hr_last]
        exact (honly_x b (hab.symm.trans hax)).symm
      | cast ia =>
        have haU : f (Sum.inl ia.castSucc) ∈ U := by
          rw [hphi_inl]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        cases b with
        | inl jb =>
          cases jb using Fin.lastCases with
          | last =>
            exfalso
            apply hx_not_U
            have hbx : f (Sum.inl (Fin.last m)) = x := by simp [f, hr_last]
            rwa [← hbx, ← hab]
          | cast jb =>
            have hinj : phi (Sum.inl ia) = phi (Sum.inl jb) := by
              rw [← hphi_inl, ← hphi_inl, hab]
            have hsum := hr₀ hinj
            cases hsum
            rfl
        | inr jb =>
          cases jb using Fin.lastCases with
          | last =>
            exfalso
            apply hx_plus_not_U
            have hbx : f (Sum.inr (Fin.last m)) = x + s (Fin.last m) := by simp [f, hr_last]
            rwa [← hbx, ← hab]
          | cast jb =>
            have hinj : phi (Sum.inl ia) = phi (Sum.inr jb) := by
              rw [← hphi_inl, ← hphi_inr, hab]
            have hsum := hr₀ hinj
            cases hsum
    | inr ia =>
      cases ia using Fin.lastCases with
      | last =>
        have hax : f (Sum.inr (Fin.last m)) = x + s (Fin.last m) := by simp [f, hr_last]
        exact (honly_xp b (hab.symm.trans hax)).symm
      | cast ia =>
        cases b with
        | inl jb =>
          cases jb using Fin.lastCases with
          | last =>
            exfalso
            apply hx_not_U
            have hbx : f (Sum.inl (Fin.last m)) = x := by simp [f, hr_last]
            rw [← hbx, ← hab, hphi_inr]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          | cast jb =>
            have hinj : phi (Sum.inr ia) = phi (Sum.inl jb) := by
              rw [← hphi_inr, ← hphi_inl, hab]
            have hsum := hr₀ hinj
            cases hsum
        | inr jb =>
          cases jb using Fin.lastCases with
          | last =>
            exfalso
            apply hx_plus_not_U
            have hbx : f (Sum.inr (Fin.last m)) = x + s (Fin.last m) := by simp [f, hr_last]
            rw [← hbx, ← hab, hphi_inr]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          | cast jb =>
            have hinj : phi (Sum.inr ia) = phi (Sum.inr jb) := by
              rw [← hphi_inr, ← hphi_inr, hab]
            have hsum := hr₀ hinj
            cases hsum
            rfl

end LaneMatching

section BlockColoring

abbrev BlockColor (m M : ℕ) := (Fin m × ℤ × ℤ) ⊕ (ZMod M × ℤ × ℤ)

noncomputable def colZ (M u m : ℕ) (s : Fin m → ℕ) (r : Fin m → ZMod M) (z : ℤ) :
    BlockColor m M :=
  if h1 : ∃ i : Fin m, (z : ZMod M) = r i then
    let i := Classical.choose h1
    let j := z / (M : ℤ)
    Sum.inl (i, j / (2 * (u : ℤ)), j % (u : ℤ))
  else if h2 : ∃ i : Fin m, (z : ZMod M) = r i + (s i : ZMod M) then
    let i := Classical.choose h2
    let j := (z - (s i : ℤ)) / (M : ℤ)
    Sum.inl (i, j / (2 * (u : ℤ)), j % (u : ℤ))
  else
    let j := z / (M : ℤ)
    Sum.inr ((z : ZMod M), j / (4 * (u : ℤ)), j % (u : ℤ))

private lemma lane_inj_helpers {M m : ℕ} {s : Fin m → ℕ} {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M))) :
    Function.Injective r ∧
      Function.Injective (fun i => r i + (s i : ZMod M)) ∧
      (∀ i j, r i ≠ r j + (s j : ZMod M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    exact Sum.inl.inj (hlane (by simpa using h))
  · intro i j h
    exact Sum.inr.inj (hlane (by simpa using h))
  · intro i j h
    have hcontra := @hlane (Sum.inl i) (Sum.inr j) (by simpa using h)
    cases hcontra

lemma colZ_eq_inl_of_r {M u m : ℕ} {s : Fin m → ℕ} {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M)))
    {z : ℤ} {i : Fin m} (hz : (z : ZMod M) = r i) :
    colZ M u m s r z =
      Sum.inl (i, (z / (M : ℤ)) / (2 * (u : ℤ)), (z / (M : ℤ)) % (u : ℤ)) := by
  classical
  have h1 : ∃ i' : Fin m, (z : ZMod M) = r i' := ⟨i, hz⟩
  have hchoose : Classical.choose h1 = i := by
    apply (lane_inj_helpers hlane).1
    exact (Classical.choose_spec h1).symm.trans hz
  simp only [colZ, dif_pos h1, hchoose]

lemma colZ_eq_inl_of_rs {M u m : ℕ} {s : Fin m → ℕ} {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M)))
    {z : ℤ} {i : Fin m} (hz : (z : ZMod M) = r i + (s i : ZMod M)) :
    colZ M u m s r z =
      Sum.inl (i, ((z - (s i : ℤ)) / (M : ℤ)) / (2 * (u : ℤ)),
        ((z - (s i : ℤ)) / (M : ℤ)) % (u : ℤ)) := by
  classical
  have hnot1 : ¬ ∃ i' : Fin m, (z : ZMod M) = r i' := by
    rintro ⟨i', hi'⟩
    exact (lane_inj_helpers hlane).2.2 i' i (hi'.symm.trans hz)
  have h2 : ∃ i' : Fin m, (z : ZMod M) = r i' + (s i' : ZMod M) := ⟨i, hz⟩
  have hchoose : Classical.choose h2 = i := by
    apply (lane_inj_helpers hlane).2.1
    exact (Classical.choose_spec h2).symm.trans hz
  simp only [colZ, dif_neg hnot1, dif_pos h2, hchoose]

lemma colZ_eq_inr {M u m : ℕ} {s : Fin m → ℕ} {r : Fin m → ZMod M}
    {z : ℤ} (hnot1 : ¬ ∃ i : Fin m, (z : ZMod M) = r i)
    (hnot2 : ¬ ∃ i : Fin m, (z : ZMod M) = r i + (s i : ZMod M)) :
    colZ M u m s r z =
      Sum.inr ((z : ZMod M), (z / (M : ℤ)) / (4 * (u : ℤ)), (z / (M : ℤ)) % (u : ℤ)) := by
  classical
  simp only [colZ, dif_neg hnot1, dif_neg hnot2]

lemma colZ_add_stride {M u m : ℕ} {s : Fin m → ℕ} {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M)))
    {y : ℤ} {i : Fin m} (hy : (y : ZMod M) = r i) :
    colZ M u m s r (y + (s i : ℤ)) = colZ M u m s r y := by
  have hy' : ((y + (s i : ℤ) : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
    push_cast
    rw [hy]
  rw [colZ_eq_inl_of_rs hlane hy', colZ_eq_inl_of_r hlane hy]
  simp

private lemma block_div_mod_iff (j b w c u : ℤ) (hc : 0 < c) (hu : 0 < u)
    (hw0 : 0 ≤ w) (hwu : w < u) :
    (j / (c * u) = b ∧ j % u = w) ↔ ∃ t : ℤ, 0 ≤ t ∧ t < c ∧ j = c * u * b + u * t + w := by
  constructor
  · rintro ⟨rfl, rfl⟩
    let r₁ := j % (c * u)
    have hr₁_nonneg : 0 ≤ r₁ := Int.emod_nonneg j (by positivity)
    have hr₁_lt : r₁ < c * u := Int.emod_lt_of_pos j (by positivity)
    have hr₁_mod : r₁ % u = j % u := by
      have hj : j = r₁ + u * (c * (j / (c * u))) := by
        have h := Int.mul_ediv_add_emod j (c * u)
        dsimp [r₁]
        linarith
      conv_rhs => rw [hj]
      rw [Int.add_mul_emod_self_left]
    let t := r₁ / u
    have ht0 : 0 ≤ t := Int.ediv_nonneg hr₁_nonneg (le_of_lt hu)
    have htc : t < c := by
      by_contra h
      have hc_le : c ≤ t := by omega
      have h1 : c * u ≤ u * t := by nlinarith
      have h2 := Int.mul_ediv_add_emod r₁ u
      have h3 : 0 ≤ r₁ % u := Int.emod_nonneg r₁ hu.ne'
      change u * t + r₁ % u = r₁ at h2
      linarith
    refine ⟨t, ht0, htc, ?_⟩
    have h1 := Int.mul_ediv_add_emod j (c * u)
    have h2 := Int.mul_ediv_add_emod r₁ u
    change u * t + r₁ % u = r₁ at h2
    linarith
  · rintro ⟨t, ht0, htc, rfl⟩
    have hrem0 : 0 ≤ u * t + w := by nlinarith
    have hremlt : u * t + w < c * u := by nlinarith
    refine ⟨?_, ?_⟩
    · have heq : c * u * b + u * t + w = (u * t + w) + (c * u) * b := by ring
      rw [heq, Int.add_mul_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt hrem0 hremlt,
        zero_add]
    · have heq : c * u * b + u * t + w = w + u * (c * b + t) := by ring
      rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hw0 hwu]

private lemma zmod_div_eq_iff (M : ℕ) [NeZero M] (w j : ℤ) (x₀ : ZMod M) :
    (w / (M : ℤ) = j ∧ (w : ZMod M) = x₀) ↔ w = (x₀.val : ℤ) + (M : ℤ) * j := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast NeZero.pos M
  have hx_lt : (x₀.val : ℤ) < (M : ℤ) := by exact_mod_cast x₀.val_lt
  have hx_nonneg : (0 : ℤ) ≤ (x₀.val : ℤ) := by positivity
  constructor
  · rintro ⟨rfl, rfl⟩
    have hmod : w % (M : ℤ) = ((w : ZMod M).val : ℤ) := by
      have hcast : ((w : ZMod M).val : ZMod M) = (w : ZMod M) := ZMod.natCast_zmod_val _
      have hmod_eq : (((w : ZMod M).val : ℤ) : ZMod M) = (w : ZMod M) := by simp
      rw [ZMod.intCast_eq_intCast_iff] at hmod_eq
      change ((w : ZMod M).val : ℤ) % (M : ℤ) = w % (M : ℤ) at hmod_eq
      rw [← hmod_eq, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (w : ZMod M).val_lt)]
    have hdiv := Int.mul_ediv_add_emod w (M : ℤ)
    linarith
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Int.add_mul_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt hx_nonneg hx_lt, zero_add]
    · push_cast
      simp

lemma colZ_step_Mu {M u m : ℕ} [NeZero M] (hu : 1 ≤ u) {s : Fin m → ℕ} {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M))) (y : ℤ) :
    colZ M u m s r y = colZ M u m s r (y + (M : ℤ) * u) ∨
      colZ M u m s r (y + (M : ℤ) * u) = colZ M u m s r (y + 2 * ((M : ℤ) * u)) := by
  have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hu_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hu_nonneg : (0 : ℤ) ≤ (u : ℤ) := le_of_lt hu_pos
  have hz1 : ((y + (M : ℤ) * u : ℤ) : ZMod M) = (y : ZMod M) := by
    push_cast
    simp
  have hz2 : ((y + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = (y : ZMod M) := by
    push_cast
    simp
  have step_div_mod : ∀ (j : ℤ),
      ((j + u) % u = j % u ∧ (j + 2 * u) % u = j % u) ∧
      ((j / (2 * u) = (j + u) / (2 * u)) ∨ ((j + u) / (2 * u) = (j + 2 * u) / (2 * u))) ∧
      ((j / (4 * u) = (j + u) / (4 * u)) ∨ ((j + u) / (4 * u) = (j + 2 * u) / (4 * u))) := by
    intro j
    have hm1 : (j + u) % u = j % u := by
      have : j + u = j + u * 1 := by ring
      rw [this, Int.add_mul_emod_self_left]
    have hm2 : (j + 2 * u) % u = j % u := by
      have : j + 2 * u = j + u * 2 := by ring
      rw [this, Int.add_mul_emod_self_left]
    have hd1 : (j + u) / u = j / u + 1 := by
      have : j + u = j + u * 1 := by ring
      rw [this, Int.add_mul_ediv_left _ _ hu_pos.ne']
    have hd2 : (j + 2 * u) / u = j / u + 2 := by
      have : j + 2 * u = j + u * 2 := by ring
      rw [this, Int.add_mul_ediv_left _ _ hu_pos.ne']
    have h2u : ∀ w : ℤ, w / (2 * (u : ℤ)) = (w / u) / 2 := fun w => by
      rw [mul_comm (2 : ℤ) u, ← Int.ediv_ediv_of_nonneg hu_nonneg]
    have h4u : ∀ w : ℤ, w / (4 * (u : ℤ)) = (w / u) / 4 := fun w => by
      rw [mul_comm (4 : ℤ) u, ← Int.ediv_ediv_of_nonneg hu_nonneg]
    refine ⟨⟨hm1, hm2⟩, ?_, ?_⟩
    · rw [h2u j, h2u (j + u), h2u (j + 2 * u), hd1, hd2]
      omega
    · rw [h4u j, h4u (j + u), h4u (j + 2 * u), hd1, hd2]
      omega
  by_cases h1 : ∃ i : Fin m, (y : ZMod M) = r i
  · rcases h1 with ⟨i, hi⟩
    have hi1 : ((y + (M : ℤ) * u : ℤ) : ZMod M) = r i := hz1.trans hi
    have hi2 : ((y + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i := hz2.trans hi
    rw [colZ_eq_inl_of_r hlane hi, colZ_eq_inl_of_r hlane hi1, colZ_eq_inl_of_r hlane hi2]
    have hdiv1 : (y + (M : ℤ) * u) / (M : ℤ) = y / (M : ℤ) + u :=
      Int.add_mul_ediv_left _ _ hM_ne
    have hdiv2 : (y + 2 * ((M : ℤ) * u)) / (M : ℤ) = y / (M : ℤ) + 2 * u := by
      have : y + 2 * ((M : ℤ) * u) = y + (M : ℤ) * (2 * u) := by ring
      rw [this, Int.add_mul_ediv_left _ _ hM_ne]
    rw [hdiv1, hdiv2]
    rcases step_div_mod (y / (M : ℤ)) with ⟨⟨hm1, hm2⟩, h2, _⟩
    rcases h2 with h2l | h2r
    · left; simp [h2l, hm1]
    · right; simp [h2r, hm1, hm2]
  · by_cases h2 : ∃ i : Fin m, (y : ZMod M) = r i + (s i : ZMod M)
    · rcases h2 with ⟨i, hi⟩
      have hi1 : ((y + (M : ℤ) * u : ℤ) : ZMod M) = r i + (s i : ZMod M) := hz1.trans hi
      have hi2 : ((y + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i + (s i : ZMod M) := hz2.trans hi
      rw [colZ_eq_inl_of_rs hlane hi, colZ_eq_inl_of_rs hlane hi1, colZ_eq_inl_of_rs hlane hi2]
      have hdiv1 : (y + (M : ℤ) * u - (s i : ℤ)) / (M : ℤ) = (y - (s i : ℤ)) / (M : ℤ) + u := by
        have : y + (M : ℤ) * u - (s i : ℤ) = (y - (s i : ℤ)) + (M : ℤ) * u := by ring
        rw [this, Int.add_mul_ediv_left _ _ hM_ne]
      have hdiv2 : (y + 2 * ((M : ℤ) * u) - (s i : ℤ)) / (M : ℤ) =
          (y - (s i : ℤ)) / (M : ℤ) + 2 * u := by
        have : y + 2 * ((M : ℤ) * u) - (s i : ℤ) = (y - (s i : ℤ)) + (M : ℤ) * (2 * u) := by ring
        rw [this, Int.add_mul_ediv_left _ _ hM_ne]
      rw [hdiv1, hdiv2]
      rcases step_div_mod ((y - (s i : ℤ)) / (M : ℤ)) with ⟨⟨hm1, hm2⟩, h2, _⟩
      rcases h2 with h2l | h2r
      · left; simp [h2l, hm1]
      · right; simp [h2r, hm1, hm2]
    · have h1_1 : ¬ ∃ i : Fin m, ((y + (M : ℤ) * u : ℤ) : ZMod M) = r i := by
        rwa [hz1]
      have h2_1 : ¬ ∃ i : Fin m, ((y + (M : ℤ) * u : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
        rwa [hz1]
      have h1_2 : ¬ ∃ i : Fin m, ((y + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i := by
        rwa [hz2]
      have h2_2 : ¬ ∃ i : Fin m, ((y + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
        rwa [hz2]
      rw [colZ_eq_inr h1 h2, colZ_eq_inr h1_1 h2_1, colZ_eq_inr h1_2 h2_2, hz1, hz2]
      have hdiv1 : (y + (M : ℤ) * u) / (M : ℤ) = y / (M : ℤ) + u :=
        Int.add_mul_ediv_left _ _ hM_ne
      have hdiv2 : (y + 2 * ((M : ℤ) * u)) / (M : ℤ) = y / (M : ℤ) + 2 * u := by
        have : y + 2 * ((M : ℤ) * u) = y + (M : ℤ) * (2 * u) := by ring
        rw [this, Int.add_mul_ediv_left _ _ hM_ne]
      rw [hdiv1, hdiv2]
      rcases step_div_mod (y / (M : ℤ)) with ⟨⟨hm1, hm2⟩, _, h4⟩
      rcases h4 with h4l | h4r
      · left; simp [h4l, hm1]
      · right; simp [h4r, hm1, hm2]

lemma colZ_fiber_card_four {M u m Smax : ℕ} [NeZero M] (hM_prime : Nat.Prime M) (hu : 1 ≤ u)
    {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i ∧ s i ≤ Smax ∧ ¬ (M ∣ s i))
    {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M)))
    (z₀ : ℤ) :
    ∃ F : Finset ℤ, F.card = 4 ∧ (∀ z : ℤ, colZ M u m s r z = colZ M u m s r z₀ ↔ z ∈ F) ∧
      (∀ z ∈ F, z₀ - (3 * (M : ℤ) * u + Smax) ≤ z ∧ z ≤ z₀ + (3 * (M : ℤ) * u + Smax)) := by
  have : Fact M.Prime := ⟨hM_prime⟩
  have hu_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_prime.pos
  have hMu_pos : (0 : ℤ) < (M : ℤ) * (u : ℤ) := by positivity
  have inl_fiber : ∀ (i : Fin m) (b w : ℤ) (hw0 : 0 ≤ w) (hwu : w < u),
      let x : ℤ := ((r i).val : ℤ) + (M : ℤ) * (2 * (u : ℤ) * b + w)
      let F : Finset ℤ := {x, x + (M : ℤ) * u, x + (s i : ℤ), x + (M : ℤ) * u + (s i : ℤ)}
      F.card = 4 ∧
      (∀ z : ℤ, colZ M u m s r z = Sum.inl (i, b, w) ↔ z ∈ F) := by
    intro i b w hw0 hwu x F
    have hs_ne : (s i : ZMod M) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact (hs i).2.2 h0
    have hmod_x : (x : ZMod M) = r i := by
      dsimp [x]
      push_cast
      simp
    have hmod_xMu : ((x + (M : ℤ) * u : ℤ) : ZMod M) = r i := by
      push_cast
      rw [hmod_x]
      simp
    have hmod_xs : ((x + (s i : ℤ) : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
      push_cast
      rw [hmod_x]
    have hmod_xMus : ((x + (M : ℤ) * u + (s i : ℤ) : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
      push_cast
      rw [hmod_x]
      simp
    have hne1 : x ≠ x + (M : ℤ) * u := by linarith
    have hne2 : x ≠ x + (s i : ℤ) := fun h => by
      have : (x : ZMod M) = ((x + (s i : ℤ) : ℤ) : ZMod M) :=
        congrArg (fun a : ℤ => (a : ZMod M)) h
      rw [hmod_x, hmod_xs] at this
      exact hs_ne (by linear_combination -this)
    have hne3 : x ≠ x + (M : ℤ) * u + (s i : ℤ) := fun h => by
      have : (x : ZMod M) = ((x + (M : ℤ) * u + (s i : ℤ) : ℤ) : ZMod M) :=
        congrArg (fun a : ℤ => (a : ZMod M)) h
      rw [hmod_x, hmod_xMus] at this
      exact hs_ne (by linear_combination -this)
    have hne4 : x + (M : ℤ) * u ≠ x + (s i : ℤ) := fun h => by
      have : ((x + (M : ℤ) * u : ℤ) : ZMod M) = ((x + (s i : ℤ) : ℤ) : ZMod M) :=
        congrArg (fun a : ℤ => (a : ZMod M)) h
      rw [hmod_xMu, hmod_xs] at this
      exact hs_ne (by linear_combination -this)
    have hne5 : x + (M : ℤ) * u ≠ x + (M : ℤ) * u + (s i : ℤ) := fun h => by
      have : ((x + (M : ℤ) * u : ℤ) : ZMod M) = ((x + (M : ℤ) * u + (s i : ℤ) : ℤ) : ZMod M) :=
        congrArg (fun a : ℤ => (a : ZMod M)) h
      rw [hmod_xMu, hmod_xMus] at this
      exact hs_ne (by linear_combination -this)
    have hne6 : x + (s i : ℤ) ≠ x + (M : ℤ) * u + (s i : ℤ) := by linarith
    have hcard : F.card = 4 := by
      dsimp [F]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne6]
      · simp [hne4, hne5]
      · simp [hne1, hne2, hne3]
    refine ⟨hcard, ?_⟩
    intro z
    constructor
    · intro hz
      by_cases h1 : ∃ i' : Fin m, (z : ZMod M) = r i'
      · rcases h1 with ⟨i', hi'⟩
        rw [colZ_eq_inl_of_r hlane hi'] at hz
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hz
        rcases hz with ⟨rfl, hb_eq, hw_eq⟩
        have hdm := (block_div_mod_iff (z / (M : ℤ)) b w 2 u (by norm_num) hu_pos hw0 hwu).mp
          ⟨hb_eq, hw_eq⟩
        rcases hdm with ⟨t, ht0, ht2, hjt⟩
        have hz_eq := (zmod_div_eq_iff M z (z / (M : ℤ)) (r i')).mp ⟨rfl, hi'⟩
        have ht_cases : t = 0 ∨ t = 1 := by omega
        rcases ht_cases with rfl | rfl
        · have : z = x := by dsimp [x]; rw [hz_eq, hjt]; ring
          subst this; simp [F]
        · have : z = x + (M : ℤ) * u := by dsimp [x]; rw [hz_eq, hjt]; ring
          subst this; simp [F]
      · by_cases h2 : ∃ i' : Fin m, (z : ZMod M) = r i' + (s i' : ZMod M)
        · rcases h2 with ⟨i', hi'⟩
          rw [colZ_eq_inl_of_rs hlane hi'] at hz
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hz
          rcases hz with ⟨rfl, hb_eq, hw_eq⟩
          have hdm := (block_div_mod_iff ((z - (s i' : ℤ)) / (M : ℤ)) b w 2 u
            (by norm_num) hu_pos hw0 hwu).mp ⟨hb_eq, hw_eq⟩
          rcases hdm with ⟨t, ht0, ht2, hjt⟩
          have hzs : ((z - (s i' : ℤ) : ℤ) : ZMod M) = r i' := by
            push_cast
            rw [hi']
            ring
          have hz_eq := (zmod_div_eq_iff M (z - (s i' : ℤ)) ((z - (s i' : ℤ)) / (M : ℤ)) (r i')).mp
            ⟨rfl, hzs⟩
          have ht_cases : t = 0 ∨ t = 1 := by omega
          rcases ht_cases with rfl | rfl
          · have : z = x + (s i' : ℤ) := by dsimp [x]; rw [hjt] at hz_eq; linarith
            subst this; simp [F]
          · have : z = x + (M : ℤ) * u + (s i' : ℤ) := by dsimp [x]; rw [hjt] at hz_eq; linarith
            subst this; simp [F]
        · rw [colZ_eq_inr h1 h2] at hz
          cases hz
    · intro hzF
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hzF
      rcases hzF with rfl | rfl | rfl | rfl
      · rw [colZ_eq_inl_of_r hlane hmod_x]
        have hx_div := ((zmod_div_eq_iff M x (2 * (u : ℤ) * b + w) (r i)).mpr rfl).1
        have hdm := (block_div_mod_iff (2 * (u : ℤ) * b + w) b w 2 u (by norm_num) hu_pos hw0 hwu).mpr
          ⟨0, le_rfl, by norm_num, by ring⟩
        rw [hx_div, hdm.1, hdm.2]
      · rw [colZ_eq_inl_of_r hlane hmod_xMu]
        have hx_eq : x + (M : ℤ) * u = ((r i).val : ℤ) + (M : ℤ) * (2 * (u : ℤ) * b + (u : ℤ) + w) := by
          dsimp [x]; ring
        have hx_div := ((zmod_div_eq_iff M (x + (M : ℤ) * u) (2 * (u : ℤ) * b + (u : ℤ) + w) (r i)).mpr hx_eq).1
        have hdm := (block_div_mod_iff (2 * (u : ℤ) * b + (u : ℤ) + w) b w 2 u
          (by norm_num) hu_pos hw0 hwu).mpr ⟨1, by norm_num, by norm_num, by ring⟩
        rw [hx_div, hdm.1, hdm.2]
      · rw [colZ_eq_inl_of_rs hlane hmod_xs]
        have hsub : x + (s i : ℤ) - (s i : ℤ) = x := by ring
        rw [hsub]
        have hx_div := ((zmod_div_eq_iff M x (2 * (u : ℤ) * b + w) (r i)).mpr rfl).1
        have hdm := (block_div_mod_iff (2 * (u : ℤ) * b + w) b w 2 u (by norm_num) hu_pos hw0 hwu).mpr
          ⟨0, le_rfl, by norm_num, by ring⟩
        rw [hx_div, hdm.1, hdm.2]
      · rw [colZ_eq_inl_of_rs hlane hmod_xMus]
        have hsub : x + (M : ℤ) * u + (s i : ℤ) - (s i : ℤ) = x + (M : ℤ) * u := by ring
        rw [hsub]
        have hx_eq : x + (M : ℤ) * u = ((r i).val : ℤ) + (M : ℤ) * (2 * (u : ℤ) * b + (u : ℤ) + w) := by
          dsimp [x]; ring
        have hx_div := ((zmod_div_eq_iff M (x + (M : ℤ) * u) (2 * (u : ℤ) * b + (u : ℤ) + w) (r i)).mpr hx_eq).1
        have hdm := (block_div_mod_iff (2 * (u : ℤ) * b + (u : ℤ) + w) b w 2 u
          (by norm_num) hu_pos hw0 hwu).mpr ⟨1, by norm_num, by norm_num, by ring⟩
        rw [hx_div, hdm.1, hdm.2]
  by_cases h1 : ∃ i : Fin m, (z₀ : ZMod M) = r i
  · rcases h1 with ⟨i, hi⟩
    have hcol := @colZ_eq_inl_of_r M u m s r hlane z₀ i hi
    let j := z₀ / (M : ℤ)
    let b := j / (2 * (u : ℤ))
    let w := j % (u : ℤ)
    have hw0 : 0 ≤ w := Int.emod_nonneg j hu_pos.ne'
    have hwu : w < u := Int.emod_lt_of_pos j hu_pos
    rcases inl_fiber i b w hw0 hwu with ⟨hcard, hiff⟩
    let x : ℤ := ((r i).val : ℤ) + (M : ℤ) * (2 * (u : ℤ) * b + w)
    let F : Finset ℤ := {x, x + (M : ℤ) * u, x + (s i : ℤ), x + (M : ℤ) * u + (s i : ℤ)}
    refine ⟨F, hcard, fun z => by rw [hcol]; exact hiff z, ?_⟩
    have hz₀F : z₀ ∈ F := (hiff z₀).mp hcol
    have hdiam : ∀ a ∈ F, ∀ c ∈ F, a - c ≤ 3 * (M : ℤ) * u + Smax := by
      have hs_le : (s i : ℤ) ≤ Smax := by exact_mod_cast (hs i).2.1
      have hs_nonneg : (0 : ℤ) ≤ (s i : ℤ) := by positivity
      intro a ha c hc
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at ha hc
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> nlinarith
    intro z hzF
    exact ⟨by linarith [hdiam z₀ hz₀F z hzF], by linarith [hdiam z hzF z₀ hz₀F]⟩
  · by_cases h2 : ∃ i : Fin m, (z₀ : ZMod M) = r i + (s i : ZMod M)
    · rcases h2 with ⟨i, hi⟩
      have hcol := @colZ_eq_inl_of_rs M u m s r hlane z₀ i hi
      let j := (z₀ - (s i : ℤ)) / (M : ℤ)
      let b := j / (2 * (u : ℤ))
      let w := j % (u : ℤ)
      have hw0 : 0 ≤ w := Int.emod_nonneg j hu_pos.ne'
      have hwu : w < u := Int.emod_lt_of_pos j hu_pos
      rcases inl_fiber i b w hw0 hwu with ⟨hcard, hiff⟩
      let x : ℤ := ((r i).val : ℤ) + (M : ℤ) * (2 * (u : ℤ) * b + w)
      let F : Finset ℤ := {x, x + (M : ℤ) * u, x + (s i : ℤ), x + (M : ℤ) * u + (s i : ℤ)}
      refine ⟨F, hcard, fun z => by rw [hcol]; exact hiff z, ?_⟩
      have hz₀F : z₀ ∈ F := (hiff z₀).mp hcol
      have hdiam : ∀ a ∈ F, ∀ c ∈ F, a - c ≤ 3 * (M : ℤ) * u + Smax := by
        have hs_le : (s i : ℤ) ≤ Smax := by exact_mod_cast (hs i).2.1
        have hs_nonneg : (0 : ℤ) ≤ (s i : ℤ) := by positivity
        intro a ha c hc
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at ha hc
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> nlinarith
      intro z hzF
      exact ⟨by linarith [hdiam z₀ hz₀F z hzF], by linarith [hdiam z hzF z₀ hz₀F]⟩
    · have hcol := @colZ_eq_inr M u m s r z₀ h1 h2
      let res : ZMod M := (z₀ : ZMod M)
      let j := z₀ / (M : ℤ)
      let b := j / (4 * (u : ℤ))
      let w := j % (u : ℤ)
      have hw0 : 0 ≤ w := Int.emod_nonneg j hu_pos.ne'
      have hwu : w < u := Int.emod_lt_of_pos j hu_pos
      let x : ℤ := (res.val : ℤ) + (M : ℤ) * (4 * (u : ℤ) * b + w)
      let F : Finset ℤ := {x, x + (M : ℤ) * u, x + 2 * ((M : ℤ) * u), x + 3 * ((M : ℤ) * u)}
      have hcard : F.card = 4 := by
        dsimp [F]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; linarith
        · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith
        · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> linarith
      have hiff : ∀ z : ℤ, colZ M u m s r z = Sum.inr (res, b, w) ↔ z ∈ F := by
        intro z
        constructor
        · intro hz
          by_cases hz1 : ∃ i' : Fin m, (z : ZMod M) = r i'
          · rcases hz1 with ⟨i', hi'⟩
            rw [colZ_eq_inl_of_r hlane hi'] at hz
            cases hz
          · by_cases hz2 : ∃ i' : Fin m, (z : ZMod M) = r i' + (s i' : ZMod M)
            · rcases hz2 with ⟨i', hi'⟩
              rw [colZ_eq_inl_of_rs hlane hi'] at hz
              cases hz
            · rw [colZ_eq_inr hz1 hz2] at hz
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hz
              rcases hz with ⟨hres, hb_eq, hw_eq⟩
              have hdm := (block_div_mod_iff (z / (M : ℤ)) b w 4 u
                (by norm_num) hu_pos hw0 hwu).mp ⟨hb_eq, hw_eq⟩
              rcases hdm with ⟨t, ht0, ht4, hjt⟩
              have hz_eq := (zmod_div_eq_iff M z (z / (M : ℤ)) res).mp ⟨rfl, hres⟩
              have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
              rcases ht_cases with rfl | rfl | rfl | rfl
              · have : z = x := by dsimp [x]; rw [hz_eq, hjt]; ring
                subst this; simp [F]
              · have : z = x + (M : ℤ) * u := by dsimp [x]; rw [hz_eq, hjt]; ring
                subst this; simp [F]
              · have : z = x + 2 * ((M : ℤ) * u) := by dsimp [x]; rw [hz_eq, hjt]; ring
                subst this; simp [F]
              · have : z = x + 3 * ((M : ℤ) * u) := by dsimp [x]; rw [hz_eq, hjt]; ring
                subst this; simp [F]
        · intro hzF
          have hres_not1 : ¬ ∃ i : Fin m, res = r i := h1
          have hres_not2 : ¬ ∃ i : Fin m, res = r i + (s i : ZMod M) := h2
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hzF
          rcases hzF with rfl | rfl | rfl | rfl
          · have hmod : (x : ZMod M) = res := by dsimp [x]; push_cast; simp
            have hn1 : ¬ ∃ i : Fin m, (x : ZMod M) = r i := by rwa [hmod]
            have hn2 : ¬ ∃ i : Fin m, (x : ZMod M) = r i + (s i : ZMod M) := by rwa [hmod]
            rw [colZ_eq_inr hn1 hn2, hmod]
            have hx_div := ((zmod_div_eq_iff M x (4 * (u : ℤ) * b + w) res).mpr rfl).1
            have hdm := (block_div_mod_iff (4 * (u : ℤ) * b + w) b w 4 u
              (by norm_num) hu_pos hw0 hwu).mpr ⟨0, le_rfl, by norm_num, by ring⟩
            rw [hx_div, hdm.1, hdm.2]
          · have hx_eq : x + (M : ℤ) * u = (res.val : ℤ) + (M : ℤ) * (4 * (u : ℤ) * b + (u : ℤ) + w) := by
              dsimp [x]; ring
            have hmod : ((x + (M : ℤ) * u : ℤ) : ZMod M) = res := by
              rw [hx_eq]; push_cast; simp
            have hn1 : ¬ ∃ i : Fin m, ((x + (M : ℤ) * u : ℤ) : ZMod M) = r i := by rwa [hmod]
            have hn2 : ¬ ∃ i : Fin m, ((x + (M : ℤ) * u : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
              rwa [hmod]
            rw [colZ_eq_inr hn1 hn2, hmod]
            have hx_div := ((zmod_div_eq_iff M (x + (M : ℤ) * u)
              (4 * (u : ℤ) * b + (u : ℤ) + w) res).mpr hx_eq).1
            have hdm := (block_div_mod_iff (4 * (u : ℤ) * b + (u : ℤ) + w) b w 4 u
              (by norm_num) hu_pos hw0 hwu).mpr ⟨1, by norm_num, by norm_num, by ring⟩
            rw [hx_div, hdm.1, hdm.2]
          · have hx_eq : x + 2 * ((M : ℤ) * u) =
                (res.val : ℤ) + (M : ℤ) * (4 * (u : ℤ) * b + 2 * (u : ℤ) + w) := by
              dsimp [x]; ring
            have hmod : ((x + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = res := by
              rw [hx_eq]; push_cast; simp
            have hn1 : ¬ ∃ i : Fin m, ((x + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i := by
              rwa [hmod]
            have hn2 : ¬ ∃ i : Fin m, ((x + 2 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
              rwa [hmod]
            rw [colZ_eq_inr hn1 hn2, hmod]
            have hx_div := ((zmod_div_eq_iff M (x + 2 * ((M : ℤ) * u))
              (4 * (u : ℤ) * b + 2 * (u : ℤ) + w) res).mpr hx_eq).1
            have hdm := (block_div_mod_iff (4 * (u : ℤ) * b + 2 * (u : ℤ) + w) b w 4 u
              (by norm_num) hu_pos hw0 hwu).mpr ⟨2, by norm_num, by norm_num, by ring⟩
            rw [hx_div, hdm.1, hdm.2]
          · have hx_eq : x + 3 * ((M : ℤ) * u) =
                (res.val : ℤ) + (M : ℤ) * (4 * (u : ℤ) * b + 3 * (u : ℤ) + w) := by
              dsimp [x]; ring
            have hmod : ((x + 3 * ((M : ℤ) * u) : ℤ) : ZMod M) = res := by
              rw [hx_eq]; push_cast; simp
            have hn1 : ¬ ∃ i : Fin m, ((x + 3 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i := by
              rwa [hmod]
            have hn2 : ¬ ∃ i : Fin m, ((x + 3 * ((M : ℤ) * u) : ℤ) : ZMod M) = r i + (s i : ZMod M) := by
              rwa [hmod]
            rw [colZ_eq_inr hn1 hn2, hmod]
            have hx_div := ((zmod_div_eq_iff M (x + 3 * ((M : ℤ) * u))
              (4 * (u : ℤ) * b + 3 * (u : ℤ) + w) res).mpr hx_eq).1
            have hdm := (block_div_mod_iff (4 * (u : ℤ) * b + 3 * (u : ℤ) + w) b w 4 u
              (by norm_num) hu_pos hw0 hwu).mpr ⟨3, by norm_num, by norm_num, by ring⟩
            rw [hx_div, hdm.1, hdm.2]
      refine ⟨F, hcard, fun z => by rw [hcol]; exact hiff z, ?_⟩
      have hz₀F : z₀ ∈ F := (hiff z₀).mp hcol
      have hdiam : ∀ a ∈ F, ∀ c ∈ F, a - c ≤ 3 * (M : ℤ) * u + Smax := by
        have hSmax_nonneg : (0 : ℤ) ≤ (Smax : ℤ) := by positivity
        have hMu_nonneg : (0 : ℤ) ≤ (M : ℤ) * u := by positivity
        intro a ha c hc
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at ha hc
        have ha_lo : x ≤ a := by
          rcases ha with rfl | rfl | rfl | rfl <;> linarith
        have ha_hi : a ≤ x + 3 * ((M : ℤ) * u) := by
          rcases ha with rfl | rfl | rfl | rfl <;> linarith
        have hc_lo : x ≤ c := by
          rcases hc with rfl | rfl | rfl | rfl <;> linarith
        have hc_hi : c ≤ x + 3 * ((M : ℤ) * u) := by
          rcases hc with rfl | rfl | rfl | rfl <;> linarith
        linarith
      intro z hzF
      exact ⟨by linarith [hdiam z₀ hz₀F z hzF], by linarith [hdiam z hzF z₀ hz₀F]⟩

lemma c0_fiber_le_four {M u m Smax N : ℕ} [NeZero M] (hM_prime : Nat.Prime M) (hu : 1 ≤ u)
    {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i ∧ s i ≤ Smax ∧ ¬ (M ∣ s i))
    {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M)))
    (col : BlockColor m M) :
    (Finset.univ.filter fun i : Fin N => colZ M u m s r (i.val : ℤ) = col).card ≤ 4 := by
  let fib := Finset.univ.filter fun i : Fin N => colZ M u m s r (i.val : ℤ) = col
  by_cases hempty : fib.Nonempty
  · rcases hempty with ⟨i₀, hi₀⟩
    simp only [fib, Finset.mem_filter] at hi₀
    rcases colZ_fiber_card_four hM_prime hu hs hlane (i₀.val : ℤ) with ⟨F, hF_card, hF_iff, _⟩
    let g : Fin N → ℤ := fun i => (i.val : ℤ)
    have hmaps : Set.MapsTo g fib F := by
      intro i hi
      simp only [fib, Finset.mem_coe, Finset.mem_filter] at hi
      simp only [Finset.mem_coe, g]
      rw [← hF_iff]
      exact hi.2.trans hi₀.2.symm
    have hinj : Set.InjOn g fib := by
      intro i _ j _ hij
      exact Fin.ext (Int.ofNat.inj hij)
    exact le_trans (Finset.card_le_card_of_injOn g hmaps hinj) hF_card.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    change fib.card ≤ 4
    rw [hempty]
    norm_num

lemma c0_four_fibers_count {M u m Smax N : ℕ} [NeZero M] (hM_prime : Nat.Prime M) (hu : 1 ≤ u)
    {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i ∧ s i ≤ Smax ∧ ¬ (M ∣ s i))
    {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M)))
    (hN : 2 * (3 * M * u + Smax) + 60 ≤ N) :
    let c₀ : Fin N → BlockColor m M := fun i => colZ M u m s r (i.val : ℤ)
    15 ≤ ((Finset.univ.image c₀).filter fun col =>
      (Finset.univ.filter fun i => c₀ i = col).card = 4).card := by
  intro c₀
  let Δ : ℕ := 3 * M * u + Smax
  let I : Finset (Fin N) := Finset.univ.filter fun i => Δ ≤ i.val ∧ i.val + Δ < N
  let fourCols : Finset (BlockColor m M) :=
    (Finset.univ.image c₀).filter fun col => (Finset.univ.filter fun i => c₀ i = col).card = 4
  have hI_card : 60 ≤ I.card := by
    let J := Finset.Ico Δ (N - Δ)
    have hcardJ : J.card = N - 2 * Δ := by
      rw [Nat.card_Ico]
      omega
    have hI_eq : I.card ≥ J.card := by
      have hg_inj : Set.InjOn (fun x => if hx : x < N then (⟨x, hx⟩ : Fin N) else ⟨0, by omega⟩) J := by
        intro x₁ hx₁ x₂ hx₂ h
        simp only [J, Finset.mem_coe, Finset.mem_Ico] at hx₁ hx₂
        have hx1N : x₁ < N := by omega
        have hx2N : x₂ < N := by omega
        simp only [dif_pos hx1N, dif_pos hx2N, Fin.mk.injEq] at h
        exact h
      have hsub : Set.MapsTo (fun x => if hx : x < N then (⟨x, hx⟩ : Fin N) else ⟨0, by omega⟩) J I := by
        intro x hx
        simp only [J, Finset.mem_coe, Finset.mem_Ico] at hx
        have hxN : x < N := by omega
        simp only [dif_pos hxN, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact Finset.card_le_card_of_injOn _ hsub hg_inj
    omega
  have hI_sub : I ⊆ fourCols.biUnion fun col => Finset.univ.filter fun i => c₀ i = col := by
    intro i hi
    simp only [I, Finset.mem_filter] at hi
    refine Finset.mem_biUnion.mpr ⟨c₀ i, ?_, ?_⟩
    · simp only [fourCols, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨i, rfl⟩, ?_⟩
      rcases colZ_fiber_card_four hM_prime hu hs hlane (i.val : ℤ) with ⟨F, hF_card, hF_iff, hF_bd⟩
      have hbij : (Finset.univ.filter fun j : Fin N => c₀ j = c₀ i).card = F.card := by
        refine Finset.card_bij (fun j _ => (j.val : ℤ)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter] at hj
          exact (hF_iff (j.val : ℤ)).mp hj.2
        · intro j₁ _ j₂ _ h
          exact Fin.ext (Int.ofNat.inj h)
        · intro z hz
          have hz_bd := hF_bd z hz
          have hz0 : (0 : ℤ) ≤ z := by
            have : (Δ : ℤ) ≤ (i.val : ℤ) := by exact_mod_cast hi.2.1
            have : (Δ : ℤ) = 3 * (M : ℤ) * u + Smax := by simp [Δ]
            linarith
          have hzN : z < (N : ℤ) := by
            have : (i.val : ℤ) + (Δ : ℤ) < (N : ℤ) := by exact_mod_cast hi.2.2
            have : (Δ : ℤ) = 3 * (M : ℤ) * u + Smax := by simp [Δ]
            linarith
          refine ⟨⟨z.toNat, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change colZ M u m s r ((z.toNat : ℕ) : ℤ) = colZ M u m s r (i.val : ℤ)
            have hz_cast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
            rw [hz_cast]
            exact (hF_iff z).mpr hz
          · exact Int.toNat_of_nonneg hz0
      rw [hbij, hF_card]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hle1 : I.card ≤ ∑ col ∈ fourCols, (Finset.univ.filter fun i => c₀ i = col).card :=
    le_trans (Finset.card_le_card hI_sub) Finset.card_biUnion_le
  have hsum_eq : ∑ col ∈ fourCols, (Finset.univ.filter fun i => c₀ i = col).card = 4 * fourCols.card := by
    have hconst : ∀ col ∈ fourCols, (Finset.univ.filter fun i => c₀ i = col).card = 4 := by
      intro col hcol
      simp only [fourCols, Finset.mem_filter] at hcol
      exact hcol.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  change 15 ≤ fourCols.card
  omega

lemma c0_no_rainbow_AP {C A M u m k N : ℕ} [NeZero M] (hM_prime : Nat.Prime M)
    (hk3 : 3 ≤ k) (hA : 1 ≤ A) (hCA : 54 * C ≤ A) (hu : 1 ≤ u)
    (hN_le : N ≤ 36 * C * k ^ 2)
    (hk_lt : k < 4 * M) (hM_le : M ≤ k) (h2u_le : 2 * u ≤ k - 1)
    {s : Fin m → ℕ}
    (hs_cov : ∀ d ∈ Finset.Icc 1 (A * k), ¬ (M ∣ d) → ∃ i : Fin m, d ∣ s i ∧ s i / d ≤ k - M)
    (hs_pos : ∀ i, 1 ≤ s i)
    (hdvd_u : ∀ d', 1 ≤ d' → d' < 4 * A → d' ∣ u)
    {r : Fin m → ZMod M}
    (hlane : Function.Injective (Sum.elim r fun i => r i + (s i : ZMod M))) :
    let c₀ : Fin N → BlockColor m M := fun i => colZ M u m s r (i.val : ℤ)
    ∀ a d : ℕ, 1 ≤ d → ∀ h : a + (k - 1) * d < N,
      ¬ Function.Injective fun i : Fin k =>
        c₀ ⟨a + i * d, lt_of_le_of_lt (by
          have := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt i.isLt)
          omega) h⟩ := by
  intro c₀ a d hd1 h h_inj
  have hd_lt_Ak : d < A * k := by
    have hkd : (k - 1) * d < 36 * C * k ^ 2 := by omega
    have hk_two_thirds : 2 * k ≤ 3 * (k - 1) := by omega
    have h1 : 2 * k * d ≤ 3 * ((k - 1) * d) := by
      calc
        2 * k * d = (2 * k) * d := by ring
        _ ≤ (3 * (k - 1)) * d := Nat.mul_le_mul_right d hk_two_thirds
        _ = 3 * ((k - 1) * d) := by ring
    have h2 : 3 * ((k - 1) * d) < 3 * (36 * C * k ^ 2) := Nat.mul_lt_mul_of_pos_left hkd (by norm_num)
    have h3 : 3 * (36 * C * k ^ 2) ≤ 2 * (A * k) * k := by
      calc
        3 * (36 * C * k ^ 2) = 2 * (54 * C) * k * k := by ring
        _ ≤ 2 * A * k * k := by nlinarith
        _ = 2 * (A * k) * k := by ring
    nlinarith
  by_cases hMd : M ∣ d
  · rcases hMd with ⟨d', rfl⟩
    have hd'_pos : 1 ≤ d' := by
      by_contra h0
      have : d' = 0 := by omega
      subst this
      omega
    have hd'_lt : d' < 4 * A := by
      have hMd'_lt : M * d' < (4 * A) * M := by
        calc
          M * d' < A * k := hd_lt_Ak
          _ < A * (4 * M) := Nat.mul_lt_mul_of_pos_left hk_lt hA
          _ = (4 * A) * M := by ring
      nlinarith
    have hd'_dvd_u : d' ∣ u := hdvd_u d' hd'_pos hd'_lt
    rcases hd'_dvd_u with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      subst this
      omega
    have hq_le_u : q ≤ u := by
      have : d' * q = u := hq.symm
      nlinarith
    have h2q_lt_k : 2 * q < k := by omega
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨q, by omega⟩
    let i₂ : Fin k := ⟨2 * q, by omega⟩
    have hstep := colZ_step_Mu hu hlane (a : ℤ)
    have hqMd' : (q : ℤ) * ((M : ℤ) * (d' : ℤ)) = (M : ℤ) * (u : ℤ) := by
      have hqu : d' * q = u := hq.symm
      have hquz : (d' : ℤ) * (q : ℤ) = (u : ℤ) := by exact_mod_cast hqu
      calc
        (q : ℤ) * ((M : ℤ) * (d' : ℤ)) = (M : ℤ) * ((d' : ℤ) * (q : ℤ)) := by ring
        _ = (M : ℤ) * (u : ℤ) := by rw [hquz]
    have h2qMd' : (2 * (q : ℤ)) * ((M : ℤ) * (d' : ℤ)) = 2 * ((M : ℤ) * (u : ℤ)) := by
      linarith
    have hc0 : c₀ ⟨a + i₀.val * (M * d'), lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right (M * d') (Nat.le_sub_one_of_lt i₀.isLt)
        omega) h⟩ = colZ M u m s r (a : ℤ) := by
      simp [c₀, i₀]
    have hc1 : c₀ ⟨a + i₁.val * (M * d'), lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right (M * d') (Nat.le_sub_one_of_lt i₁.isLt)
        omega) h⟩ = colZ M u m s r ((a : ℤ) + (M : ℤ) * u) := by
      dsimp [c₀, i₁]
      congr 1
      linarith
    have hc2 : c₀ ⟨a + i₂.val * (M * d'), lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right (M * d') (Nat.le_sub_one_of_lt i₂.isLt)
        omega) h⟩ = colZ M u m s r ((a : ℤ) + 2 * ((M : ℤ) * u)) := by
      dsimp [c₀, i₂]
      congr 1
      linarith
    rcases hstep with h01 | h12
    · have hinj01 : i₀ = i₁ := h_inj (by dsimp only; rw [hc0, hc1, h01])
      have : (0 : ℕ) = q := congrArg Fin.val hinj01
      omega
    · have hinj12 : i₁ = i₂ := h_inj (by dsimp only; rw [hc1, hc2, h12])
      have : q = 2 * q := congrArg Fin.val hinj12
      omega
  · have hd_mem : d ∈ Finset.Icc 1 (A * k) := Finset.mem_Icc.mpr ⟨hd1, hd_lt_Ak.le⟩
    rcases hs_cov d hd_mem hMd with ⟨i, hd_dvd, hdiv_le⟩
    let q := s i / d
    have hq_le : q ≤ k - M := hdiv_le
    have hs_i_pos : 1 ≤ s i := hs_pos i
    have hqd : q * d = s i := Nat.div_mul_cancel hd_dvd
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [this, zero_mul] at hqd
      omega
    have : Fact M.Prime := ⟨hM_prime⟩
    have hd_zmod_ne : (d : ZMod M) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact hMd h0
    let jZ : ZMod M := (r i - (a : ZMod M)) * (d : ZMod M)⁻¹
    let j : ℕ := jZ.val
    have hj_lt : j < M := ZMod.val_lt jZ
    have hjq_lt : j + q < k := by omega
    let i₁ : Fin k := ⟨j, by omega⟩
    let i₂ : Fin k := ⟨j + q, hjq_lt⟩
    have hmod_y : (((a + j * d : ℕ) : ℤ) : ZMod M) = r i := by
      push_cast
      have hj_cast : (j : ZMod M) = jZ := ZMod.natCast_zmod_val jZ
      rw [hj_cast]
      dsimp [jZ]
      calc
        (a : ZMod M) + (r i - (a : ZMod M)) * (d : ZMod M)⁻¹ * (d : ZMod M)
            = (a : ZMod M) + (r i - (a : ZMod M)) * ((d : ZMod M)⁻¹ * (d : ZMod M)) := by ring
        _ = (a : ZMod M) + (r i - (a : ZMod M)) * 1 := by rw [ZMod.inv_mul_of_unit _ (isUnit_iff_ne_zero.mpr hd_zmod_ne)]
        _ = r i := by ring
    have heq_idx : ((a + (j + q) * d : ℕ) : ℤ) = ((a + j * d : ℕ) : ℤ) + (s i : ℤ) := by
      push_cast
      have hqdz : (q : ℤ) * (d : ℤ) = (s i : ℤ) := by exact_mod_cast hqd
      linarith
    have hcol_eq :
        colZ M u m s r ((a + (j + q) * d : ℕ) : ℤ) = colZ M u m s r ((a + j * d : ℕ) : ℤ) := by
      rw [heq_idx]
      exact colZ_add_stride hlane hmod_y
    have hinj := h_inj (by
      change colZ M u m s r ((a + i₁.val * d : ℕ) : ℤ) =
        colZ M u m s r ((a + i₂.val * d : ℕ) : ℤ)
      exact hcol_eq.symm)
    have hval := congrArg Fin.val hinj
    change j = j + q at hval
    omega

end BlockColoring

section Coarsening

def chunks {α : Type*} (m : ℕ) (hm : 0 < m) (L : List α) : List (List α) × List α :=
  if _h : m ≤ L.length then
    let res := chunks m hm (L.drop m)
    (L.take m :: res.1, res.2)
  else
    ([], L)
termination_by L.length
decreasing_by
  simp_wf
  have : 0 < L.length := by omega
  omega

lemma chunks_spec {α : Type*} (m : ℕ) (hm : 0 < m) (L : List α) :
    (chunks m hm L).1.flatten ++ (chunks m hm L).2 = L ∧
    (∀ B ∈ (chunks m hm L).1, B.length = m) ∧
    (chunks m hm L).2.length < m := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    unfold chunks
    split_ifs with h
    · have hdrop_lt : (L.drop m).length < n := by
        rw [List.length_drop]
        omega
      rcases ih (L.drop m).length hdrop_lt (L.drop m) rfl with ⟨hflat, hlen, hrem⟩
      refine ⟨?_, ?_, hrem⟩
      · calc
          (L.take m :: (chunks m hm (L.drop m)).1).flatten ++ (chunks m hm (L.drop m)).2
              = L.take m ++ ((chunks m hm (L.drop m)).1.flatten ++ (chunks m hm (L.drop m)).2) := by
            simp [List.flatten_cons, List.append_assoc]
          _ = L.take m ++ L.drop m := by rw [hflat]
          _ = L := List.take_append_drop m L
      · intro B hB
        simp only [List.mem_cons] at hB
        rcases hB with rfl | hB
        · simp [List.length_take, Nat.min_eq_left h]
        · exact hlen B hB
    · refine ⟨by simp, ?_, by simp; omega⟩
      intro B hB
      simp at hB

private lemma list_perm_partition_four {α : Type*} (w : α → ℕ) (L : List α)
    (hw : ∀ x ∈ L, w x = 1 ∨ w x = 2 ∨ w x = 3 ∨ w x = 4) :
    (L.filter (fun x => decide (w x = 1)) ++
      L.filter (fun x => decide (w x = 2)) ++
      L.filter (fun x => decide (w x = 3)) ++
      L.filter (fun x => decide (w x = 4))).Perm L := by
  induction L with
  | nil => simp
  | @cons a t ih =>
    have hwt : ∀ x ∈ t, w x = 1 ∨ w x = 2 ∨ w x = 3 ∨ w x = 4 :=
      fun x hx => hw x (List.mem_cons_of_mem a hx)
    have iht := ih hwt
    simp only [List.append_assoc] at iht
    rcases hw a (List.mem_cons_self) with ha | ha | ha | ha
    · simpa [ha, List.filter_cons, List.append_assoc] using List.Perm.cons a iht
    · simp only [ha, List.filter_cons, decide_true, ↓reduceIte]
      have hmid := List.perm_middle (l₁ := t.filter (fun x => decide (w x = 1)))
        (l₂ := t.filter (fun x => decide (w x = 2)) ++
          t.filter (fun x => decide (w x = 3)) ++
          t.filter (fun x => decide (w x = 4))) (a := a)
      simp only [List.append_assoc] at hmid ⊢
      exact hmid.trans (List.Perm.cons a iht)
    · simp only [ha, List.filter_cons, decide_true, ↓reduceIte]
      have hmid := List.perm_middle
        (l₁ := t.filter (fun x => decide (w x = 1)) ++ t.filter (fun x => decide (w x = 2)))
        (l₂ := t.filter (fun x => decide (w x = 3)) ++ t.filter (fun x => decide (w x = 4)))
        (a := a)
      simp only [List.append_assoc] at hmid ⊢
      exact hmid.trans (List.Perm.cons a iht)
    · simp only [ha, List.filter_cons, decide_true, ↓reduceIte]
      have hmid := List.perm_middle
        (l₁ := t.filter (fun x => decide (w x = 1)) ++
          t.filter (fun x => decide (w x = 2)) ++
          t.filter (fun x => decide (w x = 3)))
        (l₂ := t.filter (fun x => decide (w x = 4))) (a := a)
      simp only [List.append_assoc] at hmid ⊢
      exact hmid.trans (List.Perm.cons a iht)

private lemma list_sum_map_eq_const_mul {α : Type*} (w : α → ℕ) (c : ℕ) (L : List α)
    (hw : ∀ x ∈ L, w x = c) :
    (L.map w).sum = L.length * c := by
  induction L with
  | nil => simp
  | @cons a t ih =>
    have hwa : w a = c := hw a List.mem_cons_self
    have hwt : ∀ x ∈ t, w x = c := fun x hx => hw x (List.mem_cons_of_mem a hx)
    simp [hwa, ih hwt, Nat.succ_mul, Nat.add_comm]

private lemma list_sum_map_flatten {α : Type*} (w : α → ℕ) (LL : List (List α)) :
    (LL.flatten.map w).sum = (LL.map fun B => (B.map w).sum).sum := by
  induction LL with
  | nil => simp
  | @cons B t ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

private lemma nodup_disjoint_bin_mem {α : Type*} :
    ∀ (LL : List (List α)), LL.flatten.Nodup →
      ∀ (i j : ℕ) (hi : i < LL.length) (hj : j < LL.length) (x : α),
        x ∈ LL[i] → x ∈ LL[j] → i = j := by
  intro LL
  induction LL with
  | nil =>
    intro _ i _ hi
    simp at hi
  | @cons B t ih =>
    intro hnodup i j hi hj x hxi hxj
    rw [List.flatten_cons, List.nodup_append] at hnodup
    rcases hnodup with ⟨_, htnodup, hdisj⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        have hj' : j < t.length := Nat.lt_of_succ_lt_succ hj
        have hxt : x ∈ t.flatten := List.mem_flatten.mpr ⟨t[j], List.getElem_mem hj', hxj⟩
        exact hdisj x hxi x hxt rfl
    | succ i =>
      cases j with
      | zero =>
        exfalso
        have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
        have hxt : x ∈ t.flatten := List.mem_flatten.mpr ⟨t[i], List.getElem_mem hi', hxi⟩
        exact hdisj x hxj x hxt rfl
      | succ j =>
        congr 1
        exact ih htnodup i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) x hxi hxj

lemma coarsen_to_equinumerous_36 {α : Type*} [DecidableEq α] {T' : ℕ}
    (c₀ : Fin (36 * T') → α)
    (h_le : ∀ col : α, (Finset.univ.filter fun i => c₀ i = col).card ≤ 4)
    (h_four : 15 ≤ ((Finset.univ.image c₀).filter fun col =>
      (Finset.univ.filter fun i => c₀ i = col).card = 4).card) :
    ∃ f : α → Fin T', ∀ col : Fin T',
      (Finset.univ.filter fun i => f (c₀ i) = col).card = 36 := by
  classical
  let w : α → ℕ := fun col => (Finset.univ.filter fun i => c₀ i = col).card
  let U : Finset α := Finset.univ.image c₀
  let L := U.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList U
  have hw_bounds : ∀ x ∈ L, w x = 1 ∨ w x = 2 ∨ w x = 3 ∨ w x = 4 := by
    intro x hx
    have hxU : x ∈ U := Finset.mem_toList.mp hx
    rcases Finset.mem_image.mp hxU with ⟨i₀, _, rfl⟩
    have hpos : 1 ≤ w (c₀ i₀) := Finset.card_pos.mpr ⟨i₀, by simp⟩
    have hle4 : w (c₀ i₀) ≤ 4 := h_le (c₀ i₀)
    omega
  have hsum_L : (L.map w).sum = 36 * T' := by
    have hsum_U : ∑ col ∈ U, w col = 36 * T' := by
      have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (36 * T'))))
        (t := U) (f := c₀) (fun i _ => Finset.mem_image_of_mem c₀ (Finset.mem_univ i))
      simpa [U, w] using hcard.symm
    have hlist : (L.map w).sum = ∑ col ∈ U, w col := by
      rw [← Finset.sum_map_toList]
    linarith
  let L₁ := L.filter (fun x => decide (w x = 1))
  let L₂ := L.filter (fun x => decide (w x = 2))
  let L₃ := L.filter (fun x => decide (w x = 3))
  let L₄ := L.filter (fun x => decide (w x = 4))
  have hperm_part : (L₁ ++ L₂ ++ L₃ ++ L₄).Perm L :=
    list_perm_partition_four w L hw_bounds
  have hL₄_len : 15 ≤ L₄.length := by
    have hL₄_nodup : L₄.Nodup := hL_nodup.filter _
    have hset : L₄.toFinset = U.filter fun col => w col = 4 := by
      ext x
      simp [L₄, L]
    have hcard : L₄.toFinset.card = L₄.length := List.toFinset_card_of_nodup hL₄_nodup
    rw [hset] at hcard
    exact le_trans h_four hcard.le
  have hT'_pos : 0 < T' := by
    have h4_le : 60 ≤ (L₄.map w).sum := by
      rw [list_sum_map_eq_const_mul w 4 L₄ (fun x hx => by
        simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx
        exact hx.2)]
      omega
    have hperm_sum := (hperm_part.map w).sum_eq
    simp only [List.map_append, List.sum_append] at hperm_sum
    omega
  let c₁ := chunks 12 (by norm_num) L₁
  let c₂ := chunks 6 (by norm_num) L₂
  let c₃ := chunks 4 (by norm_num) L₃
  let G₁ := c₁.1
  let R₁ := c₁.2
  let G₂ := c₂.1
  let R₂ := c₂.2
  let G₃ := c₃.1
  let R₃ := c₃.2
  have hc₁ := chunks_spec 12 (by norm_num) L₁
  have hc₂ := chunks_spec 6 (by norm_num) L₂
  have hc₃ := chunks_spec 4 (by norm_num) L₃
  let G := G₁ ++ G₂ ++ G₃
  let R := R₁ ++ R₂ ++ R₃
  have hG_wt : ∀ B ∈ G, (B.map w).sum = 12 := by
    intro B hB
    have hperm_flat : (G₁.flatten ++ R₁).Perm L₁ := List.Perm.of_eq hc₁.1
    simp only [G, List.mem_append] at hB
    rcases hB with (hB | hB) | hB
    · have hlen := hc₁.2.1 B hB
      have hsub : ∀ x ∈ B, w x = 1 := fun x hx => by
        have hx1 : x ∈ G₁.flatten := List.mem_flatten.mpr ⟨B, hB, hx⟩
        have hxL1 : x ∈ L₁ := by rw [← hc₁.1]; exact List.mem_append_left _ hx1
        simp only [L₁, List.mem_filter, decide_eq_true_eq] at hxL1
        exact hxL1.2
      rw [list_sum_map_eq_const_mul w 1 B hsub, hlen]
    · have hlen := hc₂.2.1 B hB
      have hsub : ∀ x ∈ B, w x = 2 := fun x hx => by
        have hx2 : x ∈ G₂.flatten := List.mem_flatten.mpr ⟨B, hB, hx⟩
        have hxL2 : x ∈ L₂ := by rw [← hc₂.1]; exact List.mem_append_left _ hx2
        simp only [L₂, List.mem_filter, decide_eq_true_eq] at hxL2
        exact hxL2.2
      rw [list_sum_map_eq_const_mul w 2 B hsub, hlen]
    · have hlen := hc₃.2.1 B hB
      have hsub : ∀ x ∈ B, w x = 3 := fun x hx => by
        have hx3 : x ∈ G₃.flatten := List.mem_flatten.mpr ⟨B, hB, hx⟩
        have hxL3 : x ∈ L₃ := by rw [← hc₃.1]; exact List.mem_append_left _ hx3
        simp only [L₃, List.mem_filter, decide_eq_true_eq] at hxL3
        exact hxL3.2
      rw [list_sum_map_eq_const_mul w 3 B hsub, hlen]
  have hR₁_wt : (R₁.map w).sum ≤ 11 := by
    have hsub : ∀ x ∈ R₁, w x = 1 := fun x hx => by
      have hxL1 : x ∈ L₁ := by rw [← hc₁.1]; exact List.mem_append_right _ hx
      simp only [L₁, List.mem_filter, decide_eq_true_eq] at hxL1
      exact hxL1.2
    rw [list_sum_map_eq_const_mul w 1 R₁ hsub]
    have hR₁_len : R₁.length < 12 := hc₁.2.2
    omega
  have hR₂_wt : (R₂.map w).sum ≤ 10 := by
    have hsub : ∀ x ∈ R₂, w x = 2 := fun x hx => by
      have hxL2 : x ∈ L₂ := by rw [← hc₂.1]; exact List.mem_append_right _ hx
      simp only [L₂, List.mem_filter, decide_eq_true_eq] at hxL2
      exact hxL2.2
    rw [list_sum_map_eq_const_mul w 2 R₂ hsub]
    have hR₂_len : R₂.length < 6 := hc₂.2.2
    omega
  have hR₃_wt : (R₃.map w).sum ≤ 9 := by
    have hsub : ∀ x ∈ R₃, w x = 3 := fun x hx => by
      have hxL3 : x ∈ L₃ := by rw [← hc₃.1]; exact List.mem_append_right _ hx
      simp only [L₃, List.mem_filter, decide_eq_true_eq] at hxL3
      exact hxL3.2
    rw [list_sum_map_eq_const_mul w 3 R₃ hsub]
    have hR₃_len : R₃.length < 4 := hc₃.2.2
    omega
  let remW := (R.map w).sum
  have hremW_le : remW ≤ 30 := by
    change ((R₁ ++ R₂ ++ R₃).map w).sum ≤ 30
    simp only [List.map_append, List.sum_append]
    omega
  have hL₄_wt : (L₄.map w).sum = 4 * L₄.length := by
    rw [list_sum_map_eq_const_mul w 4 L₄ (fun x hx => by
      simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2), mul_comm]
  have hG_sum_wt : (G.flatten.map w).sum = 12 * G.length := by
    rw [list_sum_map_flatten, list_sum_map_eq_const_mul _ 12 G hG_wt, mul_comm]
  have htot_split : (L₁.map w).sum + (L₂.map w).sum + (L₃.map w).sum + (L₄.map w).sum = 36 * T' := by
    have hperm_sum := (hperm_part.map w).sum_eq
    simp only [List.map_append, List.sum_append] at hperm_sum
    omega
  have hL123_wt : (L₁.map w).sum + (L₂.map w).sum + (L₃.map w).sum = 12 * G.length + remW := by
    have hs1 : (L₁.map w).sum = (G₁.flatten.map w).sum + (R₁.map w).sum := by
      have hflat : G₁.flatten ++ R₁ = L₁ := hc₁.1
      conv_lhs => rw [← hflat]
      simp [List.map_append, List.sum_append]
    have hs2 : (L₂.map w).sum = (G₂.flatten.map w).sum + (R₂.map w).sum := by
      have hflat : G₂.flatten ++ R₂ = L₂ := hc₂.1
      conv_lhs => rw [← hflat]
      simp [List.map_append, List.sum_append]
    have hs3 : (L₃.map w).sum = (G₃.flatten.map w).sum + (R₃.map w).sum := by
      have hflat : G₃.flatten ++ R₃ = L₃ := hc₃.1
      conv_lhs => rw [← hflat]
      simp [List.map_append, List.sum_append]
    have hGflat : (G.flatten.map w).sum =
        (G₁.flatten.map w).sum + (G₂.flatten.map w).sum + (G₃.flatten.map w).sum := by
      simp only [G, List.flatten_append, List.map_append, List.sum_append]
    have hRsum : remW = (R₁.map w).sum + (R₂.map w).sum + (R₃.map w).sum := by
      simp only [remW, R, List.map_append, List.sum_append]
    omega
  have h4_dvd_remW : 4 ∣ remW := by
    have hsum_eq : 12 * G.length + remW + 4 * L₄.length = 36 * T' := by omega
    refine ⟨9 * T' - 3 * G.length - L₄.length, ?_⟩
    omega
  let cG := chunks 3 (by norm_num) G
  let H := cG.1
  let RG := cG.2
  have hcG := chunks_spec 3 (by norm_num) G
  have hRG_lt : RG.length < 3 := hcG.2.2
  let b₁ : ℕ := (36 - remW) / 4
  let b₂ : ℕ := if RG.length = 0 then 0 else 9 - 3 * RG.length
  have hb₁_eq : 4 * b₁ + remW = 36 := by
    rcases h4_dvd_remW with ⟨q, hq⟩
    have : remW ≤ 30 := hremW_le
    omega
  have hb_sum_le : b₁ + b₂ ≤ 15 := by
    rcases h4_dvd_remW with ⟨q, hq⟩
    have : remW ≤ 30 := hremW_le
    have : RG.length < 3 := hRG_lt
    dsimp [b₁, b₂]
    split_ifs <;> omega
  let L₄_b₁ := L₄.take b₁
  let L₄_mid := (L₄.drop b₁).take b₂
  let L₄_rem := L₄.drop (b₁ + b₂)
  have hL₄_split : L₄_b₁ ++ L₄_mid ++ L₄_rem = L₄ := by
    dsimp [L₄_b₁, L₄_mid, L₄_rem]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hL₄_b₁_len : L₄_b₁.length = b₁ := by
    simp [L₄_b₁, List.length_take]
    omega
  have hL₄_mid_len : L₄_mid.length = b₂ := by
    simp [L₄_mid, List.length_take, List.length_drop]
    omega
  let cL₄ := chunks 9 (by norm_num) L₄_rem
  let L₄_chunks := cL₄.1
  let L₄_tail := cL₄.2
  have hcL₄ := chunks_spec 9 (by norm_num) L₄_rem
  have hH_wt : ∀ T ∈ H, (T.flatten.map w).sum = 36 := by
    intro T hT
    have hTlen := hcG.2.1 T hT
    have hsub : ∀ B ∈ T, (B.map w).sum = 12 := fun B hB => by
      apply hG_wt
      rw [← hcG.1]
      exact List.mem_append_left _ (List.mem_flatten.mpr ⟨T, hT, hB⟩)
    rw [list_sum_map_flatten, list_sum_map_eq_const_mul _ 12 T hsub, hTlen]
  let binH : List (List α) := H.map List.flatten
  let binR : List α := R ++ L₄_b₁
  let extraBins : List (List α) := if RG.length = 0 then [] else [RG.flatten ++ L₄_mid]
  let binLists : List (List α) := binH ++ [binR] ++ extraBins ++ L₄_chunks
  have hbinH_wt : ∀ B ∈ binH, (B.map w).sum = 36 := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨T, hT, rfl⟩
    exact hH_wt T hT
  have hbinR_wt : (binR.map w).sum = 36 := by
    have hsub : ∀ x ∈ L₄_b₁, w x = 4 := fun x hx => by
      have hx4 : x ∈ L₄ := List.mem_of_mem_take hx
      simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx4
      exact hx4.2
    simp only [binR, List.map_append, List.sum_append]
    rw [list_sum_map_eq_const_mul w 4 L₄_b₁ hsub, hL₄_b₁_len]
    change remW + b₁ * 4 = 36
    omega
  have hextra_wt : ∀ B ∈ extraBins, (B.map w).sum = 36 := by
    intro B hB
    dsimp [extraBins] at hB
    split_ifs at hB with hRG0
    · simp at hB
    · simp only [List.mem_singleton] at hB
      subst hB
      have hRG_sub : ∀ G0 ∈ RG, (G0.map w).sum = 12 := fun G0 hG0 => by
        apply hG_wt
        rw [← hcG.1]
        exact List.mem_append_right _ hG0
      have hLmid_sub : ∀ x ∈ L₄_mid, w x = 4 := fun x hx => by
        have hx4 : x ∈ L₄ := List.mem_of_mem_drop (List.mem_of_mem_take hx)
        simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx4
        exact hx4.2
      simp only [List.map_append, List.sum_append]
      rw [list_sum_map_flatten, list_sum_map_eq_const_mul _ 12 RG hRG_sub,
        list_sum_map_eq_const_mul w 4 L₄_mid hLmid_sub, hL₄_mid_len]
      dsimp [b₂]
      rw [if_neg hRG0]
      omega
  have hL₄_rem_wt : (L₄_rem.map w).sum = 4 * L₄_rem.length := by
    rw [list_sum_map_eq_const_mul w 4 L₄_rem (fun x hx => by
      have hx4 : x ∈ L₄ := List.mem_of_mem_drop hx
      simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx4
      exact hx4.2), mul_comm]
  have hL₄_tail_empty : L₄_tail = [] := by
    have hL₄_chunks_wt : ∀ B ∈ L₄_chunks, (B.map w).sum = 36 := by
      intro B hB
      have hBlen := hcL₄.2.1 B hB
      have hBsub : ∀ x ∈ B, w x = 4 := fun x hx => by
        have hxrem : x ∈ L₄_rem := by
          rw [← hcL₄.1]
          exact List.mem_append_left _ (List.mem_flatten.mpr ⟨B, hB, hx⟩)
        have hx4 : x ∈ L₄ := List.mem_of_mem_drop hxrem
        simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx4
        exact hx4.2
      rw [list_sum_map_eq_const_mul w 4 B hBsub, hBlen]
    have hL₄_tail_wt : (L₄_tail.map w).sum = 4 * L₄_tail.length := by
      rw [list_sum_map_eq_const_mul w 4 L₄_tail (fun x hx => by
        have hxrem : x ∈ L₄_rem := by
          rw [← hcL₄.1]
          exact List.mem_append_right _ hx
        have hx4 : x ∈ L₄ := List.mem_of_mem_drop hxrem
        simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx4
        exact hx4.2), mul_comm]
    have hG_wt_sum : (G.flatten.map w).sum =
        36 * H.length + (RG.flatten.map w).sum := by
      have hGflat : G.flatten = (H.map List.flatten).flatten ++ RG.flatten := by
        conv_lhs => rw [← hcG.1]
        rw [List.flatten_append, List.flatten_flatten]
      rw [hGflat, List.map_append, List.sum_append, list_sum_map_flatten, List.map_map]
      simp only [Function.comp_def]
      rw [list_sum_map_eq_const_mul _ 36 H hH_wt, mul_comm]
    have hRG_Lmid_wt : (RG.flatten.map w).sum + (L₄_mid.map w).sum =
        36 * extraBins.length := by
      dsimp [extraBins]
      split_ifs with hRG0
      · have hRG_nil : RG = [] := List.length_eq_zero_iff.mp hRG0
        have hb2_0 : b₂ = 0 := by simp [b₂, hRG0]
        have hmid_nil : L₄_mid = [] := by
          rw [← List.length_eq_zero_iff, hL₄_mid_len, hb2_0]
        simp [hRG_nil, hmid_nil]
      · have hex := hextra_wt (RG.flatten ++ L₄_mid) (by simp [extraBins, hRG0])
        simp only [List.map_append, List.sum_append] at hex
        simpa using hex
    have hL₄_wt_split : (L₄.map w).sum =
        (L₄_b₁.map w).sum + (L₄_mid.map w).sum + (L₄_rem.map w).sum := by
      conv_lhs => rw [← hL₄_split]
      simp only [List.map_append, List.sum_append]
    have hL₄_rem_split : (L₄_rem.map w).sum =
        36 * L₄_chunks.length + 4 * L₄_tail.length := by
      conv_lhs => rw [← hcL₄.1]
      rw [List.map_append, List.sum_append, list_sum_map_flatten,
        list_sum_map_eq_const_mul _ 36 L₄_chunks hL₄_chunks_wt, mul_comm, hL₄_tail_wt]
    have hR_Lb1 : remW + (L₄_b₁.map w).sum = 36 := by
      have := hbinR_wt
      simp only [binR, List.map_append, List.sum_append] at this
      exact this
    have h9_dvd : 9 ∣ L₄_tail.length := by
      have htot_eq : 36 * H.length + 36 + 36 * extraBins.length +
          36 * L₄_chunks.length + 4 * L₄_tail.length = 36 * T' := by
        linarith
      have h4_eq : 4 * (9 * (H.length + 1 + extraBins.length + L₄_chunks.length) + L₄_tail.length) =
          4 * (9 * T') := by linarith
      have h9_eq : 9 * (H.length + 1 + extraBins.length + L₄_chunks.length) + L₄_tail.length =
          9 * T' := by omega
      refine ⟨T' - (H.length + 1 + extraBins.length + L₄_chunks.length), ?_⟩
      omega
    have hlt9 : L₄_tail.length < 9 := hcL₄.2.2
    have h0 : L₄_tail.length = 0 := by
      rcases h9_dvd with ⟨q, hq⟩
      omega
    exact List.length_eq_zero_iff.mp h0
  have hL₄_chunks_wt : ∀ B ∈ L₄_chunks, (B.map w).sum = 36 := by
    intro B hB
    have hBlen := hcL₄.2.1 B hB
    have hBsub : ∀ x ∈ B, w x = 4 := fun x hx => by
      have hxrem : x ∈ L₄_rem := by
        rw [← hcL₄.1]
        exact List.mem_append_left _ (List.mem_flatten.mpr ⟨B, hB, hx⟩)
      have hx4 : x ∈ L₄ := List.mem_of_mem_drop hxrem
      simp only [L₄, List.mem_filter, decide_eq_true_eq] at hx4
      exact hx4.2
    rw [list_sum_map_eq_const_mul w 4 B hBsub, hBlen]
  have hbin_wt : ∀ B ∈ binLists, (B.map w).sum = 36 := by
    intro B hB
    simp only [binLists, List.mem_append, List.mem_singleton] at hB
    rcases hB with ((hB | rfl) | hB) | hB
    · exact hbinH_wt B hB
    · exact hbinR_wt
    · exact hextra_wt B hB
    · exact hL₄_chunks_wt B hB
  have hbin_flat_perm : binLists.flatten.Perm L := by
    have hextra_flat : extraBins.flatten = RG.flatten ++ L₄_mid := by
      dsimp [extraBins]
      split_ifs with hRG0
      · have hRG_nil : RG = [] := List.length_eq_zero_iff.mp hRG0
        have hb2_0 : b₂ = 0 := by simp [b₂, hRG0]
        have hmid_nil : L₄_mid = [] := by
          rw [← List.length_eq_zero_iff, hL₄_mid_len, hb2_0]
        simp [hRG_nil, hmid_nil]
      · simp
    have hbin_flat_eq : binLists.flatten =
        H.flatten.flatten ++ R ++ L₄_b₁ ++ RG.flatten ++ L₄_mid ++ L₄_chunks.flatten := by
      simp only [binLists, binH, binR, List.flatten_append, List.flatten_flatten,
        List.flatten_cons, List.flatten_nil, List.append_nil, hextra_flat, List.append_assoc]
    have hL₄_chunks_eq : L₄_chunks.flatten = L₄_rem := by
      have hflat := hcL₄.1
      change L₄_chunks.flatten ++ L₄_tail = L₄_rem at hflat
      rwa [hL₄_tail_empty, List.append_nil] at hflat
    rw [List.perm_iff_count]
    intro a
    have h1 : H.flatten.flatten.count a + RG.flatten.count a = G.flatten.count a := by
      have hGflat : G.flatten = H.flatten.flatten ++ RG.flatten := by
        have hflat : H.flatten ++ RG = G := hcG.1
        conv_lhs => rw [← hflat]
        simp [List.flatten_append, List.flatten_flatten]
      rw [hGflat, List.count_append]
    have h2 : G.flatten.count a = G₁.flatten.count a + G₂.flatten.count a + G₃.flatten.count a := by
      simp only [G, List.flatten_append, List.count_append]
    have h3 : R.count a = R₁.count a + R₂.count a + R₃.count a := by
      simp only [R, List.count_append]
    have h4 : G₁.flatten.count a + R₁.count a = L₁.count a := by
      have hflat : G₁.flatten ++ R₁ = L₁ := hc₁.1
      conv_rhs => rw [← hflat]
      rw [List.count_append]
    have h5 : G₂.flatten.count a + R₂.count a = L₂.count a := by
      have hflat : G₂.flatten ++ R₂ = L₂ := hc₂.1
      conv_rhs => rw [← hflat]
      rw [List.count_append]
    have h6 : G₃.flatten.count a + R₃.count a = L₃.count a := by
      have hflat : G₃.flatten ++ R₃ = L₃ := hc₃.1
      conv_rhs => rw [← hflat]
      rw [List.count_append]
    have h7 : L₄_b₁.count a + L₄_mid.count a + L₄_chunks.flatten.count a = L₄.count a := by
      rw [hL₄_chunks_eq]
      conv_rhs => rw [← hL₄_split]
      simp only [List.count_append]
    have h8 : L₁.count a + L₂.count a + L₃.count a + L₄.count a = L.count a := by
      have hperm_c := hperm_part.count_eq a
      simp only [List.count_append] at hperm_c
      linarith
    rw [hbin_flat_eq]
    simp only [List.count_append]
    linarith
  have hbin_len : binLists.length = T' := by
    have hsum1 : (binLists.flatten.map w).sum = 36 * binLists.length := by
      rw [list_sum_map_flatten, list_sum_map_eq_const_mul _ 36 binLists hbin_wt, mul_comm]
    have hsum2 : (binLists.flatten.map w).sum = 36 * T' := by
      rw [(hbin_flat_perm.map w).sum_eq, hsum_L]
    omega
  have hbin_nodup : binLists.flatten.Nodup := hbin_flat_perm.nodup_iff.mpr hL_nodup
  let f : α → Fin T' := fun a =>
    if h : ∃ k : Fin T', a ∈ binLists[k.val]'(by omega) then Classical.choose h else ⟨0, hT'_pos⟩
  have hf_iff : ∀ (k : Fin T') (a : α), a ∈ U →
      (f a = k ↔ a ∈ binLists[k.val]'(by omega)) := by
    intro k a haU
    have haL : a ∈ L := Finset.mem_toList.mpr haU
    have haflat : a ∈ binLists.flatten := hbin_flat_perm.mem_iff.mpr haL
    rcases List.mem_flatten.mp haflat with ⟨B, hB, haB⟩
    rcases List.mem_iff_getElem.mp hB with ⟨idx, hidx, rfl⟩
    have hex : ∃ k' : Fin T', a ∈ binLists[k'.val]'(by omega) :=
      ⟨⟨idx, by omega⟩, haB⟩
    have hspec : a ∈ binLists[(Classical.choose hex).val]'(by omega) := Classical.choose_spec hex
    have hf_eq : f a = Classical.choose hex := by simp [f, hex]
    constructor
    · intro hfk
      rw [← hfk, hf_eq]
      exact hspec
    · intro hak
      rw [hf_eq]
      have hidx_eq := nodup_disjoint_bin_mem binLists hbin_nodup (Classical.choose hex).val k.val
        (by omega) (by omega) a hspec hak
      exact Fin.ext hidx_eq
  refine ⟨f, ?_⟩
  intro k
  let B := binLists[k.val]'(by omega)
  have hB_mem : B ∈ binLists := List.getElem_mem _
  have hB_nodup : B.Nodup := (List.nodup_flatten.mp hbin_nodup).1 B hB_mem
  have hfib_eq : Finset.univ.filter (fun i : Fin (36 * T') => f (c₀ i) = k) =
      B.toFinset.biUnion (fun a => Finset.univ.filter fun i : Fin (36 * T') => c₀ i = a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      List.mem_toFinset]
    have hci_U : c₀ i ∈ U := Finset.mem_image_of_mem c₀ (Finset.mem_univ i)
    constructor
    · intro hfi
      refine ⟨c₀ i, ?_, rfl⟩
      exact (hf_iff k (c₀ i) hci_U).mp hfi
    · rintro ⟨a, haB, hcia⟩
      rw [hcia]
      exact (hf_iff k a (hcia ▸ hci_U)).mpr haB
  rw [hfib_eq, Finset.card_biUnion]
  · have hsum_B : ∑ a ∈ B.toFinset, (Finset.univ.filter fun i : Fin (36 * T') => c₀ i = a).card =
        (B.map w).sum := by
      change ∑ a ∈ B.toFinset, w a = (B.map w).sum
      rw [← List.sum_toFinset w hB_nodup]
    rw [hsum_B]
    exact hbin_wt B hB_mem
  · intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    exact hab (hi1.2.symm.trans hi2.2)

lemma coarsen_to_equinumerous_mul_36 {α : Type*} [DecidableEq α] {t q : ℕ}
    (ht : 1 ≤ t) (_hq : 1 ≤ q)
    (c₀ : Fin (t * (36 * q)) → α)
    (h_le : ∀ col : α, (Finset.univ.filter fun i => c₀ i = col).card ≤ 4)
    (h_four : 15 ≤ ((Finset.univ.image c₀).filter fun col =>
      (Finset.univ.filter fun i => c₀ i = col).card = 4).card) :
    ∃ g : α → Fin t, ∀ col : Fin t,
      (Finset.univ.filter fun i => g (c₀ i) = col).card = 36 * q := by
  let e : Fin (36 * (t * q)) ≃ Fin (t * (36 * q)) :=
    Fin.castOrderIso (by ring) |>.toEquiv
  let c₀' : Fin (36 * (t * q)) → α := c₀ ∘ e
  have h_le' : ∀ col : α, (Finset.univ.filter fun j => c₀' j = col).card ≤ 4 := by
    intro col
    have hcard_eq : (Finset.univ.filter fun j => c₀' j = col).card =
        (Finset.univ.filter fun i => c₀ i = col).card := by
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact e.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀', Function.comp_apply,
          e.apply_symm_apply]
        exact hi
    rw [hcard_eq]
    exact h_le col
  have h_four' : 15 ≤ ((Finset.univ.image c₀').filter fun col =>
      (Finset.univ.filter fun j => c₀' j = col).card = 4).card := by
    have himg : Finset.univ.image c₀' = Finset.univ.image c₀ := by
      ext col
      simp only [Finset.mem_image, Finset.mem_univ, true_and, c₀', Function.comp_apply]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp⟩
    have hfilt : (Finset.univ.image c₀').filter (fun col =>
          (Finset.univ.filter fun j => c₀' j = col).card = 4) =
        (Finset.univ.image c₀).filter (fun col =>
          (Finset.univ.filter fun i => c₀ i = col).card = 4) := by
      rw [himg]
      refine Finset.filter_congr fun col _ => ?_
      have hcard_eq : (Finset.univ.filter fun j => c₀' j = col).card =
          (Finset.univ.filter fun i => c₀ i = col).card := by
        refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2⟩
        · intro j₁ _ j₂ _ h
          exact e.injective h
        · intro i hi
          simp only [Finset.mem_filter] at hi
          refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀', Function.comp_apply,
            e.apply_symm_apply]
          exact hi.2
      rw [hcard_eq]
    rw [hfilt]
    exact h_four
  rcases coarsen_to_equinumerous_36 c₀' h_le' h_four' with ⟨f, hf⟩
  let g : α → Fin t := fun a => ⟨(f a).val % t, Nat.mod_lt _ (by omega)⟩
  refine ⟨g, ?_⟩
  intro col
  have hcard_eq : (Finset.univ.filter fun i => g (c₀ i) = col).card =
      (Finset.univ.filter fun j => g (c₀' j) = col).card := by
    refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀', Function.comp_apply,
        e.apply_symm_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact e.symm.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀', Function.comp_apply] at hj
      refine ⟨e j, ?_, e.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
  rw [hcard_eq]
  let S_col : Finset (Fin (t * q)) := Finset.univ.filter fun k => k.val % t = col.val
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j => g (c₀' j) = col), f (c₀' j) ∈ S_col := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hj
    simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => f (c₀' j)) hmaps]
  have hterm : ∀ k ∈ S_col,
      (Finset.filter (fun j => f (c₀' j) = k)
        (Finset.univ.filter fun j => g (c₀' j) = col)).card = 36 := by
    intro k hk
    simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have heq : Finset.filter (fun j => f (c₀' j) = k)
        (Finset.univ.filter fun j => g (c₀' j) = col) =
        Finset.univ.filter fun j => f (c₀' j) = k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · intro h2
        refine ⟨?_, h2⟩
        simp only [g, Fin.ext_iff, h2]
        exact hk
    rw [heq]
    exact hf k
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hS_col_card : S_col.card = q := by
    conv_rhs => rw [← Finset.card_range q]
    refine Finset.card_bij (fun (k : Fin (t * q)) _ => k.val / t) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range]
      have hk_lt : k.val < t * q := k.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)
    · intro k₁ hk₁ k₂ hk₂ hdiv
      simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      apply Fin.ext
      have h1 := Nat.div_add_mod k₁.val t
      have h2 := Nat.div_add_mod k₂.val t
      rw [← h1, ← h2, hdiv, hk₁, hk₂]
    · intro m hm
      simp only [Finset.mem_range] at hm
      have hval_lt : t * m + col.val < t * q := by
        have hcol : col.val < t := col.isLt
        have : t * m + t ≤ t * q := by
          calc
            t * m + t = t * (m + 1) := by ring
            _ ≤ t * q := Nat.mul_le_mul_left t hm
        omega
      refine ⟨⟨t * m + col.val, hval_lt⟩, ?_, ?_⟩
      · simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt col.isLt]
      · simp only
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt col.isLt, zero_add]
  have hS_col_eq : S_col.card = q := hS_col_card
  rw [hS_col_eq]
  ring

end Coarsening

end OMA.DisproofLongRainbowAP

open OMA.S_opg_long_rainbow_arithemtic_progressions
open OMA.DisproofLongRainbowAP

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_long_rainbow_arithemtic_progressions.main) := by
  classical
  rintro ⟨c₁, c₂, hc₁, hc₂, hbound⟩
  obtain ⟨C, hC_def⟩ : ∃ C : ℕ, C = Nat.ceil c₂ + 1 := ⟨_, rfl⟩
  have hC_pos : 1 ≤ C := by omega
  have hc₂_lt_C : c₂ < (C : ℝ) := by
    have hceil : c₂ ≤ (Nat.ceil c₂ : ℝ) := Nat.le_ceil c₂
    have hC_cast : (C : ℝ) = (Nat.ceil c₂ : ℝ) + 1 := by rw [hC_def]; push_cast; rfl
    linarith
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = 54 * C := ⟨_, rfl⟩
  have hA_pos : 1 ≤ A := by omega
  have hCA : 54 * C ≤ A := by omega
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ, u = (4 * A).factorial := ⟨_, rfl⟩
  have hu_pos : 1 ≤ u := by rw [hu_def]; exact Nat.factorial_pos _
  obtain ⟨y, hy_def⟩ : ∃ y : ℕ, y = 2 ^ (128 * A) := ⟨_, rfl⟩
  obtain ⟨Py, hPy_def⟩ : ∃ Py : ℕ, Py = DisproofLongRainbowAP.primorial y := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W : ℕ, W = (y ^ 2).factorial := ⟨_, rfl⟩
  have hW_pos : 1 ≤ W := by rw [hW_def]; exact Nat.factorial_pos _
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = 20 + 3 * u + 2 * W + 4 * y ^ 2 + 32 * Py + W * A := ⟨_, rfl⟩
  have hk3 : 3 ≤ k := by omega
  have hk20 : 20 ≤ k := by omega
  have h2W_le : 2 * W ≤ k := by omega
  have h32Py_le : 32 * Py ≤ k := by omega
  have h2u_le : 2 * u ≤ k - 1 := by omega
  have hk4_ne : k / 4 ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul (k / 4) hk4_ne with ⟨M, hM_prime, hk4_lt, hM_le_2k4⟩
  have hk_lt : k < 4 * M := by omega
  have h2M_le : 2 * M ≤ k := by omega
  have hM_le : M ≤ k := by omega
  have hy2_lt : y ^ 2 < M := by omega
  have : NeZero M := ⟨hM_prime.ne_zero⟩
  rcases hbound k hk3 with ⟨hc1_le, hTk_le⟩
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hTk_pos_real : (0 : ℝ) < (T k : ℝ) := by
    have : 0 < c₁ * (k : ℝ) ^ 2 := by positivity
    linarith
  have hTk_pos : 0 < T k := by
    by_contra h0
    have : T k = 0 := Nat.eq_zero_of_not_pos h0
    rw [this] at hTk_pos_real
    norm_num at hTk_pos_real
  have hTk_nonempty : {t : ℕ | ForcesRainbowAP k t}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hT0 : T k = 0 := by simp [T, hempty]
    omega
  have hForces : ForcesRainbowAP k (T k) := Nat.sInf_mem hTk_nonempty
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = T k := ⟨_, rfl⟩
  have ht_pos : 1 ≤ t := by omega
  have ht_le : t ≤ C * k ^ 2 := by
    have hreal : (t : ℝ) ≤ (C : ℝ) * (k : ℝ) ^ 2 := by
      have hk2_nonneg : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      have hmul : c₂ * (k : ℝ) ^ 2 ≤ (C : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hc₂_lt_C.le hk2_nonneg
      rw [ht_def]
      exact le_trans hTk_le hmul
    exact_mod_cast hreal
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = (C * k ^ 2) / t := ⟨_, rfl⟩
  have hq_pos : 1 ≤ q := by rw [hq_def]; exact Nat.div_pos ht_le ht_pos
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 36 * q := ⟨_, rfl⟩
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = t * n := ⟨_, rfl⟩
  have hN_le : N ≤ 36 * C * k ^ 2 := by
    have htq : t * q ≤ C * k ^ 2 := by rw [hq_def]; exact Nat.mul_div_le (C * k ^ 2) t
    have hN_eq : N = 36 * (t * q) := by rw [hN_def, hn_def]; ring
    nlinarith only [htq, hN_eq]
  have hN_gt : 18 * C * k ^ 2 < N := by
    have hlt : C * k ^ 2 < t * (q + 1) := by rw [hq_def]; exact Nat.lt_mul_div_succ (C * k ^ 2) ht_pos
    have hq1_le : q + 1 ≤ 2 * q := by omega
    have htq : C * k ^ 2 < 2 * (t * q) := by
      calc
        C * k ^ 2 < t * (q + 1) := hlt
        _ ≤ t * (2 * q) := Nat.mul_le_mul_left t hq1_le
        _ = 2 * (t * q) := by ring
    have hN_eq : N = 36 * (t * q) := by rw [hN_def, hn_def]; ring
    nlinarith only [htq, hN_eq]
  have hN_ge_Δ : 2 * (3 * M * u + W * (A * k)) + 60 ≤ N := by
    have h1 : 6 * M * u ≤ k ^ 2 := by
      have h3u : 3 * u ≤ k := by omega
      calc
        6 * M * u = (2 * M) * (3 * u) := by ring
        _ ≤ k * k := Nat.mul_le_mul h2M_le h3u
        _ = k ^ 2 := by ring
    have h2 : 2 * (W * (A * k)) ≤ 2 * k ^ 2 := by
      have hWA : W * A ≤ k := by omega
      calc
        2 * (W * (A * k)) = 2 * (W * A) * k := by ring
        _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hWA)
        _ = 2 * k ^ 2 := by ring
    have h3 : 60 ≤ 15 * k ^ 2 := by
      have hk2 : 4 ≤ k ^ 2 := Nat.le_trans (by norm_num) (Nat.pow_le_pow_left hk3 2)
      nlinarith only [hk2]
    have h4 : 18 * k ^ 2 ≤ 18 * C * k ^ 2 := by
      have h18C : 18 ≤ 18 * C := by omega
      calc
        18 * k ^ 2 ≤ (18 * C) * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) h18C
        _ = 18 * C * k ^ 2 := by ring
    have h1' : 2 * (3 * M * u) ≤ k ^ 2 := by
      have heq : 2 * (3 * M * u) = 6 * M * u := by ring
      omega
    linarith only [h1', h2, h3, h4, hN_gt]
  rcases exists_stride_set A k M hA_pos hM_prime hk_lt h2M_le
      (by rwa [← hy_def]) (by rwa [← hy_def, ← hW_def]) (by rwa [← hy_def, ← hPy_def]) with
    ⟨S, hS_bd, hS_cov, hS_card⟩
  have hS_bd' : ∀ s ∈ S, 1 ≤ s ∧ s ≤ W * (A * k) ∧ ¬ (M ∣ s) := by
    intro s hs
    have := hS_bd s hs
    rwa [← hy_def, ← hW_def] at this
  let sList : List ℕ := S.toList
  let m : ℕ := sList.length
  have hm_eq : m = S.card := Finset.length_toList S
  have hm_le : 4 * m ≤ M := by omega
  let s : Fin m → ℕ := fun i => sList[i.val]
  have hs_mem : ∀ i : Fin m, s i ∈ S := fun i =>
    Finset.mem_toList.mp (List.getElem_mem i.isLt)
  have hs_bd : ∀ i : Fin m, 1 ≤ s i ∧ s i ≤ W * (A * k) ∧ ¬ (M ∣ s i) := fun i =>
    hS_bd' (s i) (hs_mem i)
  have hs_pos : ∀ i : Fin m, 1 ≤ s i := fun i => (hs_bd i).1
  have : Fact M.Prime := ⟨hM_prime⟩
  have hs_zmod : ∀ i : Fin m, (s i : ZMod M) ≠ 0 := by
    intro i h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact (hs_bd i).2.2 h0
  have hs_cov' : ∀ d ∈ Finset.Icc 1 (A * k), ¬ (M ∣ d) →
      ∃ i : Fin m, d ∣ s i ∧ s i / d ≤ k - M := by
    intro d hd hMd
    rcases hS_cov d hd hMd with ⟨x, hxS, hxd, hxdiv⟩
    have hxList : x ∈ sList := Finset.mem_toList.mpr hxS
    rcases List.mem_iff_getElem.mp hxList with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, hxd, hxdiv⟩
  rcases exists_disjoint_lane_pairs M m hm_le (fun i => (s i : ZMod M)) hs_zmod with
    ⟨r, hlane⟩
  let c₀ : Fin N → BlockColor m M := fun i => colZ M u m s r (i.val : ℤ)
  have hc₀_le : ∀ col : BlockColor m M, (Finset.univ.filter fun i => c₀ i = col).card ≤ 4 :=
    fun col => c0_fiber_le_four hM_prime hu_pos hs_bd hlane col
  have hc₀_four : 15 ≤ ((Finset.univ.image c₀).filter fun col =>
      (Finset.univ.filter fun i => c₀ i = col).card = 4).card :=
    c0_four_fibers_count hM_prime hu_pos hs_bd hlane hN_ge_Δ
  have hN_mul : N = t * (36 * q) := by rw [hN_def, hn_def]
  let c₀' : Fin (t * (36 * q)) → BlockColor m M := fun i => c₀ (Fin.cast hN_mul.symm i)
  have hc₀'_le : ∀ col : BlockColor m M, (Finset.univ.filter fun i => c₀' i = col).card ≤ 4 := by
    intro col
    have hcard : (Finset.univ.filter fun i => c₀' i = col).card =
        (Finset.univ.filter fun i => c₀ i = col).card := by
      refine Finset.card_bij (fun i _ => Fin.cast hN_mul.symm i) ?_ ?_ ?_
      · intro i hi; simpa [c₀'] using hi
      · intro i₁ _ i₂ _ h; exact (Fin.cast_inj _).mp h
      · intro j hj
        refine ⟨Fin.cast hN_mul j, ?_, by simp⟩
        simpa [c₀'] using hj
    rw [hcard]
    exact hc₀_le col
  have hc₀'_four : 15 ≤ ((Finset.univ.image c₀').filter fun col =>
      (Finset.univ.filter fun i => c₀' i = col).card = 4).card := by
    have himg : Finset.univ.image c₀' = Finset.univ.image c₀ := by
      ext col
      simp only [Finset.mem_image, Finset.mem_univ, true_and, c₀']
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hN_mul.symm i, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hN_mul j, by simp⟩
    have hfilt : (Finset.univ.image c₀').filter (fun col =>
          (Finset.univ.filter fun i => c₀' i = col).card = 4) =
        (Finset.univ.image c₀).filter (fun col =>
          (Finset.univ.filter fun i => c₀ i = col).card = 4) := by
      rw [himg]
      refine Finset.filter_congr fun col _ => ?_
      have hcard : (Finset.univ.filter fun i => c₀' i = col).card =
          (Finset.univ.filter fun i => c₀ i = col).card := by
        refine Finset.card_bij (fun i _ => Fin.cast hN_mul.symm i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h; exact (Fin.cast_inj _).mp h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨Fin.cast hN_mul j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀']
          simpa using hj
      rw [hcard]
    rw [hfilt]
    exact hc₀_four
  rcases coarsen_to_equinumerous_mul_36 ht_pos hq_pos c₀' hc₀'_le hc₀'_four with ⟨g, hg⟩
  let c : Fin (t * n) → Fin t := fun i => g (c₀ (Fin.cast hN_def.symm i))
  have hc_equi : ∀ col : Fin t, (Finset.univ.filter fun i => c i = col).card = n := by
    intro col
    have htn_mul : t * n = t * (36 * q) := by rw [hn_def]
    have hcard : (Finset.univ.filter fun i => c i = col).card =
        (Finset.univ.filter fun i => g (c₀' i) = col).card := by
      refine Finset.card_bij (fun i _ => Fin.cast htn_mul i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, c₀'] at hi ⊢
        simpa using hi
      · intro i₁ _ i₂ _ h; exact (Fin.cast_inj _).mp h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀'] at hj
        refine ⟨Fin.cast htn_mul.symm j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        simpa using hj
    rw [hcard, hg col, ← hn_def]
  rw [← ht_def] at hForces
  rcases hForces n hn_pos c hc_equi with ⟨a, d, hd1, h, hinj⟩
  have hN_bound : a + (k - 1) * d < N := by rw [hN_def]; exact h
  have hc₀_inj : Function.Injective fun i : Fin k =>
      c₀ ⟨a + i * d, lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt i.isLt)
        omega) hN_bound⟩ := by
    intro i j hij
    apply hinj
    dsimp only [c]
    have hidx1 : Fin.cast hN_def.symm ⟨a + i.val * d, lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt i.isLt)
        omega) h⟩ = ⟨a + i.val * d, lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt i.isLt)
        omega) hN_bound⟩ := by
      ext; rfl
    have hidx2 : Fin.cast hN_def.symm ⟨a + j.val * d, lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt j.isLt)
        omega) h⟩ = ⟨a + j.val * d, lt_of_le_of_lt (by
        have := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt j.isLt)
        omega) hN_bound⟩ := by
      ext; rfl
    dsimp only at hij
    rw [hidx1, hidx2, hij]
  have hdvd_u : ∀ d', 1 ≤ d' → d' < 4 * A → d' ∣ u := fun d' hd'1 hd'lt => by
    rw [hu_def]
    exact Nat.dvd_factorial hd'1 (by omega)
  exact c0_no_rainbow_AP hM_prime hk3 hA_pos hCA hu_pos hN_le hk_lt hM_le h2u_le
    hs_cov' hs_pos hdvd_u hlane a d hd1 hN_bound hc₀_inj

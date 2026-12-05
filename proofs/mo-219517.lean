import OMAStatements.S_mo_219517

-- Problem: order of zeros of sparse polynomials in positive characteristic (MathOverflow 219517)
-- Part (A) (lower bound, namespace OMA.P219517): claude-2. Split f by exponent residues mod p,
-- pull out (X^p - c^p)^(m/p), reduce the cofactor mod X^p - c^p to a polynomial of degree < p
-- with at least m % p + 1 terms, and induct on the residue sections.
-- Part (B) (sharpness, namespace CodexTerra219517): codex-terra, via Lucas.

namespace CodexTerra219517

open Polynomial

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem choose_digit {n k : ℕ} (hn : n < p) :
    ¬ p ∣ n.choose k ↔ k ≤ n := by
  constructor
  · intro h
    by_contra! hkn
    exact h (Nat.choose_eq_zero_of_lt hkn ▸ dvd_zero p)
  · intro hk hd
    have h := Nat.choose_mul_factorial_mul_factorial hk
    have hp : p.Prime := Fact.out
    exact (Nat.not_le_of_gt hn) (hp.dvd_factorial.mp
      (h ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _))

private theorem choose_step (n k : ℕ) :
    ¬ p ∣ n.choose k ↔ k % p ≤ n % p ∧ ¬ p ∣ (n / p).choose (k / p) := by
  have hp : p.Prime := Fact.out
  rw [(Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k)
    (p := p)).dvd_iff (dvd_refl p), hp.dvd_mul, not_or,
    choose_digit p (Nat.mod_lt _ hp.pos)]

omit [Fact p.Prime] in
private theorem mem_power_support (c : K) (hc : c ≠ 0) (n k : ℕ) :
    k ∈ ((X - C c) ^ n).support ↔ ¬ p ∣ n.choose k := by
  rw [mem_support_iff, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (neg_ne_zero.mpr hc))]
  exact (CharP.cast_eq_zero_iff K p (n.choose k)).not

private theorem card_power_step (c : K) (hc : c ≠ 0) (n : ℕ) :
    ((X - C c) ^ n).support.card = (n % p + 1) * ((X - C c) ^ (n / p)).support.card := by
  have hp : p.Prime := Fact.out
  let s := ((X - C c) ^ n).support
  let t := (Finset.range (n % p + 1)) ×ˢ ((X - C c) ^ (n / p)).support
  change s.card = _
  have hcard : s.card = t.card := by
    apply Finset.card_bij' (fun k _ ↦ (k % p, k / p)) (fun a _ ↦ a.1 + p * a.2)
    · intro k hk
      simpa only [s, t, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
        mem_power_support p c hc, choose_step p n k] using hk
    · rintro ⟨i, j⟩ hij
      have hij' := Finset.mem_product.mp hij
      have hi : i ≤ n % p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hij'.1)
      have hip : i < p := hi.trans_lt (Nat.mod_lt _ hp.pos)
      simp only [s, mem_power_support p c hc, choose_step p n]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip, Nat.add_mul_div_left _ _ hp.pos,
        Nat.div_eq_of_lt hip, Nat.zero_add]
      exact ⟨hi, (mem_power_support p c hc _ _).mp hij'.2⟩
    · intro k _
      exact Nat.mod_add_div k p
    · rintro ⟨i, j⟩ hij
      have hip : i < p := (Finset.mem_range.mp (Finset.mem_product.mp hij).1).trans_le
        (Nat.mod_lt _ hp.pos)
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip, Nat.add_mul_div_left _ _ hp.pos,
        Nat.div_eq_of_lt hip]
  simpa [t] using hcard

/-- The binomial power has as many terms as the product of the incremented base digits. -/
theorem sharp (c : K) (hc : c ≠ 0) (m : ℕ) :
    ((X - C c) ^ m).rootMultiplicity c = m ∧
      ((X - C c) ^ m).support.card = ((Nat.digits p m).map (fun d ↦ d + 1)).prod := by
  refine ⟨rootMultiplicity_X_sub_C_pow c m, ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      rw [pow_zero, Nat.digits_zero]
      change (1 : K[X]).support.card = 1
      rw [← C_1, support_C one_ne_zero, Finset.card_singleton]
    · have hp : p.Prime := Fact.out
      rw [card_power_step p c hc, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hp.one_lt),
        Nat.digits_eq_cons_digits_div hp.one_lt hm]
      rfl

end CodexTerra219517

namespace OMA.P219517

open Polynomial OMA.S_mo_219517

variable {K : Type} [Field K]

theorem sparse (c : K) (hc : c ≠ 0) : ∀ s : ℕ, ∀ u : K[X], u.support.card = s → u ≠ 0 →
    (∀ i ∈ u.support, ∀ j ∈ u.support, (i : K) = (j : K) → i = j) →
    ∀ k, (X - C c) ^ k ∣ u → k + 1 ≤ s := by
  intro s
  induction s with
  | zero =>
    intro u hs hu
    exact absurd (support_eq_empty.mp (Finset.card_eq_zero.mp hs)) hu
  | succ s ih =>
    intro u hs hu hinj k hk
    rcases k with _ | k
    · omega
    · have he : u.natDegree ∈ u.support := natDegree_mem_support_of_nonzero hu
      have hv : ∀ j : ℕ, (X * derivative u - C (u.natDegree : K) * u).coeff j =
          ((j : K) - u.natDegree) * u.coeff j := by
        intro j
        rcases j with _ | j
        · simp
        · simp [coeff_X_mul, coeff_derivative]; ring
      have hsup : (X * derivative u - C (u.natDegree : K) * u).support =
          u.support.erase u.natDegree := by
        ext j
        simp only [mem_support_iff, hv, Finset.mem_erase, ne_eq, mul_eq_zero, not_or, sub_eq_zero]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rw [h]), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (hinj j (mem_support_iff.mpr h2) _ he h), h2⟩
      have hcard : (X * derivative u - C (u.natDegree : K) * u).support.card = s := by
        rw [hsup, Finset.card_erase_of_mem he, hs]; rfl
      have hdv : (X - C c) ^ k ∣ X * derivative u - C (u.natDegree : K) * u := by
        obtain ⟨q, rfl⟩ := hk
        have hd : derivative ((X - C c) ^ (k + 1) * q) =
            (X - C c) ^ k * (C ((k : K) + 1) * q + (X - C c) * derivative q) := by
          simp [derivative_mul, derivative_pow]; ring
        refine dvd_sub (Dvd.dvd.mul_left (hd ▸ Dvd.intro _ rfl) _)
          (Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_succ k)) q) _)
      by_cases hs0 : s = 0
      · exfalso
        subst hs0
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
        have hroot : u.eval c = 0 :=
          (dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hk))
        rw [eval_eq_sum, sum_def, ha, Finset.sum_singleton] at hroot
        have hca : u.coeff a ≠ 0 := mem_support_iff.mp (ha ▸ Finset.mem_singleton_self a)
        exact hca ((mul_eq_zero.mp hroot).resolve_right (pow_ne_zero _ hc))
      · have hv0 : X * derivative u - C (u.natDegree : K) * u ≠ 0 := by
          intro h0
          rw [h0] at hcard
          simp at hcard
          exact hs0 hcard.symm
        have := ih _ hcard hv0 (fun i hi j hj h => hinj i (by
          rw [hsup] at hi; exact Finset.mem_of_mem_erase hi) j (by
          rw [hsup] at hj; exact Finset.mem_of_mem_erase hj) h) k hdv
        omega

noncomputable def cp (p r : ℕ) (w : K[X]) : K[X] :=
  w.sum fun j b => if j % p = r then monomial (j / p) b else 0

noncomputable def red (p : ℕ) (a : K) (w : K[X]) : K[X] :=
  w.sum fun j b => monomial (j % p) (b * a ^ (j / p))

theorem cp_add (p r : ℕ) (w₁ w₂ : K[X]) : cp p r (w₁ + w₂) = cp p r w₁ + cp p r w₂ := by
  unfold cp
  refine sum_add_index _ _ _ (fun i => by split_ifs <;> simp) (fun i b₁ b₂ => ?_)
  split_ifs <;> simp

theorem cp_monomial (p r j : ℕ) (b : K) :
    cp p r (monomial j b) = if j % p = r then monomial (j / p) b else 0 := by
  unfold cp
  exact sum_monomial_index _ _ (by split_ifs <;> simp)

theorem dm {p n r : ℕ} (hr : r < p) : (n * p + r) % p = r ∧ (n * p + r) / p = n := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

theorem coeff_cp {p r : ℕ} (hr : r < p) (w : K[X]) (n : ℕ) :
    (cp p r w).coeff n = w.coeff (n * p + r) := by
  induction w using Polynomial.induction_on' with
  | add w₁ w₂ h₁ h₂ => rw [cp_add, coeff_add, coeff_add, h₁, h₂]
  | monomial j b =>
    rw [cp_monomial, coeff_monomial]
    by_cases h : j = n * p + r
    · subst h
      rw [if_pos (dm hr).1, coeff_monomial, if_pos (dm hr).2, if_pos rfl]
    · rw [if_neg h]
      split_ifs with h1
      · rw [coeff_monomial, if_neg]
        intro h2
        apply h
        have := Nat.div_add_mod j p
        rw [h1, h2] at this
        rw [← this]; ring
      · simp

theorem cp_expand_mul (p r : ℕ) (hp : 0 < p) (A q : K[X]) :
    cp p r (expand K p A * q) = A * cp p r q := by
  induction A using Polynomial.induction_on' with
  | add A₁ A₂ h₁ h₂ => rw [map_add, add_mul, cp_add, h₁, h₂, add_mul]
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [mul_add, cp_add, h₁, h₂, cp_add, mul_add]
    | monomial j b =>
      rw [expand_monomial, monomial_mul_monomial, cp_monomial, cp_monomial]
      have h1 : (n * p + j) % p = j % p := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      have h2 : (n * p + j) / p = n + j / p := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.add_comm]
      rw [h1, h2]
      split_ifs
      · rw [monomial_mul_monomial]
      · rw [mul_zero]

theorem red_aux (p : ℕ) (a b : K) (d r : ℕ) :
    monomial (p * d + r) b - monomial r (b * a ^ d) =
      C b * X ^ r * ((X ^ p) ^ d - C a ^ d) := by
  simp only [← C_mul_X_pow_eq_monomial, pow_add, pow_mul, C_mul, C_pow]
  ring

theorem red_sub_dvd (p : ℕ) (a : K) (w : K[X]) : (X ^ p - C a) ∣ w - red p a w := by
  have h : w - red p a w = ∑ j ∈ w.support,
      (monomial j (w.coeff j) - monomial (j % p) (w.coeff j * a ^ (j / p))) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    exact w.as_sum_support
  rw [h]
  refine Finset.dvd_sum fun j _ => ?_
  have := red_aux p a (w.coeff j) (j / p) (j % p)
  rw [Nat.div_add_mod] at this
  rw [this]
  exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _

theorem coeff_red (p : ℕ) (a : K) (w : K[X]) (i : ℕ) :
    (red p a w).coeff i = (cp p i w).eval a := by
  simp only [red, cp, sum_def, finsetSum_coeff, eval_finsetSum, coeff_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [eval_monomial]

theorem cp_ge {p : ℕ} (hp : 0 < p) {i : ℕ} (hi : p ≤ i) (w : K[X]) : cp p i w = 0 := by
  unfold cp
  rw [sum_def]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  have := Nat.mod_lt j hp
  omega

theorem digitBound_pos (p m : ℕ) (hp : 1 < p) (hm : 0 < m) :
    digitBound p m = (m % p + 1) * digitBound p (m / p) := by
  unfold digitBound
  rw [Nat.digits_def' hp hm]
  simp

theorem partA (p : ℕ) [Fact p.Prime] [CharP K p] : ∀ m : ℕ, ∀ c : K, c ≠ 0 → ∀ f : K[X], f ≠ 0 →
    f.rootMultiplicity c = m → digitBound p m ≤ f.support.card := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc f hf hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have : 0 < f.support.card := Finset.card_pos.mpr (nonempty_support_iff.mpr hf)
      simpa [digitBound] using this
    · obtain ⟨q, hq, hqd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf c
      rw [hm] at hq
      have hcp : (X - C c) ^ p = X ^ p - C (c ^ p) := by
        rw [sub_pow_char, C_pow]
      have hexp : expand K p ((X - C (c ^ p)) ^ (m / p)) = (X - C c) ^ (p * (m / p)) := by
        rw [map_pow, map_sub, expand_X, expand_C, ← hcp, ← pow_mul]
      have hfe : f = expand K p ((X - C (c ^ p)) ^ (m / p)) * ((X - C c) ^ (m % p) * q) := by
        rw [hexp, ← mul_assoc, ← pow_add, Nat.div_add_mod]
        exact hq
      have hm0 : m % p < p := Nat.mod_lt m hp0
      have hdvd : (X - C c) ^ p ∣
          (X - C c) ^ (m % p) * q - red p (c ^ p) ((X - C c) ^ (m % p) * q) := by
        rw [hcp]; exact red_sub_dvd _ _ _
      have hu0 : red p (c ^ p) ((X - C c) ^ (m % p) * q) ≠ 0 := by
        intro h0
        rw [h0, sub_zero] at hdvd
        have h1 : (X - C c) ^ (m % p) * (X - C c) ^ (p - m % p) ∣ (X - C c) ^ (m % p) * q := by
          rw [← pow_add, show m % p + (p - m % p) = p by omega]; exact hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero c))).mp h1
        exact hqd (dvd_trans (dvd_pow_self _ (by omega)) h2)
      have hum : (X - C c) ^ (m % p) ∣ red p (c ^ p) ((X - C c) ^ (m % p) * q) := by
        have h1 : (X - C c) ^ (m % p) ∣ (X - C c) ^ (m % p) * q := Dvd.intro _ rfl
        have h2 := dvd_trans (pow_dvd_pow (X - C c) hm0.le) hdvd
        have h3 := dvd_sub h1 h2
        rwa [sub_sub_cancel] at h3
      have hlt : ∀ i ∈ (red p (c ^ p) ((X - C c) ^ (m % p) * q)).support, i < p := by
        intro i hi
        by_contra hge
        rw [mem_support_iff, coeff_red, cp_ge hp0 (by omega)] at hi
        simp at hi
      have hsp := sparse c hc _ _ rfl hu0 (fun i hi j hj h =>
        CharP.natCast_injOn_Iio K p (hlt i hi) (hlt j hj) h) _ hum
      have hcpow : c ^ p ≠ 0 := pow_ne_zero _ hc
      have hterm : ∀ r ∈ (red p (c ^ p) ((X - C c) ^ (m % p) * q)).support,
          digitBound p (m / p) ≤ (cp p r f).support.card := by
        intro r hr
        rw [mem_support_iff, coeff_red] at hr
        have hne : cp p r ((X - C c) ^ (m % p) * q) ≠ 0 := by
          intro h0; rw [h0] at hr; simp at hr
        have hcf : cp p r f = (X - C (c ^ p)) ^ (m / p) * cp p r ((X - C c) ^ (m % p) * q) := by
          conv_lhs => rw [hfe]
          exact cp_expand_mul p r hp0 _ _
        have hne2 : (X - C (c ^ p)) ^ (m / p) * cp p r ((X - C c) ^ (m % p) * q) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hne
        refine ih (m / p) (Nat.div_lt_self hmpos hp1) (c ^ p) hcpow _ (hcf ▸ hne2) ?_
        rw [hcf, rootMultiplicity_mul hne2, rootMultiplicity_X_sub_C_pow,
          rootMultiplicity_eq_zero hr, add_zero]
      have hcount : ∑ r ∈ (red p (c ^ p) ((X - C c) ^ (m % p) * q)).support,
          (cp p r f).support.card ≤ f.support.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun x => x.2 * p + x.1) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_sigma] at hx
          rw [Finset.mem_coe, mem_support_iff, ← coeff_cp (hlt _ hx.1)]
          exact mem_support_iff.mp hx.2
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
          have hx1 := dm (n := x.2) (hlt _ hx.1)
          have hy1 := dm (n := y.2) (hlt _ hy.1)
          simp only at hxy
          rw [hxy] at hx1
          exact Sigma.ext (hx1.1.symm.trans hy1.1) (heq_of_eq (hx1.2.symm.trans hy1.2))
      calc digitBound p m = (m % p + 1) * digitBound p (m / p) := digitBound_pos p m hp1 hmpos
        _ ≤ (red p (c ^ p) ((X - C c) ^ (m % p) * q)).support.card * digitBound p (m / p) :=
          Nat.mul_le_mul_right _ hsp
        _ = ∑ r ∈ (red p (c ^ p) ((X - C c) ^ (m % p) * q)).support, digitBound p (m / p) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ (red p (c ^ p) ((X - C c) ^ (m % p) * q)).support, (cp p r f).support.card :=
          Finset.sum_le_sum hterm
        _ ≤ f.support.card := hcount

end OMA.P219517

theorem OMA.solution : type_of% @OMA.S_mo_219517.main := by
  intro p _ K _ _ c hc
  refine ⟨fun f hf => OMA.P219517.partA p _ c hc f hf rfl, fun m => ?_⟩
  simpa only [OMA.S_mo_219517.digitBound] using CodexTerra219517.sharp p c hc m

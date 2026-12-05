import OMAReductions.R_arxiv_2004_06204_R1

-- Credit: maha1

namespace OMA_2004_06204_H2

open Classical Finset PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology

private abbrev PS := PowerSeries (ZMod 2)
private abbrev B2 := AddMonoidAlgebra (ZMod 2) (ℤ × ℤ)
private abbrev B1 := AddMonoidAlgebra (ZMod 2) ℤ

private lemma two_eq_zero_PS : (2 : PS) = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  have hC : PowerSeries.C (2 : ZMod 2) = (2 : PS) := map_ofNat PowerSeries.C 2
  rw [← hC, h, map_zero]

private lemma add_self_PS (f : PS) : f + f = 0 := by
  have h : f + f = (2 : PS) * f := by ring
  rw [h, two_eq_zero_PS, zero_mul]

private lemma sub_eq_add_PS (f g : PS) : f - g = f + g := by
  have h : f - g - (f + g) = -((2 : PS) * g) := by ring
  rw [two_eq_zero_PS, zero_mul, neg_zero] at h
  exact sub_eq_zero.mp h

private lemma zmod2_sq (a : ZMod 2) : a ^ 2 = a := by
  fin_cases a <;> rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma sum_zmod2_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ZMod 2) (τ : α → α)
    (hmem : ∀ x ∈ s, τ x ∈ s)
    (hinv : ∀ x ∈ s, τ (τ x) = x)
    (hval : ∀ x ∈ s, f (τ x) = f x) :
    ∑ x ∈ s, f x = ∑ x ∈ s.filter (fun x => τ x = x), f x := by
  classical
  have hsplit : ∑ x ∈ s, f x =
      (∑ x ∈ s.filter (fun x => τ x = x), f x) +
      (∑ x ∈ s.filter (fun x => τ x ≠ x), f x) :=
    (Finset.sum_filter_add_sum_filter_not s (fun x => τ x = x) f).symm
  rw [hsplit]
  suffices hzero : ∑ x ∈ s.filter (fun x => τ x ≠ x), f x = 0 by
    rw [hzero, add_zero]
  set t := s.filter (fun x => τ x ≠ x)
  have ht_mem : ∀ x ∈ t, τ x ∈ t := by
    intro x hx
    simp only [t, Finset.mem_filter] at hx ⊢
    refine ⟨hmem x hx.1, ?_⟩
    intro heq
    rw [hinv x hx.1] at heq
    exact hx.2 heq.symm
  -- Pair each x with τ x by choosing a linear order? Even simpler:
  -- use Finset.sum_involution!
  have h2 : ∑ x ∈ t, f x = 0 := by
    refine Finset.sum_involution (fun x _ => τ x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hval x (Finset.mem_filter.mp hx).1, zmod2_add_self]
    · intro x hx _
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      exact ht_mem x hx
    · intro x hx
      exact hinv x (Finset.mem_filter.mp hx).1
  exact h2

private lemma sq_eq_expand_two (f : PS) : f ^ 2 = f.expand 2 (by decide) := by
  ext n
  rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_expand]
  let τ : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1)
  have hsum := sum_zmod2_involution (Finset.HasAntidiagonal.antidiagonal n)
    (fun p => coeff p.1 f * coeff p.2 f) τ
    (fun p hp => by
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, τ] at hp ⊢
      omega)
    (fun p _ => rfl)
    (fun p _ => mul_comm _ _)
  rw [hsum]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    obtain ⟨m, rfl⟩ := h2
    have hfilt : (Finset.HasAntidiagonal.antidiagonal (2 * m)).filter (fun p => τ p = p) = {(m, m)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, τ, Prod.mk.injEq]
      omega
    rw [hfilt, Finset.sum_singleton, ← sq, zmod2_sq, Nat.mul_div_cancel_left m (by decide)]
  · rw [if_neg h2]
    have hfilt : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => τ p = p) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.notMem_empty, τ, Prod.mk.injEq,
        iff_false, not_and]
      intro hab heq _
      apply h2
      exact ⟨a, by omega⟩
    rw [hfilt, Finset.sum_empty]

private lemma coeff_sq_even (f : PS) (n : ℕ) : coeff (2 * n) (f ^ 2) = coeff n f := by
  rw [sq_eq_expand_two, PowerSeries.coeff_expand_mul]

private lemma coeff_sq_odd (f : PS) (n : ℕ) : coeff (2 * n + 1) (f ^ 2) = 0 := by
  rw [sq_eq_expand_two, PowerSeries.coeff_expand_of_not_dvd]
  omega

private noncomputable def evenPart (f : PS) : PS :=
  PowerSeries.mk fun n => coeff (2 * n) f

private noncomputable def oddPart (f : PS) : PS :=
  PowerSeries.mk fun n => coeff (2 * n + 1) f

private lemma eq_even_add_X_odd (f : PS) :
    f = (evenPart f) ^ 2 + X * (oddPart f) ^ 2 := by
  ext n
  rw [map_add]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [coeff_sq_even, evenPart, coeff_mk]
    cases m with
    | zero =>
      simp
    | succ k =>
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, PowerSeries.coeff_succ_X_mul, coeff_sq_odd, add_zero]
  · rw [coeff_sq_odd, zero_add, PowerSeries.coeff_succ_X_mul, coeff_sq_even, oddPart, coeff_mk]

private lemma even_odd_unique {a b c d : PS}
    (h : a ^ 2 + X * b ^ 2 = c ^ 2 + X * d ^ 2) : a = c ∧ b = d := by
  constructor
  · ext n
    have hn := congrArg (coeff (2 * n)) h
    cases n with
    | zero =>
      simpa [coeff_sq_even] using hn
    | succ k =>
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      simp only [map_add, coeff_sq_even] at hn
      rw [h1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        coeff_sq_odd, coeff_sq_odd, add_zero, add_zero] at hn
      exact hn
  · ext n
    have hn := congrArg (coeff (2 * n + 1)) h
    simp only [map_add, coeff_sq_odd, zero_add, PowerSeries.coeff_succ_X_mul, coeff_sq_even] at hn
    exact hn

private lemma continuous_expand (j : ℕ) (hj : j ≠ 0) :
    Continuous (PowerSeries.expand (R := ZMod 2) j hj) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  have hfun : (fun g : PS => coeff n (g.expand j hj)) =
      if j ∣ n then (fun g : PS => coeff (n / j) g) else (fun _ => 0) := by
    ext g
    rw [PowerSeries.coeff_expand]
    split_ifs <;> rfl
  rw [hfun]
  split_ifs with hd
  · rw [PowerSeries.coeff_expand, if_pos hd]
    exact (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) (n / j)).continuousAt
  · rw [PowerSeries.coeff_expand, if_neg hd]
    exact tendsto_const_nhds

private noncomputable def E (j : ℕ) : PS :=
  ∏' i : ℕ, ((1 : PS) - X ^ (j * (i + 1)))

private lemma E_eq_expand (j : ℕ) (hj : j ≠ 0) : E j = (E 1).expand j hj := by
  have h1 : HasProd (fun i : ℕ => ((1 : PS) - X ^ (i + 1))) (E 1) := by
    have hm := PowerSeries.WithPiTopology.multipliable_one_sub_X_pow (ZMod 2)
    simpa only [E, one_mul] using hm.hasProd
  have h2 := h1.map (PowerSeries.expand (R := ZMod 2) j hj).toMonoidHom
    (continuous_expand j hj)
  have hfun : (PowerSeries.expand (R := ZMod 2) j hj).toMonoidHom ∘
      (fun i : ℕ => ((1 : PS) - X ^ (i + 1))) =
      (fun i : ℕ => (1 : PS) - X ^ (j * (i + 1))) := by
    ext i
    simp [Function.comp, map_sub, map_one, map_pow, PowerSeries.expand_X, pow_mul]
  rw [hfun] at h2
  exact h2.tprod_eq

private lemma E_sq (j : ℕ) (hj : j ≠ 0) : E j ^ 2 = E (2 * j) := by
  rw [sq_eq_expand_two, E_eq_expand j hj, E_eq_expand (2 * j) (by omega),
    ← PowerSeries.expand_mul]

private lemma coeff_prod_mul_one_sub_X_pow {k m : ℕ} (f : PS) (hkm : k < m) :
    coeff k (f * ((1 : PS) - X ^ m)) = coeff k f := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hkm]

private lemma coeff_finprod_E1_eq (N M k : ℕ) (hNM : N ≤ M) (hk : k ≤ N) :
    coeff k (∏ i ∈ Finset.range M, ((1 : PS) - X ^ (i + 1))) =
    coeff k (∏ i ∈ Finset.range N, ((1 : PS) - X ^ (i + 1))) := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [Finset.prod_range_succ, coeff_prod_mul_one_sub_X_pow _ (by omega), ih]

private lemma coeff_E1_eq_finprod (N k : ℕ) (hk : k ≤ N) :
    coeff k (E 1) = coeff k (∏ i ∈ Finset.range N, ((1 : PS) - X ^ (i + 1))) := by
  have hprod : HasProd (fun i : ℕ => ((1 : PS) - X ^ (i + 1))) (E 1) := by
    have hm := PowerSeries.WithPiTopology.multipliable_one_sub_X_pow (ZMod 2)
    simpa only [E, one_mul] using hm.hasProd
  have htend : Tendsto (fun M : ℕ => coeff k (∏ i ∈ Finset.range M, ((1 : PS) - X ^ (i + 1))))
      atTop (𝓝 (coeff k (E 1))) := by
    have h1 := hprod.tendsto_prod_nat
    exact (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) k).continuousAt.tendsto.comp h1
  have hev : ∀ᶠ M in atTop, coeff k (∏ i ∈ Finset.range M, ((1 : PS) - X ^ (i + 1))) =
      coeff k (∏ i ∈ Finset.range N, ((1 : PS) - X ^ (i + 1))) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact coeff_finprod_E1_eq N M k hM hk
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma constantCoeff_E (j : ℕ) (hj : j ≠ 0) : constantCoeff (E j) = 1 := by
  rw [E_eq_expand j hj, PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_E1_eq_finprod 0 0 (le_refl 0)]
  simp

private lemma isUnit_E (j : ℕ) (hj : j ≠ 0) : IsUnit (E j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_E j hj]
  exact isUnit_one

-- ============================================================
-- Step 1: E 1 ^ 3 = ψ 1 via finite polynomials in B2 = F2[Z x Z]
-- ============================================================

private noncomputable def ψ (j : ℕ) : PS :=
  PowerSeries.mk fun n => if ∃ k : ℕ, j * (k * (k + 1) / 2) = n then 1 else 0

private lemma ψ_eq_expand (j : ℕ) (hj : j ≠ 0) : ψ j = (ψ 1).expand j hj := by
  ext n
  rw [ψ, coeff_mk, PowerSeries.coeff_expand]
  by_cases hd : j ∣ n
  · rw [if_pos hd, ψ, coeff_mk]
    have hiff : (∃ k : ℕ, j * (k * (k + 1) / 2) = n) ↔ (∃ k : ℕ, 1 * (k * (k + 1) / 2) = n / j) := by
      obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hj)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [one_mul]; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj) hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [one_mul] at hk; rw [hk]⟩
    simp [hiff]
  · rw [if_neg hd, if_neg]
    rintro ⟨k, hk⟩
    exact hd ⟨k * (k + 1) / 2, hk.symm⟩

private noncomputable def mon (a b : ℤ) : B2 :=
  AddMonoidAlgebra.single (a, b) (1 : ZMod 2)

private noncomputable def mon1 (a : ℤ) : B1 :=
  AddMonoidAlgebra.single a (1 : ZMod 2)

private lemma mon_mul (a1 b1 a2 b2 : ℤ) :
    mon a1 b1 * mon a2 b2 = mon (a1 + a2) (b1 + b2) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

private lemma mon_zero : mon 0 0 = 1 := by
  rfl

private noncomputable def Hpoly (N : ℕ) : B2 :=
  ∏ i ∈ Finset.range N, (1 + mon (i + 1) 1) * (1 + mon (i + 1) (-1))

private noncomputable def Gpoly (N : ℕ) : B2 :=
  (1 + mon 0 (-1)) * Hpoly N

private lemma support_add_subset {α : Type*} [DecidableEq α] (x y : AddMonoidAlgebra (ZMod 2) α)
    (P : α → Prop)
    (hx : ∀ g, x.coeff g ≠ 0 → P g) (hy : ∀ g, y.coeff g ≠ 0 → P g) :
    ∀ g, (x + y).coeff g ≠ 0 → P g := by
  intro g hg
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hg
  by_contra hP
  have h1 : x.coeff g = 0 := by
    by_contra hne; exact hP (hx g hne)
  have h2 : y.coeff g = 0 := by
    by_contra hne; exact hP (hy g hne)
  rw [h1, h2, add_zero] at hg
  exact hg rfl

private lemma support_mul_single (x : B2) (a b : ℤ) (P : ℤ × ℤ → Prop)
    (h1 : ∀ p, x.coeff p ≠ 0 → P p)
    (h2 : ∀ p, x.coeff p ≠ 0 → P (p.1 + a, p.2 + b)) :
    ∀ q, (x * (1 + mon a b)).coeff q ≠ 0 → P q := by
  rw [mul_add, mul_one]
  refine support_add_subset x (x * mon a b) P h1 ?_
  intro q hq
  simp only [mon, AddMonoidAlgebra.coeff_mul_single_apply, mul_one] at hq
  have hp := h2 (q + -(a, b)) hq
  have heq : ((q + -(a, b)).1 + a, (q + -(a, b)).2 + b) = q := by
    ext <;> simp
  rwa [heq] at hp

private lemma Hpoly_support (N : ℕ) :
    ∀ p : ℤ × ℤ, (Hpoly N).coeff p ≠ 0 → 0 ≤ p.1 ∧ 0 ≤ p.1 + p.2 := by
  induction N with
  | zero =>
    intro p hp
    simp only [Hpoly, Finset.prod_range_zero] at hp
    have h1 : (1 : B2) = AddMonoidAlgebra.single (0, 0) 1 := rfl
    rw [h1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hp
    split_ifs at hp with h
    · subst h; omega
    · exact (hp rfl).elim
  | succ n ih =>
    have hstep : Hpoly (n + 1) = (Hpoly n * (1 + mon (n + 1) 1)) * (1 + mon (n + 1) (-1)) := by
      rw [Hpoly, Finset.prod_range_succ, ← Hpoly, mul_assoc]
    rw [hstep]
    have hmid : ∀ p : ℤ × ℤ, (Hpoly n * (1 + mon (n + 1) 1)).coeff p ≠ 0 →
        0 ≤ p.1 ∧ 0 ≤ p.1 + p.2 := by
      refine support_mul_single (Hpoly n) (n + 1) 1 _ ih ?_
      intro p hp
      have h := ih p hp
      omega
    refine support_mul_single _ (n + 1) (-1) _ hmid ?_
    intro p hp
    have h := hmid p hp
    omega

private lemma Gpoly_support (N : ℕ) :
    ∀ p : ℤ × ℤ, (Gpoly N).coeff p ≠ 0 → 0 ≤ p.1 ∧ -1 ≤ p.1 + p.2 := by
  have hG : Gpoly N = Hpoly N * (1 + mon 0 (-1)) := mul_comm _ _
  rw [hG]
  refine support_mul_single (Hpoly N) 0 (-1) _
    (fun p hp => by have h := Hpoly_support N p hp; omega) ?_
  intro p hp
  have h := Hpoly_support N p hp
  omega

private def symmEquiv : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; ring

private noncomputable def symmHom : B2 ≃+* B2 :=
  AddMonoidAlgebra.mapDomainRingEquiv (ZMod 2) symmEquiv

private lemma symmHom_mon (a b : ℤ) : symmHom (mon a b) = mon a (-b) := by
  change AddMonoidAlgebra.mapDomain symmEquiv (AddMonoidAlgebra.single (a, b) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma symmHom_Hpoly (N : ℕ) : symmHom (Hpoly N) = Hpoly N := by
  simp only [Hpoly, map_prod, map_mul, map_add, map_one, symmHom_mon]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [neg_neg, mul_comm]

private lemma Hpoly_symm (N : ℕ) (a b : ℤ) :
    (Hpoly N).coeff (a, -b) = (Hpoly N).coeff (a, b) := by
  have h := congrArg (fun x : B2 => x.coeff (a, b)) (symmHom_Hpoly N)
  simpa [symmHom, AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply,
    symmEquiv] using h

private lemma Gpoly_coeff (N : ℕ) (a b : ℤ) :
    (Gpoly N).coeff (a, b) = (Hpoly N).coeff (a, b) + (Hpoly N).coeff (a, b + 1) := by
  rw [Gpoly, add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 2
  ext <;> (simp; try omega)

private lemma Gpoly_symm (N : ℕ) (a b : ℤ) :
    (Gpoly N).coeff (a, -b - 1) = (Gpoly N).coeff (a, b) := by
  rw [Gpoly_coeff, Gpoly_coeff]
  have h1 : (Hpoly N).coeff (a, -b - 1) = (Hpoly N).coeff (a, b + 1) := by
    have := Hpoly_symm N a (b + 1)
    convert this using 2
    ext <;> simp <;> omega
  have h2 : (Hpoly N).coeff (a, -b - 1 + 1) = (Hpoly N).coeff (a, b) := by
    have := Hpoly_symm N a b
    convert this using 2
    ext <;> simp
  rw [h1, h2, add_comm]

private def shiftEquiv : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring

private noncomputable def shiftHom : B2 ≃+* B2 :=
  AddMonoidAlgebra.mapDomainRingEquiv (ZMod 2) shiftEquiv

private lemma shiftHom_mon (a b : ℤ) : shiftHom (mon a b) = mon (a + b) b := by
  change AddMonoidAlgebra.mapDomain shiftEquiv (AddMonoidAlgebra.single (a, b) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma prod_shift_pos (N : ℕ) :
    (1 + mon 1 1) * (∏ i ∈ Finset.range N, (1 + mon (↑i + 2) 1)) =
    (∏ i ∈ Finset.range N, (1 + mon (↑i + 1) 1)) * (1 + mon (↑N + 1) 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Finset.prod_range_succ]
    have h1 : (↑(n + 1) : ℤ) + 1 = ↑n + 2 := by push_cast; ring
    rw [h1]

private lemma prod_shift_neg (N : ℕ) :
    (∏ i ∈ Finset.range N, (1 + mon (↑i) (-1))) * (1 + mon (↑N) (-1)) =
    (1 + mon 0 (-1)) * (∏ i ∈ Finset.range N, (1 + mon (↑i + 1) (-1))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ (n := n) (f := fun i => 1 + mon (↑i) (-1))]
    rw [ih, Finset.prod_range_succ]
    have h1 : (↑(n + 1) : ℤ) = ↑n + 1 := by push_cast; ring
    rw [h1, mul_assoc]

private lemma Gpoly_func_eq (N : ℕ) :
    (1 + mon (↑N) (-1)) * mon 1 1 * shiftHom (Gpoly N) =
    (1 + mon (↑N + 1) 1) * Gpoly N := by
  have h1 : mon 1 1 * shiftHom (1 + mon 0 (-1)) = 1 + mon 1 1 := by
    rw [map_add, map_one, shiftHom_mon, mul_add, mul_one, mon_mul]
    have ha : (1 : ℤ) + (0 + -1) = 0 := by omega
    have hb : (1 : ℤ) + -1 = 0 := by omega
    rw [ha, hb, mon_zero, add_comm]
  have hH : shiftHom (Hpoly N) =
      (∏ i ∈ Finset.range N, (1 + mon (↑i + 2) 1)) *
      (∏ i ∈ Finset.range N, (1 + mon (↑i) (-1))) := by
    rw [Hpoly, Finset.prod_mul_distrib, map_mul, map_prod, map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_add, map_one, shiftHom_mon]
      rw [show ((i : ℤ) + 1) + 1 = (i : ℤ) + 2 by ring]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_add, map_one, shiftHom_mon]
      rw [show ((i : ℤ) + 1) + (-1) = (i : ℤ) by ring]
  have hG : Gpoly N = (1 + mon 0 (-1)) *
      (∏ i ∈ Finset.range N, (1 + mon (↑i + 1) 1)) *
      (∏ i ∈ Finset.range N, (1 + mon (↑i + 1) (-1))) := by
    rw [Gpoly, Hpoly, Finset.prod_mul_distrib, mul_assoc]
  rw [Gpoly, map_mul, mul_assoc (1 + mon (↑N) (-1)), ← mul_assoc (mon 1 1), h1, hH]
  calc (1 + mon (↑N) (-1)) * ((1 + mon 1 1) *
        ((∏ i ∈ Finset.range N, (1 + mon (↑i + 2) 1)) *
         (∏ i ∈ Finset.range N, (1 + mon (↑i) (-1)))))
      = ((1 + mon 1 1) * (∏ i ∈ Finset.range N, (1 + mon (↑i + 2) 1))) *
        ((∏ i ∈ Finset.range N, (1 + mon (↑i) (-1))) * (1 + mon (↑N) (-1))) := by ring
    _ = ((∏ i ∈ Finset.range N, (1 + mon (↑i + 1) 1)) * (1 + mon (↑N + 1) 1)) *
        ((1 + mon 0 (-1)) * (∏ i ∈ Finset.range N, (1 + mon (↑i + 1) (-1)))) := by
          rw [prod_shift_pos, prod_shift_neg]
    _ = (1 + mon (↑N + 1) 1) * Gpoly N := by rw [hG]; ring

private lemma coeff_mon11_shift (x : B2) (k m : ℤ) :
    (mon 1 1 * shiftHom x).coeff (k, m) = x.coeff (k - m, m - 1) := by
  simp only [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    shiftHom, AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply, shiftEquiv]
  congr 1
  ext <;> simp <;> omega

private lemma Gpoly_recurrence (N : ℕ) (k m : ℤ) (hk : k < N) :
    (Gpoly N).coeff (k, m) = (Gpoly N).coeff (k - m, m - 1) := by
  have heq := congrArg (fun x : B2 => x.coeff (k, m)) (Gpoly_func_eq N)
  have hlhs : ((1 + mon (↑N) (-1)) * mon 1 1 * shiftHom (Gpoly N)).coeff (k, m) =
      (Gpoly N).coeff (k - m, m - 1) := by
    rw [mul_assoc, add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mon11_shift]
    have h2 : (mon (↑N) (-1) * (mon 1 1 * shiftHom (Gpoly N))).coeff (k, m) = 0 := by
      rw [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      have harg : (-(((N : ℤ), (-1 : ℤ))) + (k, m)) = (k - (N : ℤ), m + 1) := by ext <;> simp <;> omega
      rw [harg, coeff_mon11_shift]
      by_contra hne
      have hsup := Gpoly_support N (k - ↑N - (m + 1), m + 1 - 1) hne
      omega
    rw [h2, add_zero]
  have hrhs : ((1 + mon (↑N + 1) 1) * Gpoly N).coeff (k, m) = (Gpoly N).coeff (k, m) := by
    rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h2 : (mon (↑N + 1) 1 * Gpoly N).coeff (k, m) = 0 := by
      simp only [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      by_contra hne
      have hsup := Gpoly_support N (-(((N : ℤ) + 1, (1 : ℤ))) + (k, m)) hne
      simp at hsup
      omega
    rw [h2, add_zero]
  rw [hlhs, hrhs] at heq
  exact heq.symm

private lemma Gpoly_formula_nat (N : ℕ) (m : ℕ) :
    ∀ k : ℤ, k < N →
      (Gpoly N).coeff (k, (m : ℤ)) = (Gpoly N).coeff (k - ((m * (m + 1) / 2 : ℕ) : ℤ), 0) := by
  induction m with
  | zero =>
    intro k _
    simp
  | succ m ih =>
    intro k hk
    rw [Gpoly_recurrence N k (m + 1 : ℕ) hk]
    have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [h1, ih (k - ((m + 1 : ℕ) : ℤ)) (by omega)]
    congr 1
    ext
    · have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
        obtain ⟨q, hq⟩ := heven
        have h2 : (m + 1) * (m + 1 + 1) = 2 * (q + (m + 1)) := by linarith
        rw [h2, hq, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      rw [htri]
      push_cast
      ring
    · rfl

private lemma Gpoly_formula (N : ℕ) (k m : ℤ) (hk : k < N) :
    (Gpoly N).coeff (k, m) = (Gpoly N).coeff (k - m * (m + 1) / 2, 0) := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [Gpoly_formula_nat N m k hk]
    congr 1
  · push_neg at hm
    have hm' : 0 ≤ -m - 1 := by omega
    lift (-m - 1) to ℕ using hm' with r hr
    have hmr : m = -(r : ℤ) - 1 := by omega
    rw [hmr, Gpoly_symm, Gpoly_formula_nat N r k hk]
    congr 1
    ext
    · have htri : (-(r : ℤ) - 1) * (-(r : ℤ) - 1 + 1) = (r : ℤ) * ((r : ℤ) + 1) := by ring
      rw [htri]
      have hcast : ((r * (r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) + 1) / 2 := by
        have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.mul_div_cancel_left _ (by decide)]
        have hq2 : (r : ℤ) * ((r : ℤ) + 1) = 2 * (q : ℤ) := by exact_mod_cast hq
        rw [hq2, Int.mul_ediv_cancel_left _ (by decide)]
      rw [hcast]
    · rfl

private lemma Hpoly_bound_snd (N : ℕ) :
    ∀ p : ℤ × ℤ, (Hpoly N).coeff p ≠ 0 → |p.2| ≤ N := by
  induction N with
  | zero =>
    intro p hp
    simp only [Hpoly, Finset.prod_range_zero] at hp
    have h1 : (1 : B2) = AddMonoidAlgebra.single (0, 0) 1 := rfl
    rw [h1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hp
    split_ifs at hp with h
    · subst h; simp
    · exact (hp rfl).elim
  | succ n ih =>
    have hstep : Hpoly (n + 1) = (Hpoly n * (1 + mon (n + 1) 1)) * (1 + mon (n + 1) (-1)) := by
      rw [Hpoly, Finset.prod_range_succ, ← Hpoly, mul_assoc]
    rw [hstep]
    -- Actually each step changes p.2 by at most 1 (either +0, +1, -1, or +0), wait:
    -- (1 + mon (n+1) 1) * (1 + mon (n+1) (-1)) = 1 + mon (n+1) 1 + mon (n+1) (-1) + mon (2n+2) 0!
    -- Even easier: just bound by 2*N! Wait: |p.2| <= N is STILL true because +1 and -1 combine to 0, +1, -1!
    have hfac : (1 + mon (n + 1) 1) * (1 + mon (n + 1) (-1)) =
        (1 + mon (2 * (n : ℤ) + 2) 0) + (mon (n + 1) 1 + mon (n + 1) (-1)) := by
      have hmul : mon (n + 1) 1 * mon (n + 1) (-1) = mon (2 * (n : ℤ) + 2) 0 := by
        rw [mon_mul]; congr 1 <;> ring
      linear_combination hmul
    rw [mul_assoc, hfac, mul_add]
    refine support_add_subset _ _ _ ?_ ?_
    · refine support_mul_single (Hpoly n) (2 * (n : ℤ) + 2) 0 _
        (fun p hp => by have h := ih p hp; push_cast; omega) ?_
      intro p hp
      have h := ih p hp
      push_cast; simp; omega
    · rw [mul_add]
      refine support_add_subset _ _ _ ?_ ?_
      · intro q hq
        simp only [mon, AddMonoidAlgebra.coeff_mul_single_apply, mul_one] at hq
        have h := ih (q + -(((n : ℤ) + 1, (1 : ℤ)))) hq
        simp only [Prod.snd_add, Prod.snd_neg] at h
        push_cast
        have := abs_le.mp h
        exact abs_le.mpr ⟨by omega, by omega⟩
      · intro q hq
        simp only [mon, AddMonoidAlgebra.coeff_mul_single_apply, mul_one] at hq
        have h := ih (q + -(((n : ℤ) + 1, (-1 : ℤ)))) hq
        simp only [Prod.snd_add, Prod.snd_neg] at h
        push_cast
        have := abs_le.mp h
        exact abs_le.mpr ⟨by omega, by omega⟩

private noncomputable def cSeries (N : ℕ) : PS :=
  PowerSeries.mk fun k => (Gpoly N).coeff ((k : ℤ), 0)

private noncomputable def ev1Hom : B2 →+* B1 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2)
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }

private lemma ev1Hom_mon (a b : ℤ) : ev1Hom (mon a b) = mon1 a := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (a, b) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private noncomputable def toPS (x : B1) : PS :=
  PowerSeries.mk fun k => x.coeff (k : ℤ)

private lemma toPS_add (x y : B1) : toPS (x + y) = toPS x + toPS y := by
  ext k; simp [toPS, AddMonoidAlgebra.coeff_add]

private lemma toPS_mon1 (a : ℕ) : toPS (mon1 (a : ℤ)) = (X : PS) ^ a := by
  ext k
  simp only [toPS, coeff_mk, mon1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (Int.ofNat.inj h1.symm)).elim
  · exact (h1 (by rw [h2])).elim
  · rfl

private lemma toPS_one : toPS 1 = 1 := by
  simpa [mon1] using toPS_mon1 0

private lemma toPS_mul (x y : B1)
    (hx : ∀ a : ℤ, x.coeff a ≠ 0 → 0 ≤ a)
    (hy : ∀ a : ℤ, y.coeff a ≠ 0 → 0 ≤ a) :
    toPS (x * y) = toPS x * toPS y := by
  ext k
  simp only [toPS, coeff_mk, PowerSeries.coeff_mul]
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  rw [Finsupp.sum]
  have hsub : x.coeff.support.filter (fun a => y.coeff (-a + (k : ℤ)) ≠ 0) ⊆
      (Finset.range (k + 1)).image (fun i : ℕ => (i : ℤ)) := by
    intro a ha
    rw [Finset.mem_filter, Finsupp.mem_support_iff] at ha
    have ha0 := hx a ha.1
    have hb0 := hy (-a + (k : ℤ)) ha.2
    rw [Finset.mem_image]
    refine ⟨a.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have h1 : ∑ a ∈ x.coeff.support, x.coeff a * y.coeff (-a + (k : ℤ)) =
      ∑ a ∈ x.coeff.support.filter (fun a => y.coeff (-a + (k : ℤ)) ≠ 0),
        x.coeff a * y.coeff (-a + (k : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot => ?_
    simp only [Finset.mem_filter, not_and, Decidable.not_not] at hnot
    by_cases ha : a ∈ x.coeff.support
    · rw [hnot ha, mul_zero]
    · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
  rw [h1]
  have h2 : ∑ a ∈ x.coeff.support.filter (fun a => y.coeff (-a + (k : ℤ)) ≠ 0),
        x.coeff a * y.coeff (-a + (k : ℤ)) =
      ∑ a ∈ (Finset.range (k + 1)).image (fun i : ℕ => (i : ℤ)),
        x.coeff a * y.coeff (-a + (k : ℤ)) := by
    refine Finset.sum_subset hsub fun a _ hnot => ?_
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and, Decidable.not_not] at hnot
    by_cases hxa : x.coeff a = 0
    · rw [hxa, zero_mul]
    · rw [hnot hxa, mul_zero]
  rw [h2, Finset.sum_image (g := fun i : ℕ => (i : ℤ)) (fun i _ j _ hij => Nat.cast_injective hij)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => x.coeff (i : ℤ) * y.coeff (j : ℤ))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 2
  omega

private lemma support_finprod_B1 (s : Finset ℕ) (g : ℕ → ℕ) :
    ∀ a : ℤ, (∏ i ∈ s, ((1 : B1) + mon1 (g i : ℤ))).coeff a ≠ 0 → 0 ≤ a := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro a ha
    rw [Finset.prod_empty] at ha
    have h1 : (1 : B1) = AddMonoidAlgebra.single 0 1 := rfl
    rw [h1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at ha
    split_ifs at ha with h
    · subst h; omega
    · exact (ha rfl).elim
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, mul_comm, mul_add, mul_one]
    refine support_add_subset _ _ _ ih ?_
    intro a ha
    simp only [mon1, AddMonoidAlgebra.coeff_mul_single_apply, mul_one] at ha
    have h := ih (a + -(g x : ℤ)) ha
    omega

private lemma toPS_finprod (s : Finset ℕ) (g : ℕ → ℕ) :
    toPS (∏ i ∈ s, ((1 : B1) + mon1 (g i : ℤ))) =
    ∏ i ∈ s, ((1 : PS) + X ^ (g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [toPS_one]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ← ih]
    rw [toPS_mul]
    · rw [toPS_add, toPS_one, toPS_mon1]
    · intro a ha
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
      by_contra hlt
      have h1 : (1 : B1).coeff a = 0 := by
        have h1' : (1 : B1) = AddMonoidAlgebra.single 0 1 := rfl
        rw [h1', AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega)]
      have h2 : (mon1 (g x : ℤ)).coeff a = 0 := by
        rw [mon1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega)]
      rw [h1, h2, add_zero] at ha
      exact ha rfl
    · exact support_finprod_B1 s g

private lemma mapDomain_apply_sum {α β : Type*} [DecidableEq β]
    (f : α → β) (x : α →₀ ZMod 2) (b : β) :
    (Finsupp.mapDomain f x) b = ∑ a ∈ x.support.filter (fun a => f a = b), x a := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp only [Finsupp.sum, Finsupp.single_apply]
  rw [← Finset.sum_filter]

private lemma ev1Hom_Hpoly_coeff (N : ℕ) (k : ℤ) :
    (ev1Hom (Hpoly N)).coeff k = (Hpoly N).coeff (k, 0) := by
  have hmap : (ev1Hom (Hpoly N)).coeff k =
      ∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (Hpoly N).coeff (k, b) := by
    change (Finsupp.mapDomain Prod.fst (Hpoly N).coeff) k = _
    rw [mapDomain_apply_sum]
    have hsub : ((Hpoly N).coeff.support.filter (fun p => p.1 = k)) ⊆
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun b => (k, b)) := by
      intro p hp
      rw [Finset.mem_filter, Finsupp.mem_support_iff] at hp
      have hb := Hpoly_bound_snd N p hp.1
      rw [Finset.mem_image]
      refine ⟨p.2, Finset.mem_Icc.mpr (abs_le.mp hb), ?_⟩
      ext <;> simp [hp.2]
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ hab => by simpa using congrArg Prod.snd hab)]
    · intro p hp hnot
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hnot
      rcases Finset.mem_image.mp hp with ⟨b, _, rfl⟩
      by_contra hne
      exact hnot hne rfl
  rw [hmap]
  have hinv := sum_zmod2_involution (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun b => (Hpoly N).coeff (k, b)) (fun b => -b)
    (fun b hb => by
      simp only [Finset.mem_Icc] at hb ⊢
      omega)
    (fun b _ => neg_neg b)
    (fun b _ => Hpoly_symm N k b)
  rw [hinv]
  have hfilt : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun b => -b = b) = {0} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton]

private lemma Hpoly_zero_eq_sum_Gpoly (N : ℕ) (k : ℤ) :
    (Hpoly N).coeff (k, 0) = ∑ m ∈ Finset.range (N + 1), (Gpoly N).coeff (k, (m : ℤ)) := by
  have htel : ∀ r : ℕ,
      ∑ m ∈ Finset.range r, (Gpoly N).coeff (k, (m : ℤ)) =
      (Hpoly N).coeff (k, 0) + (Hpoly N).coeff (k, (r : ℤ)) := by
    intro r
    induction r with
    | zero => simp [zmod2_add_self]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Gpoly_coeff]
      have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have hcancel : (Hpoly N).coeff (k, (r : ℤ)) + (Hpoly N).coeff (k, (r : ℤ)) = 0 :=
        zmod2_add_self _
      calc (Hpoly N).coeff (k, 0) + (Hpoly N).coeff (k, (r : ℤ)) +
            ((Hpoly N).coeff (k, (r : ℤ)) + (Hpoly N).coeff (k, (r : ℤ) + 1))
          = (Hpoly N).coeff (k, 0) +
            ((Hpoly N).coeff (k, (r : ℤ)) + (Hpoly N).coeff (k, (r : ℤ))) +
            (Hpoly N).coeff (k, (r : ℤ) + 1) := by ring
        _ = (Hpoly N).coeff (k, 0) + (Hpoly N).coeff (k, (r : ℤ) + 1) := by rw [hcancel, add_zero]
  rw [htel (N + 1)]
  have hzero : (Hpoly N).coeff (k, ((N + 1 : ℕ) : ℤ)) = 0 := by
    by_contra hne
    have h := Hpoly_bound_snd N (k, ((N + 1 : ℕ) : ℤ)) hne
    simp only [abs_le] at h
    omega
  rw [hzero, add_zero]

private lemma coeff_E1_sq_eq_cSeries_mul_ψ (N k : ℕ) (hk : k < N) :
    coeff k (E 1 ^ 2) = coeff k (cSeries N * ψ 1) := by
  -- LHS: coeff k (E 1 ^ 2) = coeff k (toPS (ev1Hom (Hpoly N)))
  have hE1 : coeff k (E 1 ^ 2) = (ev1Hom (Hpoly N)).coeff (k : ℤ) := by
    have hev : ev1Hom (Hpoly N) = (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((i + 1 : ℕ) : ℤ))) ^ 2 := by
      rw [Hpoly, map_prod, sq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [map_mul, map_add, map_one, ev1Hom_mon]
    have hps : toPS (ev1Hom (Hpoly N)) = (∏ i ∈ Finset.range N, ((1 : PS) - X ^ (i + 1))) ^ 2 := by
      rw [hev, sq, toPS_mul _ _ (support_finprod_B1 _ _) (support_finprod_B1 _ _), ← sq,
        toPS_finprod (Finset.range N) (fun i => i + 1)]
      congr 1
      refine Finset.prod_congr rfl fun i _ => (sub_eq_add_PS _ _).symm
    have hc : (ev1Hom (Hpoly N)).coeff (k : ℤ) = coeff k (toPS (ev1Hom (Hpoly N))) := by
      simp [toPS]
    rw [hc, hps, sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_E1_eq_finprod N p.1 (by omega), coeff_E1_eq_finprod N p.2 (by omega)]
  rw [hE1, ev1Hom_Hpoly_coeff, Hpoly_zero_eq_sum_Gpoly]
  -- RHS: coeff k (cSeries N * ψ 1)
  rw [PowerSeries.coeff_mul]
  have htri_inj : ∀ m1 m2 : ℕ, m1 * (m1 + 1) / 2 = m2 * (m2 + 1) / 2 → m1 = m2 := by
    intro m1 m2 heq
    have h2 : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m =>
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hmul : m1 * (m1 + 1) = m2 * (m2 + 1) := by
      rw [← h2 m1, ← h2 m2, heq]
    nlinarith
  have h1 : ∑ m ∈ Finset.range (N + 1), (Gpoly N).coeff ((k : ℤ), (m : ℤ)) =
      ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m * (m + 1) / 2 ≤ k),
        coeff (k - m * (m + 1) / 2) (cSeries N) := by
    calc ∑ m ∈ Finset.range (N + 1), (Gpoly N).coeff ((k : ℤ), (m : ℤ))
        = ∑ m ∈ Finset.range (N + 1),
            (Gpoly N).coeff ((k : ℤ) - ((m * (m + 1) / 2 : ℕ) : ℤ), 0) := by
          refine Finset.sum_congr rfl fun m _ => Gpoly_formula_nat N m (k : ℤ) (by omega)
      _ = ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m * (m + 1) / 2 ≤ k),
            (Gpoly N).coeff ((k : ℤ) - ((m * (m + 1) / 2 : ℕ) : ℤ), 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm' hnot => ?_
          simp only [Finset.mem_filter, not_and, not_le] at hnot
          have hlt := hnot hm'
          by_contra hne
          have hsup := Gpoly_support N ((k : ℤ) - ((m * (m + 1) / 2 : ℕ) : ℤ), 0) hne
          omega
      _ = ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m * (m + 1) / 2 ≤ k),
            coeff (k - m * (m + 1) / 2) (cSeries N) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hle := (Finset.mem_filter.mp hm).2
          simp only [cSeries, coeff_mk]
          congr 1
          ext
          · omega
          · rfl
  rw [h1]
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 (cSeries N) * coeff p.2 (ψ 1) =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => ∃ m : ℕ, m * (m + 1) / 2 = p.2),
        coeff p.1 (cSeries N) := by
    have hrew : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        coeff p.1 (cSeries N) * coeff p.2 (ψ 1) =
        if ∃ m : ℕ, m * (m + 1) / 2 = p.2 then coeff p.1 (cSeries N) else 0 := by
      intro p _
      simp only [ψ, coeff_mk, one_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [h2]
  refine Finset.sum_bij (fun m _ => (k - m * (m + 1) / 2, m * (m + 1) / 2)) ?_ ?_ ?_ ?_
  · intro m hm
    have hle := (Finset.mem_filter.mp hm).2
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨by omega, ⟨m, rfl⟩⟩
  · intro m1 _ m2 _ heq
    have h := congrArg Prod.snd heq
    exact htri_inj m1 m2 h
  · intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases hp.2 with ⟨m, hm⟩
    have hmle : m ≤ k := by
      by_contra hgt
      push_neg at hgt
      have : m * (m + 1) / 2 ≥ m := by
        have h2' : 2 * m ≤ m * (m + 1) := by nlinarith
        omega
      omega
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
    ext <;> simp <;> omega
  · intro _ _; rfl

private noncomputable def ev2Hom : B2 →+* B1 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2)
    { toFun := fun p => 2 * p.1 + p.2,
      map_zero' := by simp,
      map_add' := fun p q => by simp; ring }

private lemma ev2Hom_mon (a b : ℤ) : ev2Hom (mon a b) = mon1 (2 * a + b) := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (a, b) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma ev2Hom_zG_prod (N : ℕ) :
    ev2Hom (mon 0 1 * Gpoly N) =
    (1 + mon1 ((2 * N + 1 : ℕ) : ℤ)) *
    (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))) ^ 2 := by
  have h1 : mon 0 1 * (1 + mon 0 (-1)) = 1 + mon 0 1 := by
    rw [mul_add, mul_one, mon_mul]
    have h0 : (0 : ℤ) + 0 = 0 := rfl
    have h0' : (1 : ℤ) + -1 = 0 := by omega
    rw [h0, h0', mon_zero, add_comm]
  rw [Gpoly, ← mul_assoc, h1, Hpoly, Finset.prod_mul_distrib, map_mul, map_mul,
    map_add, map_one, ev2Hom_mon, map_prod, map_prod]
  have hp1 : ∏ i ∈ Finset.range N, ev2Hom (1 + mon (↑i + 1) 1) =
      ∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 3 : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, map_one, ev2Hom_mon]
    rw [show 2 * ((i : ℤ) + 1) + 1 = ((2 * i + 3 : ℕ) : ℤ) by push_cast; ring]
  have hp2 : ∏ i ∈ Finset.range N, ev2Hom (1 + mon (↑i + 1) (-1)) =
      ∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, map_one, ev2Hom_mon]
    rw [show 2 * ((i : ℤ) + 1) + (-1) = ((2 * i + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [hp1, hp2]
  have hshift : (1 + mon1 (2 * 0 + 1)) *
      (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 3 : ℕ) : ℤ))) =
      (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))) *
      (1 + mon1 ((2 * N + 1 : ℕ) : ℤ)) := by
    clear hp1 hp2 h1
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, Finset.prod_range_succ]
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  rw [← mul_assoc, hshift, sq]
  ring

private lemma ev2Hom_zG_coeff (N d : ℕ) (hd : d < N) :
    (ev2Hom (mon 0 1 * Gpoly N)).coeff (d : ℤ) = coeff d ((cSeries N) ^ 2) := by
  have hLHS : (ev2Hom (mon 0 1 * Gpoly N)).coeff (d : ℤ) =
      ∑ p ∈ (mon 0 1 * Gpoly N).coeff.support.filter (fun p => 2 * p.1 + p.2 = (d : ℤ)),
        (mon 0 1 * Gpoly N).coeff p := by
    change (Finsupp.mapDomain (fun p : ℤ × ℤ => 2 * p.1 + p.2) (mon 0 1 * Gpoly N).coeff) (d : ℤ) = _
    rw [mapDomain_apply_sum]
  rw [hLHS]
  -- Change variable p = (n, t) where (mon 0 1 * Gpoly N).coeff (n, t) = (Gpoly N).coeff (n, t - 1)
  -- For any p in support with 2*p.1 + p.2 = d:
  -- Gpoly N has n >= 0 and n + (t - 1) >= -1, i.e., n + t >= 0.
  -- So n = (2n + t) - (n + t) <= d < N, and |t| <= d + N (in fact t = d - 2n in [-d, d]).
  have hsub : ((mon 0 1 * Gpoly N).coeff.support.filter (fun p => 2 * p.1 + p.2 = (d : ℤ))) ⊆
      (Finset.Icc (-(d : ℤ)) (d : ℤ)).image (fun t => (((d : ℤ) - t) / 2, t)) := by
    intro p hp
    rw [Finset.mem_filter, Finsupp.mem_support_iff] at hp
    have hcoeff : (mon 0 1 * Gpoly N).coeff p = (Gpoly N).coeff (p.1, p.2 - 1) := by
      simp only [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      congr 1; ext <;> simp <;> omega
    rw [hcoeff] at hp
    have hsup := Gpoly_support N (p.1, p.2 - 1) hp.1
    simp only at hsup
    rw [Finset.mem_image]
    refine ⟨p.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext <;> simp <;> omega
  have hsum1 : ∑ p ∈ (mon 0 1 * Gpoly N).coeff.support.filter (fun p => 2 * p.1 + p.2 = (d : ℤ)),
        (mon 0 1 * Gpoly N).coeff p =
      ∑ t ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).filter (fun t => 2 ∣ ((d : ℤ) - t)),
        (Gpoly N).coeff (((d : ℤ) - t) / 2, t - 1) := by
    have hsub2 : ((mon 0 1 * Gpoly N).coeff.support.filter (fun p => 2 * p.1 + p.2 = (d : ℤ))) ⊆
        ((Finset.Icc (-(d : ℤ)) (d : ℤ)).filter (fun t => 2 ∣ ((d : ℤ) - t))).image
          (fun t => (((d : ℤ) - t) / 2, t)) := by
      intro p hp
      have h1 := hsub hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_image] at h1 ⊢
      rcases h1 with ⟨t, ht, hpt⟩
      have hpt2 : p.2 = t := (congrArg Prod.snd hpt).symm
      refine ⟨t, Finset.mem_filter.mpr ⟨ht, ⟨p.1, by omega⟩⟩, hpt⟩
    rw [Finset.sum_subset hsub2]
    · rw [Finset.sum_image (fun a _ b _ hab => by simpa using congrArg Prod.snd hab)]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [mon, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      congr 1; ext <;> simp <;> omega
    · intro p hp hnot
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hnot
      rw [Finset.mem_image] at hp
      rcases hp with ⟨t, ht, rfl⟩
      have hdiv := (Finset.mem_filter.mp ht).2
      have h2eq : 2 * (((d : ℤ) - t) / 2) + t = (d : ℤ) := by
        obtain ⟨q, hq⟩ := hdiv
        rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
        omega
      by_contra hne
      exact hnot hne h2eq
  rw [hsum1]
  -- Substitute Gpoly_formula for each term! Note ((d - t)/2) <= d < N when (d - t)/2 + t >= 0,
  -- Wait: if (d - t)/2 >= N, could t be negative enough? We took t in [-d, d], so (d - t)/2 <= d < N ALWAYS!
  have hsub_form : ∑ t ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).filter (fun t => 2 ∣ ((d : ℤ) - t)),
        (Gpoly N).coeff (((d : ℤ) - t) / 2, t - 1) =
      ∑ t ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).filter (fun t => 2 ∣ ((d : ℤ) - t)),
        (Gpoly N).coeff (((d : ℤ) - t ^ 2) / 2, 0) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hlt : ((d : ℤ) - t) / 2 < (N : ℤ) := by omega
    rw [Gpoly_formula N (((d : ℤ) - t) / 2) (t - 1) hlt]
    congr 1
    ext
    · obtain ⟨q, hq⟩ := ht.2
      have h1 : ((d : ℤ) - t) / 2 = q := by rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
      have h2 : (t - 1) * (t - 1 + 1) = t * (t - 1) := by ring
      have heven : 2 ∣ t * (t - 1) := by
        rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      obtain ⟨r, hr⟩ := heven
      have h3 : (t - 1) * (t - 1 + 1) / 2 = r := by
        rw [h2, hr, Int.mul_ediv_cancel_left _ (by decide)]
      have h4 : (d : ℤ) - t ^ 2 = 2 * (q - r) := by linarith
      rw [h1, h3, h4, Int.mul_ediv_cancel_left _ (by decide)]
    · rfl
  rw [hsub_form]
  -- Pair t with -t!
  have hinv := sum_zmod2_involution
    ((Finset.Icc (-(d : ℤ)) (d : ℤ)).filter (fun t => 2 ∣ ((d : ℤ) - t)))
    (fun t => (Gpoly N).coeff (((d : ℤ) - t ^ 2) / 2, 0))
    (fun t => -t)
    (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨q, hq⟩ := ht.2
      exact ⟨q + t, by linarith⟩)
    (fun t _ => neg_neg t)
    (fun t _ => by simp)
  rw [hinv]
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · rw [coeff_sq_even, cSeries, coeff_mk]
    have hfilt : ((Finset.Icc (-(↑(2 * m) : ℤ)) (↑(2 * m) : ℤ)).filter
        (fun t => 2 ∣ ((↑(2 * m) : ℤ) - t))).filter (fun t => -t = t) = {0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl
        refine ⟨⟨⟨by omega, by omega⟩, ⟨m, by push_cast; ring⟩⟩, by omega⟩
    rw [hfilt, Finset.sum_singleton]
    congr 1
    ext
    · push_cast; omega
    · rfl
  · rw [coeff_sq_odd]
    have hfilt : ((Finset.Icc (-(↑(2 * m + 1) : ℤ)) (↑(2 * m + 1) : ℤ)).filter
        (fun t => 2 ∣ ((↑(2 * m + 1) : ℤ) - t))).filter (fun t => -t = t) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro h ht
      have ht0 : t = 0 := by omega
      subst ht0
      obtain ⟨q, hq⟩ := h.2
      omega
    rw [hfilt, Finset.sum_empty]

private lemma finprod_odd_mul_even (N : ℕ) :
    (∏ i ∈ Finset.range N, ((1 : PS) - X ^ (2 * i + 1))) *
    (∏ i ∈ Finset.range N, ((1 : PS) - X ^ (2 * (i + 1)))) =
    ∏ j ∈ Finset.range (2 * N), ((1 : PS) - X ^ (j + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ]
    calc ((∏ i ∈ Finset.range n, ((1 : PS) - X ^ (2 * i + 1))) * (1 - X ^ (2 * n + 1))) *
         ((∏ i ∈ Finset.range n, ((1 : PS) - X ^ (2 * (i + 1)))) * (1 - X ^ (2 * n + 1 + 1)))
        = ((∏ i ∈ Finset.range n, ((1 : PS) - X ^ (2 * i + 1))) *
           (∏ i ∈ Finset.range n, ((1 : PS) - X ^ (2 * (i + 1))))) *
          (1 - X ^ (2 * n + 1)) * (1 - X ^ (2 * n + 1 + 1)) := by ring
      _ = (∏ j ∈ Finset.range (2 * n), ((1 : PS) - X ^ (j + 1))) *
          (1 - X ^ (2 * n + 1)) * (1 - X ^ (2 * n + 1 + 1)) := by rw [ih]

private lemma coeff_cSeries_mul_E1_sq (N k : ℕ) (hk : 2 * k < N) :
    coeff k (cSeries N * E 1 ^ 2) = coeff k (E 1) := by
  -- Prove coeff (2*k) ((cSeries N * E 1 ^ 2) ^ 2) = coeff (2*k) (E 1 ^ 2)
  rw [← coeff_sq_even (cSeries N * E 1 ^ 2) k, ← coeff_sq_even (E 1) k, mul_pow]
  -- (cSeries N)^2 agrees with toPS (ev2Hom (mon 0 1 * Gpoly N)) on all d < N
  let P_odd : PS := ∏ i ∈ Finset.range N, ((1 : PS) - X ^ (2 * i + 1))
  let P_even : PS := ∏ i ∈ Finset.range N, ((1 : PS) - X ^ (2 * (i + 1)))
  let P_all : PS := ∏ j ∈ Finset.range (2 * N), ((1 : PS) - X ^ (j + 1))
  let P_N : PS := ∏ j ∈ Finset.range N, ((1 : PS) - X ^ (j + 1))
  have hc2 : ∀ d < N, coeff d ((cSeries N) ^ 2) = coeff d (P_odd ^ 2) := by
    intro d hd
    rw [← ev2Hom_zG_coeff N d hd, ev2Hom_zG_prod]
    have hps : toPS ((1 + mon1 ((2 * N + 1 : ℕ) : ℤ)) *
        (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))) ^ 2) =
        ((1 : PS) - X ^ (2 * N + 1)) * P_odd ^ 2 := by
      rw [sq, toPS_mul, toPS_add, toPS_one, toPS_mon1,
        toPS_mul _ _ (support_finprod_B1 _ _) (support_finprod_B1 _ _),
        toPS_finprod (Finset.range N) (fun i => 2 * i + 1), ← sq, ← sub_eq_add_PS]
      · congr 1
        congr 1
        refine Finset.prod_congr rfl fun i _ => (sub_eq_add_PS _ _).symm
      · intro a ha
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        by_contra hlt
        have h1 : (1 : B1).coeff a = 0 := by
          have h1' : (1 : B1) = AddMonoidAlgebra.single 0 1 := rfl
          rw [h1', AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega)]
        have h2 : (mon1 ((2 * N + 1 : ℕ) : ℤ)).coeff a = 0 := by
          rw [mon1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega)]
        rw [h1, h2, add_zero] at ha
        exact ha rfl
      · intro a ha
        rw [AddMonoidAlgebra.coeff_mul_apply_left] at ha
        by_contra hlt
        have h0 : ∀ b ∈ (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))).coeff.support,
            (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))).coeff b *
            (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))).coeff (-b + a) = 0 := by
          intro b hb
          have hb0 := support_finprod_B1 (Finset.range N) (fun i => 2 * i + 1) b
            (Finsupp.mem_support_iff.mp hb)
          have hneg : (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))).coeff (-b + a) = 0 := by
            by_contra hne
            have := support_finprod_B1 (Finset.range N) (fun i => 2 * i + 1) (-b + a) hne
            omega
          rw [hneg, mul_zero]
        rw [Finsupp.sum, Finset.sum_eq_zero h0] at ha
        exact ha rfl
    have hcoeff : ((1 + mon1 ((2 * N + 1 : ℕ) : ℤ)) *
        (∏ i ∈ Finset.range N, ((1 : B1) + mon1 ((2 * i + 1 : ℕ) : ℤ))) ^ 2).coeff (d : ℤ) =
        coeff d (((1 : PS) - X ^ (2 * N + 1)) * P_odd ^ 2) := by
      rw [← hps]; simp [toPS]
    rw [hcoeff, mul_comm, coeff_prod_mul_one_sub_X_pow _ (by omega)]
  have hE14 : ∀ d ≤ N, coeff d ((E 1 ^ 2) ^ 2) = coeff d (P_even ^ 2) := by
    intro d hd
    have hPe : P_even = P_N ^ 2 := by
      rw [sq_eq_expand_two, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [map_sub, map_one, map_pow, PowerSeries.expand_X, pow_mul]
    rw [hPe, sq (E 1 ^ 2), sq (P_N ^ 2), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hsq : ∀ m ≤ N, coeff m (E 1 ^ 2) = coeff m (P_N ^ 2) := by
      intro m hm
      rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [coeff_E1_eq_finprod N q.1 (by omega), coeff_E1_eq_finprod N q.2 (by omega)]
    rw [hsq p.1 (by omega), hsq p.2 (by omega)]
  have hprod : coeff (2 * k) ((cSeries N) ^ 2 * (E 1 ^ 2) ^ 2) =
      coeff (2 * k) (P_odd ^ 2 * P_even ^ 2) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hc2 p.1 (by omega), hE14 p.2 (by omega)]
  rw [hprod, ← mul_pow, finprod_odd_mul_even N]
  -- Now coeff (2*k) (P_all ^ 2) = coeff (2*k) (E 1 ^ 2)
  rw [coeff_sq_even, coeff_sq_even, coeff_E1_eq_finprod (2 * N) k (by omega)]

private lemma E1_cubed_eq_ψ1 : E 1 ^ 3 = ψ 1 := by
  have h4 : E 1 ^ 4 = E 1 * ψ 1 := by
    ext n
    let N := 2 * n + 2
    have h1 : coeff n (E 1 ^ 4) = coeff n (E 1 ^ 2 * (cSeries N * ψ 1)) := by
      rw [show E 1 ^ 4 = E 1 ^ 2 * E 1 ^ 2 by ring, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_E1_sq_eq_cSeries_mul_ψ N p.2 (by omega)]
    have h2 : coeff n ((cSeries N * E 1 ^ 2) * ψ 1) = coeff n (E 1 * ψ 1) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_cSeries_mul_E1_sq N p.1 (by omega)]
    rw [h1, ← h2]
    congr 1
    ring
  have hmul : E 1 * E 1 ^ 3 = E 1 * ψ 1 := by
    rw [← h4]; ring
  exact (isUnit_E 1 one_ne_zero).mul_left_cancel hmul

private lemma E_cubed_eq_ψ (j : ℕ) (hj : j ≠ 0) : E j ^ 3 = ψ j := by
  rw [E_eq_expand j hj, ← map_pow, E1_cubed_eq_ψ1, ← ψ_eq_expand j hj]

-- ============================================================
-- Step 2: ψ 1 * ψ 3 = ψ 4 + X * ψ 12 via explicit involution
-- ============================================================

private def step2Inv (p : ℕ × ℕ) : ℕ × ℕ :=
  let x := p.1
  let y := p.2
  if x = y ∨ x = 3 * y then (x, y)
  else if x % 4 = y % 4 then
    (if x ≥ 3 * y then (x - 3 * y) / 2 else (3 * y - x) / 2, (x + y) / 2)
  else
    ((x + 3 * y) / 2, if x ≥ y then (x - y) / 2 else (y - x) / 2)

private lemma step2Inv_mem (n : ℕ) (p : ℕ × ℕ)
    (hx : Odd p.1) (hy : Odd p.2) (heq : p.1 ^ 2 + 3 * p.2 ^ 2 = 8 * n + 4) :
    Odd (step2Inv p).1 ∧ Odd (step2Inv p).2 ∧
    (step2Inv p).1 ^ 2 + 3 * (step2Inv p).2 ^ 2 = 8 * n + 4 := by
  rcases p with ⟨x, y⟩
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  dsimp only [step2Inv]
  split_ifs with hfix hmod hgt hgt'
  · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, heq⟩
  · refine ⟨⟨(a - 3 * b - 1) / 2, by omega⟩, ⟨(a + b) / 2, by omega⟩, ?_⟩
    have h1 : (2 * a + 1 - 3 * (2 * b + 1)) / 2 = a - 3 * b - 1 := by omega
    have h2 : (2 * a + 1 + (2 * b + 1)) / 2 = a + b + 1 := by omega
    rw [h1, h2]
    have hc1 : ((a - 3 * b - 1 : ℕ) : ℤ) = (a : ℤ) - 3 * (b : ℤ) - 1 := by omega
    zify at heq ⊢
    rw [hc1]
    nlinarith
  · refine ⟨⟨(3 * b - a) / 2, by omega⟩, ⟨(a + b) / 2, by omega⟩, ?_⟩
    have h1 : (3 * (2 * b + 1) - (2 * a + 1)) / 2 = 3 * b - a + 1 := by omega
    have h2 : (2 * a + 1 + (2 * b + 1)) / 2 = a + b + 1 := by omega
    rw [h1, h2]
    have hc1 : ((3 * b - a : ℕ) : ℤ) = 3 * (b : ℤ) - (a : ℤ) := by omega
    zify at heq ⊢
    rw [hc1]
    nlinarith
  · refine ⟨⟨(a + 3 * b + 1) / 2, by omega⟩, ⟨(a - b - 1) / 2, by omega⟩, ?_⟩
    have h1 : (2 * a + 1 + 3 * (2 * b + 1)) / 2 = a + 3 * b + 2 := by omega
    have h2 : (2 * a + 1 - (2 * b + 1)) / 2 = a - b := by omega
    rw [h1, h2]
    have hc2 : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
    zify at heq ⊢
    rw [hc2]
    nlinarith
  · refine ⟨⟨(a + 3 * b + 1) / 2, by omega⟩, ⟨(b - a - 1) / 2, by omega⟩, ?_⟩
    have h1 : (2 * a + 1 + 3 * (2 * b + 1)) / 2 = a + 3 * b + 2 := by omega
    have h2 : (2 * b + 1 - (2 * a + 1)) / 2 = b - a := by omega
    rw [h1, h2]
    have hc2 : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
    zify at heq ⊢
    rw [hc2]
    nlinarith

private lemma step2Inv_invol (p : ℕ × ℕ) (hx : Odd p.1) (hy : Odd p.2) :
    step2Inv (step2Inv p) = p := by
  rcases p with ⟨x, y⟩
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  dsimp only [step2Inv]
  split_ifs <;> ext <;> omega

private lemma step2Inv_fixed_iff (p : ℕ × ℕ) (hx : Odd p.1) (hy : Odd p.2) :
    step2Inv p = p ↔ p.1 = p.2 ∨ p.1 = 3 * p.2 := by
  rcases p with ⟨x, y⟩
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  dsimp only [step2Inv]
  constructor
  · intro h
    split_ifs at h with hfix hmod hgt hgt'
    · exact hfix
    · have := congrArg Prod.snd h; omega
    · have := congrArg Prod.snd h; omega
    · have := congrArg Prod.fst h; omega
    · have := congrArg Prod.fst h; omega
  · intro hfix
    rw [if_pos hfix]

private lemma htri_eq (k : ℕ) : (2 * k + 1) ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  nlinarith

private lemma htri_inj (x y : ℕ) (h : x * (x + 1) / 2 = y * (y + 1) / 2) : x = y := by
  have h1 := htri_eq x
  have h2 := htri_eq y
  have hsq : (2 * x + 1) ^ 2 = (2 * y + 1) ^ 2 := by omega
  nlinarith only [hsq]

private noncomputable def S_set (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (8 * n + 5) ×ˢ Finset.range (8 * n + 5)).filter
    (fun p => Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = 8 * n + 4)

private lemma ψ1_mul_ψ3_lhs (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 (ψ 1) * coeff p.2 (ψ 3) =
      ∑ _p ∈ S_set n, (1 : ZMod 2) := by
  have hrew : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff p.1 (ψ 1) * coeff p.2 (ψ 3) =
      if (∃ a : ℕ, a * (a + 1) / 2 = p.1) ∧ (∃ b : ℕ, 3 * (b * (b + 1) / 2) = p.2)
      then (1 : ZMod 2) else 0 := by
    intro p _
    simp only [ψ, coeff_mk, one_mul]
    by_cases h1 : ∃ a : ℕ, a * (a + 1) / 2 = p.1 <;>
      by_cases h2 : ∃ b : ℕ, 3 * (b * (b + 1) / 2) = p.2 <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij
    (fun p hp =>
      let h := (Finset.mem_filter.mp hp).2
      (2 * h.1.choose + 1, 2 * h.2.choose + 1)) ?_ ?_ ?_ ?_
  · intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem.1
    have ha := hmem.2.1.choose_spec
    have hb := hmem.2.2.choose_spec
    have hsq : (2 * hmem.2.1.choose + 1) ^ 2 + 3 * (2 * hmem.2.2.choose + 1) ^ 2 = 8 * n + 4 := by
      rw [htri_eq, htri_eq]
      omega
    simp only [S_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩,
      ⟨hmem.2.1.choose, rfl⟩, ⟨hmem.2.2.choose, rfl⟩, hsq⟩
  · intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have ha1 := h1.1.choose_spec
    have hb1 := h1.2.choose_spec
    have ha2 := h2.1.choose_spec
    have hb2 := h2.2.choose_spec
    have hfst : h1.1.choose = h2.1.choose := by
      have h := congrArg Prod.fst heq
      dsimp only at h
      omega
    have hsnd : h1.2.choose = h2.2.choose := by
      have h := congrArg Prod.snd heq
      dsimp only at h
      omega
    ext
    · rw [← ha1, ← ha2, hfst]
    · rw [← hb1, ← hb2, hsnd]
  · intro q hq
    simp only [S_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    rcases hq.2.1 with ⟨a, ha⟩
    rcases hq.2.2.1 with ⟨b, hb⟩
    have hsq := hq.2.2.2
    rw [ha, hb, htri_eq, htri_eq] at hsq
    let p : ℕ × ℕ := (a * (a + 1) / 2, 3 * (b * (b + 1) / 2))
    have hp : p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter
        (fun p => (∃ a : ℕ, a * (a + 1) / 2 = p.1) ∧ (∃ b : ℕ, 3 * (b * (b + 1) / 2) = p.2)) := by
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, p]
      exact ⟨by omega, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    refine ⟨p, hp, ?_⟩
    have hmem := (Finset.mem_filter.mp hp).2
    have ha' : hmem.1.choose * (hmem.1.choose + 1) / 2 = a * (a + 1) / 2 := hmem.1.choose_spec
    have hb' : 3 * (hmem.2.choose * (hmem.2.choose + 1) / 2) = 3 * (b * (b + 1) / 2) :=
      hmem.2.choose_spec
    have haeq : hmem.1.choose = a := htri_inj _ _ ha'
    have hbeq : hmem.2.choose = b := htri_inj _ _ (by omega)
    ext <;> simp [ha, hb, haeq, hbeq]
  · intro _ _; rfl

private lemma ψ1_mul_ψ3_part1 (n : ℕ) :
    ∑ _p ∈ (S_set n).filter (fun p => p.1 = p.2), (1 : ZMod 2) = coeff n (ψ 4) := by
  rw [ψ, coeff_mk]
  by_cases h : ∃ k : ℕ, 4 * (k * (k + 1) / 2) = n
  · rw [if_pos h]
    rcases h with ⟨k, hk⟩
    have hsing : (S_set n).filter (fun p => p.1 = p.2) = {(2 * k + 1, 2 * k + 1)} := by
      ext ⟨x, y⟩
      simp only [S_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, ⟨a, rfl⟩, ⟨b, rfl⟩, hsq⟩, hxy⟩
        have ht := htri_eq k
        have hta := htri_eq a
        have h1 : (2 * a + 1) ^ 2 = (2 * k + 1) ^ 2 := by nlinarith only [hsq, hxy, hk, ht, hta]
        have h2 : a = k := by nlinarith only [h1]
        omega
      · rintro ⟨rfl, rfl⟩
        have ht := htri_eq k
        have hsq : (2 * k + 1) ^ 2 + 3 * (2 * k + 1) ^ 2 = 8 * n + 4 := by
          nlinarith only [ht, hk]
        exact ⟨⟨⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩, ⟨k, rfl⟩, ⟨k, rfl⟩, hsq⟩, rfl⟩
    rw [hsing, Finset.sum_singleton]
  · rw [if_neg h]
    have hemp : (S_set n).filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨x, y⟩
      simp only [S_set, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, ⟨a, rfl⟩, _, hsq⟩ hxy
      apply h
      have ht := htri_eq a
      exact ⟨a, by nlinarith only [hsq, hxy, ht]⟩
    rw [hemp, Finset.sum_empty]

private lemma ψ1_mul_ψ3_part2 (n : ℕ) :
    ∑ _p ∈ (S_set n).filter (fun p => p.1 = 3 * p.2), (1 : ZMod 2) = coeff n (X * ψ 12) := by
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul]
    have hemp : (S_set 0).filter (fun p => p.1 = 3 * p.2) = ∅ := by
      ext ⟨x, y⟩
      simp only [S_set, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, _, ⟨b, rfl⟩, hsq⟩ hxy
      nlinarith only [hsq, hxy]
    rw [hemp, Finset.sum_empty]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, ψ, coeff_mk]
    by_cases h : ∃ k : ℕ, 12 * (k * (k + 1) / 2) = m
    · rw [if_pos h]
      rcases h with ⟨k, hk⟩
      have hsing : (S_set (m + 1)).filter (fun p => p.1 = 3 * p.2) =
          {(3 * (2 * k + 1), 2 * k + 1)} := by
        ext ⟨x, y⟩
        simp only [S_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, ⟨b, rfl⟩, hsq⟩, hxy⟩
          have ht := htri_eq k
          have htb := htri_eq b
          have h1 : (2 * b + 1) ^ 2 = (2 * k + 1) ^ 2 := by nlinarith only [hsq, hxy, hk, ht, htb]
          have h2 : b = k := by nlinarith only [h1]
          omega
        · rintro ⟨rfl, rfl⟩
          have ht := htri_eq k
          have hsq : (3 * (2 * k + 1)) ^ 2 + 3 * (2 * k + 1) ^ 2 = 8 * (m + 1) + 4 := by
            nlinarith only [ht, hk]
          exact ⟨⟨⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩,
            ⟨3 * k + 1, by omega⟩, ⟨k, rfl⟩, hsq⟩, rfl⟩
      rw [hsing, Finset.sum_singleton]
    · rw [if_neg h]
      have hemp : (S_set (m + 1)).filter (fun p => p.1 = 3 * p.2) = ∅ := by
        ext ⟨x, y⟩
        simp only [S_set, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, _, ⟨b, rfl⟩, hsq⟩ hxy
        apply h
        have ht := htri_eq b
        exact ⟨b, by nlinarith only [hsq, hxy, ht]⟩
      rw [hemp, Finset.sum_empty]

private lemma ψ1_mul_ψ3 : ψ 1 * ψ 3 = ψ 4 + X * ψ 12 := by
  ext n
  rw [PowerSeries.coeff_mul, map_add, ψ1_mul_ψ3_lhs n]
  have hinv := sum_zmod2_involution (S_set n) (fun _ => (1 : ZMod 2)) step2Inv
    (fun p hp => by
      simp only [S_set, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      have hm := step2Inv_mem n p hp.2.1 hp.2.2.1 hp.2.2.2
      exact ⟨⟨by nlinarith only [hm.2.2], by nlinarith only [hm.2.2]⟩, hm⟩)
    (fun p hp => by
      simp only [S_set, Finset.mem_filter] at hp
      exact step2Inv_invol p hp.2.1 hp.2.2.1)
    (fun _ _ => rfl)
  rw [hinv]
  have hSfix : (S_set n).filter (fun p => step2Inv p = p) =
      (S_set n).filter (fun p => p.1 = p.2) ∪ (S_set n).filter (fun p => p.1 = 3 * p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hfix⟩
      have hmem := (Finset.mem_filter.mp hp).2
      rcases (step2Inv_fixed_iff p hmem.1 hmem.2.1).mp hfix with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · have hmem := (Finset.mem_filter.mp hp).2
        exact ⟨hp, (step2Inv_fixed_iff p hmem.1 hmem.2.1).mpr (Or.inl h)⟩
      · have hmem := (Finset.mem_filter.mp hp).2
        exact ⟨hp, (step2Inv_fixed_iff p hmem.1 hmem.2.1).mpr (Or.inr h)⟩
  have hdisj : Disjoint ((S_set n).filter (fun p => p.1 = p.2))
      ((S_set n).filter (fun p => p.1 = 3 * p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_set, Finset.mem_filter] at h1 h2
    rcases h1.1.2.1 with ⟨a, ha⟩
    omega
  rw [hSfix, Finset.sum_union hdisj, ψ1_mul_ψ3_part1 n, ψ1_mul_ψ3_part2 n]

private lemma key_identity : E 1 ^ 3 * E 3 ^ 3 = E 1 ^ 12 + X * E 3 ^ 12 := by
  have h1 : E 1 ^ 3 = ψ 1 := E_cubed_eq_ψ 1 (by decide)
  have h3 : E 3 ^ 3 = ψ 3 := E_cubed_eq_ψ 3 (by decide)
  have h4 : E 1 ^ 12 = ψ 4 := by
    have : E 1 ^ 12 = E 4 ^ 3 := by
      have e2 : E 1 ^ 2 = E 2 := E_sq 1 (by decide)
      have e4 : E 2 ^ 2 = E 4 := E_sq 2 (by decide)
      calc E 1 ^ 12 = ((E 1 ^ 2) ^ 2) ^ 3 := by ring
        _ = E 4 ^ 3 := by rw [e2, e4]
    rw [this, E_cubed_eq_ψ 4 (by decide)]
  have h12 : E 3 ^ 12 = ψ 12 := by
    have : E 3 ^ 12 = E 12 ^ 3 := by
      have e6 : E 3 ^ 2 = E 6 := E_sq 3 (by decide)
      have e12 : E 6 ^ 2 = E 12 := E_sq 6 (by decide)
      calc E 3 ^ 12 = ((E 3 ^ 2) ^ 2) ^ 3 := by ring
        _ = E 12 ^ 3 := by rw [e6, e12]
    rw [this, E_cubed_eq_ψ 12 (by decide)]
  rw [h1, h3, h4, h12]
  exact ψ1_mul_ψ3

-- ============================================================
-- Step 3: 2-dissection step and three applications
-- ============================================================

private lemma step_oddPart (k : ℕ) (F : PS) (hF : F * E 1 ^ 3 = E 3 ^ (2 * k + 1)) :
    oddPart F * E 1 ^ 3 = E 3 ^ (k + 5) := by
  set F0 := evenPart F
  set F1 := oddPart F
  have hdecomp : F = F0 ^ 2 + X * F1 ^ 2 := eq_even_add_X_odd F
  have hmul : F * (E 1 ^ 3 * E 3 ^ 3) = E 3 ^ (2 * k + 4) := by
    calc F * (E 1 ^ 3 * E 3 ^ 3) = (F * E 1 ^ 3) * E 3 ^ 3 := by ring
      _ = E 3 ^ (2 * k + 1) * E 3 ^ 3 := by rw [hF]
      _ = E 3 ^ (2 * k + 4) := by ring
  rw [key_identity, hdecomp] at hmul
  have hlhs : (F0 ^ 2 + X * F1 ^ 2) * (E 1 ^ 12 + X * E 3 ^ 12) =
      (F0 * E 1 ^ 6 + X * F1 * E 3 ^ 6) ^ 2 + X * (F1 * E 1 ^ 6 + F0 * E 3 ^ 6) ^ 2 := by
    have h2 := two_eq_zero_PS
    linear_combination
      -(F0 * E 1 ^ 6 * X * F1 * E 3 ^ 6 + X * F1 * E 1 ^ 6 * F0 * E 3 ^ 6) * h2
  have hrhs : E 3 ^ (2 * k + 4) = (E 3 ^ (k + 2)) ^ 2 + X * (0 : PS) ^ 2 := by
    ring
  rw [hlhs, hrhs] at hmul
  obtain ⟨heven, hodd⟩ := even_odd_unique hmul
  have hF0 : F0 * E 3 ^ 6 = F1 * E 1 ^ 6 := by
    have h := add_self_PS (F1 * E 1 ^ 6)
    linear_combination hodd - h
  have hfinal : F1 * (E 1 ^ 3 * E 3 ^ 3) = E 3 ^ (k + 5) * E 3 ^ 3 := by
    rw [key_identity]
    calc F1 * (E 1 ^ 12 + X * E 3 ^ 12)
        = (F1 * E 1 ^ 6) * E 1 ^ 6 + X * F1 * E 3 ^ 12 := by ring
      _ = (F0 * E 3 ^ 6) * E 1 ^ 6 + X * F1 * E 3 ^ 12 := by rw [hF0]
      _ = (F0 * E 1 ^ 6 + X * F1 * E 3 ^ 6) * E 3 ^ 6 := by ring
      _ = E 3 ^ (k + 2) * E 3 ^ 6 := by rw [heven]
      _ = E 3 ^ (k + 5) * E 3 ^ 3 := by ring
  have hunit : IsUnit (E 3 ^ 3) := (isUnit_E 3 (by decide)).pow 3
  have hcancel : F1 * E 1 ^ 3 * E 3 ^ 3 = E 3 ^ (k + 5) * E 3 ^ 3 := by
    rw [mul_assoc, hfinal]
  exact hunit.mul_right_cancel hcancel

private lemma oddPart_three (F : PS) :
    oddPart (oddPart (oddPart F)) = PowerSeries.mk (fun n => coeff (8 * n + 7) F) := by
  ext n
  simp only [oddPart, coeff_mk]
  rw [show 2 * (2 * (2 * n + 1) + 1) + 1 = 8 * n + 7 by omega]

theorem main_proof :
    ∀ F : PS, F * E 1 ^ 3 = E 3 →
      PowerSeries.mk (fun n => coeff (8 * n + 7) F) * E 1 ^ 3 = E 3 ^ 8 := by
  intro F hF
  have h1 : oddPart F * E 1 ^ 3 = E 3 ^ 5 :=
    step_oddPart 0 F (by simpa using hF)
  have h2 : oddPart (oddPart F) * E 1 ^ 3 = E 3 ^ 7 :=
    step_oddPart 2 (oddPart F) (by simpa using h1)
  have h3 : oddPart (oddPart (oddPart F)) * E 1 ^ 3 = E 3 ^ 8 :=
    step_oddPart 3 (oddPart (oddPart F)) (by simpa using h2)
  rw [oddPart_three] at h3
  exact h3

end OMA_2004_06204_H2

theorem OMA.solution : OMA.R_arxiv_2004_06204_R1.H2 :=
  OMA_2004_06204_H2.main_proof

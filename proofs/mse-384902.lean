import OMAStatements.S_mse_384902
import Mathlib

-- Problem: Classification of local Artin (commutative) rings which are finite over an algebraically closed field
-- Upstream: statements/mse-384902.lean (declaration OMA.S_mse_384902.main)
-- Credit: @woeowiegj (Brian Philippe M. Saturnino)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea. Take A = k[x,y]/(x,y)^3 (dimension 6), written explicitly as `A3 k`. For a set S of
-- exponents with monoid closure M and t^N in R = k[t^s : s in S], the quotient R/(t^N) has the
-- basis of monomials t^w, w in W = {w in M : not (N <= w and w - N in M)}; distinct elements of W
-- have distinct residues mod N, every residue of M is the residue of an element of W, and
-- t^u * t^v = t^(u+v) (zero when u+v is not in W). If A were isomorphic to R/(t^N), then
-- |W| = 6, two "generators" a, b and the three products 2a, a+b, 2b would fill W, so
-- {0, a, b, 2a, a+b, 2b} would be six distinct residues mod N closed under addition. Translation
-- by a permutes this set, so 6a = 6b = 0; at most three residues are killed by 3 and at most two
-- by 2, which forces 2a + 2b = 0, then 3a = 3b = 0, then a + b = 0: a contradiction.

open Polynomial
open OMA.S_mse_384902 (monomialSubalgebra)

namespace MSE384902


variable {k : Type} [Field k] (S : Set ℕ)

/-- Polynomials supported on a submonoid of `ℕ` form a subalgebra. -/
noncomputable def supp (M : AddSubmonoid ℕ) : Subalgebra k k[X] where
  carrier := {p | ∀ n ∈ p.support, n ∈ M}
  mul_mem' := by
    intro p q hp hq n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hn
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha : p.coeff a ≠ 0 := left_ne_zero_of_mul hne
    have hb : q.coeff b ≠ 0 := right_ne_zero_of_mul hne
    rw [← hab]
    exact M.add_mem (hp a (Polynomial.mem_support_iff.mpr ha)) (hq b (Polynomial.mem_support_iff.mpr hb))
  add_mem' := by
    intro p q hp hq n hn
    have h := Polynomial.support_add hn
    rcases Finset.mem_union.mp h with h | h
    · exact hp n h
    · exact hq n h
  algebraMap_mem' := by
    intro r n hn
    rw [Polynomial.algebraMap_eq, Polynomial.mem_support_iff, Polynomial.coeff_C] at hn
    have h : n = 0 := by
      by_contra h
      exact hn (if_neg h)
    rw [h]
    exact M.zero_mem

theorem mem_supp {M : AddSubmonoid ℕ} {p : k[X]} :
    p ∈ supp (k := k) M ↔ ∀ n ∈ p.support, n ∈ M := Iff.rfl

theorem X_pow_mem_of_mem {n : ℕ} (hn : n ∈ AddSubmonoid.closure S) :
    (X : k[X]) ^ n ∈ monomialSubalgebra k S := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | zero => simp [(monomialSubalgebra k S).one_mem]
  | add x y _ _ hx hy => simpa [pow_add] using (monomialSubalgebra k S).mul_mem hx hy

theorem monomialSubalgebra_eq :
    monomialSubalgebra k S = supp (k := k) (AddSubmonoid.closure S) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨s, hs, rfl⟩
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hn
    have h : n = s := by
      by_contra h
      exact hn (if_neg h)
    rw [h]
    exact AddSubmonoid.subset_closure hs
  · intro p hp
    rw [p.as_sum_support]
    refine Subalgebra.sum_mem _ (fun n hn => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (X_pow_mem_of_mem S (hp n hn))

theorem mem_monomialSubalgebra {p : k[X]} :
    p ∈ monomialSubalgebra k S ↔ ∀ n ∈ p.support, n ∈ AddSubmonoid.closure S := by
  rw [monomialSubalgebra_eq]; exact Iff.rfl

theorem mem_span_XN_iff {N : ℕ} (h : (X : k[X]) ^ N ∈ monomialSubalgebra k S)
    (r : monomialSubalgebra k S) :
    r ∈ Ideal.span {(⟨(X : k[X]) ^ N, h⟩ : monomialSubalgebra k S)} ↔
      ∀ n ∈ (r : k[X]).support, N ≤ n ∧ n - N ∈ AddSubmonoid.closure S := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩ n hn
    have hn' : ((X : k[X]) ^ N * (q : k[X])).coeff n ≠ 0 := by
      simpa [Polynomial.mem_support_iff] using hn
    rw [Polynomial.coeff_X_pow_mul'] at hn'
    split_ifs at hn' with hle
    · exact ⟨hle, (mem_monomialSubalgebra S).mp q.2 _ (Polynomial.mem_support_iff.mpr hn')⟩
    · exact absurd rfl hn'
  · intro H
    have hdvd : (X : k[X]) ^ N ∣ (r : k[X]) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      by_contra hne
      have := (H d (Polynomial.mem_support_iff.mpr hne)).1
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hqmem : q ∈ monomialSubalgebra k S := by
      rw [mem_monomialSubalgebra]
      intro m hm
      have hc : (r : k[X]).coeff (m + N) ≠ 0 := by
        rw [hq, Polynomial.coeff_X_pow_mul]
        exact Polynomial.mem_support_iff.mp hm
      have := (H (m + N) (Polynomial.mem_support_iff.mpr hc)).2
      simpa using this
    refine ⟨⟨q, hqmem⟩, ?_⟩
    apply Subtype.ext
    simp [hq]

section Quot

variable {N : ℕ} (h : (X : k[X]) ^ N ∈ monomialSubalgebra k S)

/-- The ideal `(t^N)` of `k[t^s : s ∈ S]`. -/
noncomputable abbrev IdN : Ideal (monomialSubalgebra k S) :=
  Ideal.span {(⟨(X : k[X]) ^ N, h⟩ : monomialSubalgebra k S)}

open Classical in
/-- `t^n` as an element of `k[t^s : s ∈ S]` when `n` is in the generated monoid, else `0`. -/
noncomputable def mono (n : ℕ) : monomialSubalgebra k S :=
  if hn : n ∈ AddSubmonoid.closure S then ⟨X ^ n, X_pow_mem_of_mem S hn⟩ else 0

theorem coe_mono {n : ℕ} (hn : n ∈ AddSubmonoid.closure S) :
    ((mono (k := k) S n : monomialSubalgebra k S) : k[X]) = X ^ n := by
  simp [mono, dif_pos hn]

/-- The image of `t^n` in `k[t^s : s ∈ S] / (t^N)`. -/
noncomputable def bvec (n : ℕ) : monomialSubalgebra k S ⧸ IdN S h :=
  Ideal.Quotient.mk _ (mono S n)

/-- The exponents of the monomial basis of the quotient. -/
def Wset (S : Set ℕ) (N : ℕ) : Set ℕ :=
  {w | w ∈ AddSubmonoid.closure S ∧ ¬ (N ≤ w ∧ w - N ∈ AddSubmonoid.closure S)}

theorem bvec_eq_zero {n : ℕ} (hn : n ∈ AddSubmonoid.closure S) (hW : n ∉ Wset S N) :
    bvec S h n = 0 := by
  unfold bvec
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_XN_iff]
  intro m hm
  rw [coe_mono S hn, Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hm
  have hmn : m = n := by
    by_contra hne
    exact hm (if_neg hne)
  subst hmn
  by_contra hc
  exact hW ⟨hn, hc⟩

theorem bvec_mul {m n : ℕ} (hm : m ∈ AddSubmonoid.closure S) (hn : n ∈ AddSubmonoid.closure S) :
    bvec S h m * bvec S h n = bvec S h (m + n) := by
  unfold bvec
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_mono S hm, coe_mono S hn,
    coe_mono S (AddSubmonoid.add_mem _ hm hn), pow_add]

theorem bvec_zero : bvec S h 0 = 1 := by
  unfold bvec
  rw [← map_one (Ideal.Quotient.mk (IdN S h))]
  congr 1
  apply Subtype.ext
  rw [coe_mono S (AddSubmonoid.zero_mem _)]
  simp

theorem bvec_span :
    Submodule.span k (bvec S h '' Wset S N) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hr : r = ∑ n ∈ (r : k[X]).support, (r : k[X]).coeff n • mono S n := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [(r : k[X]).as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Subalgebra.coe_smul, coe_mono S ((mem_monomialSubalgebra S).mp r.2 n hn),
      Polynomial.smul_eq_C_mul]
  rw [hr, map_sum]
  refine Submodule.sum_mem _ (fun n hn => ?_)
  have hnM := (mem_monomialSubalgebra S).mp r.2 n hn
  have e : (Ideal.Quotient.mk (IdN S h)) ((r : k[X]).coeff n • mono S n) =
      (r : k[X]).coeff n • bvec S h n := by
    unfold bvec
    exact map_smul (Ideal.Quotient.mkₐ k (IdN S h)) _ _
  rw [e]
  refine Submodule.smul_mem _ _ ?_
  by_cases hW : n ∈ Wset S N
  · exact Submodule.subset_span ⟨n, hW, rfl⟩
  · rw [bvec_eq_zero S h hnM hW]
    exact Submodule.zero_mem _

theorem bvec_linearIndependent :
    LinearIndependent k (fun w : Wset S N => bvec S h (w : ℕ)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  -- the polynomial with these coefficients lies in the ideal
  set P : monomialSubalgebra k S := ∑ j ∈ s, g j • mono S (j : ℕ) with hP
  have hmk : Ideal.Quotient.mk (IdN S h) P = 0 := by
    rw [hP, map_sum, ← hg]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold bvec
    exact map_smul (Ideal.Quotient.mkₐ k (IdN S h)) _ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_XN_iff] at hmk
  have hcoeff : (P : k[X]).coeff (i : ℕ) = g i := by
    rw [hP, AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · rw [Subalgebra.coe_smul, coe_mono S i.2.1, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
        if_pos rfl, smul_eq_mul, mul_one]
    · intro j _ hji
      rw [Subalgebra.coe_smul, coe_mono S j.2.1, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
        if_neg (fun e => hji (Subtype.ext e.symm)), smul_zero]
    · intro hi'
      exact absurd hi hi'
  by_contra hne
  have hmem : (i : ℕ) ∈ (P : k[X]).support := by
    rw [Polynomial.mem_support_iff, hcoeff]
    exact hne
  exact i.2.2 (hmk _ hmem)

end Quot

section Residues

theorem N_mem {N : ℕ} (h : (X : k[X]) ^ N ∈ monomialSubalgebra k S) :
    N ∈ AddSubmonoid.closure S := by
  have hX : (X : k[X]) ^ N ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply (mem_monomialSubalgebra S).mp h
  rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow, if_pos rfl]
  exact one_ne_zero

/-- Elements of `Wset` with the same residue mod `N` are equal. -/
theorem Wset_inj {N : ℕ} (hN : N ∈ AddSubmonoid.closure S) {w w' : ℕ}
    (hw : w ∈ Wset S N) (hw' : w' ∈ Wset S N) (hmod : w % N = w' % N) : w = w' := by
  -- the larger one is the smaller one plus a positive multiple of N
  have key : ∀ a b : ℕ, a ∈ Wset S N → b ∈ Wset S N → a % N = b % N → a < b → False := by
    intro a b ha hb hab hlt
    have hdiv : N ∣ b - a := (Nat.modEq_iff_dvd' hlt.le).mp hab
    obtain ⟨j, hj⟩ := hdiv
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; omega
      · exact h0
    have hNle : N ≤ b := by
      have : N * 1 ≤ N * j := Nat.mul_le_mul_left N hj1
      omega
    apply hb.2
    refine ⟨hNle, ?_⟩
    have e : b - N = a + N * (j - 1) := by
      have : N * j = N * (j - 1) + N := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [e]
    have hmul : N * (j - 1) ∈ AddSubmonoid.closure S := by
      have := AddSubmonoid.nsmul_mem _ hN (j - 1)
      rwa [smul_eq_mul, mul_comm] at this
    exact AddSubmonoid.add_mem _ ha.1 hmul
  rcases lt_trichotomy w w' with hlt | heq | hgt
  · exact (key w w' hw hw' hmod hlt).elim
  · exact heq
  · exact (key w' w hw' hw hmod.symm hgt).elim

/-- Every element of the generated monoid has the residue of some element of `Wset`. -/
theorem exists_Wset {N : ℕ} (hNpos : 0 < N) :
    ∀ m : ℕ, m ∈ AddSubmonoid.closure S → ∃ w ∈ Wset S N, w % N = m % N := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hW : m ∈ Wset S N
    · exact ⟨m, hW, rfl⟩
    · have hc : N ≤ m ∧ m - N ∈ AddSubmonoid.closure S := by
        by_contra hc; exact hW ⟨hm, hc⟩
      obtain ⟨w, hw, hwm⟩ := ih (m - N) (by omega) hc.2
      refine ⟨w, hw, ?_⟩
      rw [hwm]
      conv_rhs => rw [show m = m - N + N by omega]
      simp

end Residues

end MSE384902

namespace MSE384902

/-- In `ZMod N`, `d • z = 0` forces `d * z.val` to be one of `0, N, ..., (d-1) N`. -/
theorem val_mul_eq {N : ℕ} [NeZero N] (d : ℕ) (hd : 0 < d) (z : ZMod N) (hz : d • z = 0) :
    ∃ q < d, d * z.val = N * q := by
  have hz' : ((d * z.val : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hz
  rw [ZMod.natCast_eq_zero_iff] at hz'
  obtain ⟨q, hq⟩ := hz'
  refine ⟨q, ?_, hq⟩
  have hlt : d * z.val < d * N := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hd
  rw [hq, mul_comm d N] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem no_three_two_torsion {N : ℕ} [NeZero N] (z₁ z₂ z₃ : ZMod N)
    (h₁ : 2 • z₁ = 0) (h₂ : 2 • z₂ = 0) (h₃ : 2 • z₃ = 0)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) : False := by
  obtain ⟨q₁, hq₁, e₁⟩ := val_mul_eq 2 (by norm_num) z₁ h₁
  obtain ⟨q₂, hq₂, e₂⟩ := val_mul_eq 2 (by norm_num) z₂ h₂
  obtain ⟨q₃, hq₃, e₃⟩ := val_mul_eq 2 (by norm_num) z₃ h₃
  have v12 : z₁.val ≠ z₂.val := fun e => h12 (ZMod.val_injective N e)
  have v13 : z₁.val ≠ z₃.val := fun e => h13 (ZMod.val_injective N e)
  have v23 : z₂.val ≠ z₃.val := fun e => h23 (ZMod.val_injective N e)
  interval_cases q₁ <;> interval_cases q₂ <;> interval_cases q₃ <;> omega

theorem no_four_three_torsion {N : ℕ} [NeZero N] (z₁ z₂ z₃ z₄ : ZMod N)
    (h₁ : 3 • z₁ = 0) (h₂ : 3 • z₂ = 0) (h₃ : 3 • z₃ = 0) (h₄ : 3 • z₄ = 0)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h14 : z₁ ≠ z₄) (h23 : z₂ ≠ z₃) (h24 : z₂ ≠ z₄)
    (h34 : z₃ ≠ z₄) : False := by
  obtain ⟨q₁, hq₁, e₁⟩ := val_mul_eq 3 (by norm_num) z₁ h₁
  obtain ⟨q₂, hq₂, e₂⟩ := val_mul_eq 3 (by norm_num) z₂ h₂
  obtain ⟨q₃, hq₃, e₃⟩ := val_mul_eq 3 (by norm_num) z₃ h₃
  obtain ⟨q₄, hq₄, e₄⟩ := val_mul_eq 3 (by norm_num) z₄ h₄
  have v12 : z₁.val ≠ z₂.val := fun e => h12 (ZMod.val_injective N e)
  have v13 : z₁.val ≠ z₃.val := fun e => h13 (ZMod.val_injective N e)
  have v14 : z₁.val ≠ z₄.val := fun e => h14 (ZMod.val_injective N e)
  have v23 : z₂.val ≠ z₃.val := fun e => h23 (ZMod.val_injective N e)
  have v24 : z₂.val ≠ z₄.val := fun e => h24 (ZMod.val_injective N e)
  have v34 : z₃.val ≠ z₄.val := fun e => h34 (ZMod.val_injective N e)
  interval_cases q₁ <;> interval_cases q₂ <;> interval_cases q₃ <;> interval_cases q₄ <;> omega

/-- If a finite set `T` of an additive group is closed under addition and contains `a`, then
`card T • a = 0` (translation by `a` permutes `T`). -/
theorem card_nsmul_eq_zero {G : Type} [AddCommGroup G] [DecidableEq G] (T : Finset G)
    (hclos : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) {a : G} (ha : a ∈ T) : T.card • a = 0 := by
  have himg : T.image (· + a) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      exact hclos t ht a ha
    · rw [Finset.card_image_of_injective _ (add_left_injective a)]
  have hsum : ∑ t ∈ T, t = ∑ t ∈ T, (t + a) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun x _ y _ h => add_left_injective a h)]
  rw [Finset.sum_add_distrib, Finset.sum_const] at hsum
  exact (add_eq_left.mp hsum.symm)

/-- The endgame: `0, a, b, 2a, a+b, 2b` cannot be six distinct elements of `ZMod N` forming a set
closed under addition. -/
theorem no_six {N : ℕ} [NeZero N] (a b : ZMod N)
    (hclos : ∀ x ∈ ({0, a, b, 2 • a, a + b, 2 • b} : Finset (ZMod N)),
      ∀ y ∈ ({0, a, b, 2 • a, a + b, 2 • b} : Finset (ZMod N)),
      x + y ∈ ({0, a, b, 2 • a, a + b, 2 • b} : Finset (ZMod N)))
    (h1 : (0 : ZMod N) ≠ a) (h2 : (0 : ZMod N) ≠ b) (h3 : (0 : ZMod N) ≠ 2 • a)
    (h4 : (0 : ZMod N) ≠ a + b) (h5 : (0 : ZMod N) ≠ 2 • b) (h6 : a ≠ b) (h7 : a ≠ 2 • a)
    (h8 : a ≠ a + b) (h9 : a ≠ 2 • b) (h10 : b ≠ 2 • a) (h11 : b ≠ a + b) (h12 : b ≠ 2 • b)
    (h13 : 2 • a ≠ a + b) (h14 : 2 • a ≠ 2 • b) (h15 : a + b ≠ 2 • b) : False := by
  set T : Finset (ZMod N) := {0, a, b, 2 • a, a + b, 2 • b} with hT
  have hcard : T.card = 6 := by
    rw [hT, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h15
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h13, h14⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h10, h11, h12⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h6, h7, h8, h9⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2, h3, h4, h5⟩
  have ha6 : 6 • a = 0 := by
    have := card_nsmul_eq_zero T hclos (a := a) (by simp [hT])
    rwa [hcard] at this
  have hb6 : 6 • b = 0 := by
    have := card_nsmul_eq_zero T hclos (a := b) (by simp [hT])
    rwa [hcard] at this
  -- step 1: 2a + 2b = 0
  have hsum : 2 • a + 2 • b = 0 := by
    have hmem : 2 • a + 2 • b ∈ T := by
      have := hclos (a + b) (by simp [hT]) (a + b) (by simp [hT])
      convert this using 1
      abel
    by_contra hne
    apply no_four_three_torsion (0 : ZMod N) (2 • a) (2 • b) (2 • a + 2 • b)
    · simp
    · rw [smul_smul]; simpa using ha6
    · rw [smul_smul]; simpa using hb6
    · rw [smul_add, smul_smul, smul_smul]; simp [ha6, hb6]
    · exact h3
    · exact h5
    · exact fun e => hne e.symm
    · exact h14
    · intro e; apply h5; rw [← add_eq_left.mp e.symm]
    · intro e; apply h3; rw [← add_eq_right.mp e.symm]
  -- step 2: 3a = 0 and 3b = 0, using 2-torsion
  have hab2 : 2 • (a + b) = 0 := by rw [smul_add]; exact hsum
  have h3a : 3 • a = 0 := by
    have hmem : 3 • a ∈ T := by
      have := hclos a (by simp [hT]) (2 • a) (by simp [hT])
      convert this using 1
      abel
    by_contra hne
    have h2t : 2 • (3 • a) = 0 := by rw [smul_smul]; simpa using ha6
    have hne2 : 3 • a ≠ a + b := by
      intro e
      apply h10
      have : b = 3 • a - a := by rw [e]; abel
      rw [this]; abel
    exact no_three_two_torsion (0 : ZMod N) (a + b) (3 • a) (by simp) hab2 h2t h4
      (fun e => hne e.symm) (fun e => hne2 e.symm)
  have h3b : 3 • b = 0 := by
    have hmem : 3 • b ∈ T := by
      have := hclos b (by simp [hT]) (2 • b) (by simp [hT])
      convert this using 1
      abel
    by_contra hne
    have h2t : 2 • (3 • b) = 0 := by rw [smul_smul]; simpa using hb6
    have hne2 : 3 • b ≠ a + b := by
      intro e
      apply h9
      have : a = 3 • b - b := by rw [e]; abel
      rw [this]; abel
    exact no_three_two_torsion (0 : ZMod N) (a + b) (3 • b) (by simp) hab2 h2t h4
      (fun e => hne e.symm) (fun e => hne2 e.symm)
  -- step 3: a + b is killed by 2 and by 3
  apply h4
  have : a + b = 3 • (a + b) - 2 • (a + b) := by abel
  rw [this, smul_add, h3a, h3b, hab2]
  simp

end MSE384902

namespace MSE384902

/-- `k[x,y]/(x,y)^3`, written in the basis `1, x, y, x^2, xy, y^2`. -/
structure A3 (k : Type) where
  c : k
  x : k
  y : k
  xx : k
  xy : k
  yy : k

theorem A3.ext6 {k : Type} {a b : A3 k} (h1 : a.c = b.c) (h2 : a.x = b.x) (h3 : a.y = b.y)
    (h4 : a.xx = b.xx) (h5 : a.xy = b.xy) (h6 : a.yy = b.yy) : a = b := by
  cases a
  cases b
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

namespace A3

variable {k : Type} [Field k]

instance : Zero (A3 k) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One (A3 k) := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩
instance : Add (A3 k) := ⟨fun a b => ⟨a.c + b.c, a.x + b.x, a.y + b.y, a.xx + b.xx, a.xy + b.xy, a.yy + b.yy⟩⟩
instance : Neg (A3 k) := ⟨fun a => ⟨-a.c, -a.x, -a.y, -a.xx, -a.xy, -a.yy⟩⟩
instance : Sub (A3 k) := ⟨fun a b => ⟨a.c - b.c, a.x - b.x, a.y - b.y, a.xx - b.xx, a.xy - b.xy, a.yy - b.yy⟩⟩
instance : Mul (A3 k) := ⟨fun a b => ⟨a.c * b.c, a.c * b.x + a.x * b.c, a.c * b.y + a.y * b.c,
  a.c * b.xx + a.xx * b.c + a.x * b.x, a.c * b.xy + a.xy * b.c + a.x * b.y + a.y * b.x,
  a.c * b.yy + a.yy * b.c + a.y * b.y⟩⟩
instance : NatCast (A3 k) := ⟨fun n => ⟨n, 0, 0, 0, 0, 0⟩⟩
instance : IntCast (A3 k) := ⟨fun n => ⟨n, 0, 0, 0, 0, 0⟩⟩
instance : SMul ℕ (A3 k) := ⟨fun n a => ⟨n * a.c, n * a.x, n * a.y, n * a.xx, n * a.xy, n * a.yy⟩⟩
instance : SMul ℤ (A3 k) := ⟨fun n a => ⟨n * a.c, n * a.x, n * a.y, n * a.xx, n * a.xy, n * a.yy⟩⟩

variable (a b : A3 k) (n : ℕ) (z : ℤ)

@[simp] theorem zero_c : (0 : A3 k).c = 0 := rfl
@[simp] theorem one_c : (1 : A3 k).c = 1 := rfl
@[simp] theorem add_c : (a + b).c = a.c + b.c := rfl
@[simp] theorem neg_c : (-a).c = -a.c := rfl
@[simp] theorem sub_c : (a - b).c = a.c - b.c := rfl
@[simp] theorem mul_c : (a * b).c = a.c * b.c := rfl
@[simp] theorem natCast_c : (n : A3 k).c = (n : k) := rfl
@[simp] theorem intCast_c : (z : A3 k).c = (z : k) := rfl
@[simp] theorem nsmul_c : (n • a).c = (n : k) * a.c := rfl
@[simp] theorem zsmul_c : (z • a).c = (z : k) * a.c := rfl
@[simp] theorem zero_x : (0 : A3 k).x = 0 := rfl
@[simp] theorem one_x : (1 : A3 k).x = 0 := rfl
@[simp] theorem add_x : (a + b).x = a.x + b.x := rfl
@[simp] theorem neg_x : (-a).x = -a.x := rfl
@[simp] theorem sub_x : (a - b).x = a.x - b.x := rfl
@[simp] theorem mul_x : (a * b).x = a.c * b.x + a.x * b.c := rfl
@[simp] theorem natCast_x : (n : A3 k).x = 0 := rfl
@[simp] theorem intCast_x : (z : A3 k).x = 0 := rfl
@[simp] theorem nsmul_x : (n • a).x = (n : k) * a.x := rfl
@[simp] theorem zsmul_x : (z • a).x = (z : k) * a.x := rfl
@[simp] theorem zero_y : (0 : A3 k).y = 0 := rfl
@[simp] theorem one_y : (1 : A3 k).y = 0 := rfl
@[simp] theorem add_y : (a + b).y = a.y + b.y := rfl
@[simp] theorem neg_y : (-a).y = -a.y := rfl
@[simp] theorem sub_y : (a - b).y = a.y - b.y := rfl
@[simp] theorem mul_y : (a * b).y = a.c * b.y + a.y * b.c := rfl
@[simp] theorem natCast_y : (n : A3 k).y = 0 := rfl
@[simp] theorem intCast_y : (z : A3 k).y = 0 := rfl
@[simp] theorem nsmul_y : (n • a).y = (n : k) * a.y := rfl
@[simp] theorem zsmul_y : (z • a).y = (z : k) * a.y := rfl
@[simp] theorem zero_xx : (0 : A3 k).xx = 0 := rfl
@[simp] theorem one_xx : (1 : A3 k).xx = 0 := rfl
@[simp] theorem add_xx : (a + b).xx = a.xx + b.xx := rfl
@[simp] theorem neg_xx : (-a).xx = -a.xx := rfl
@[simp] theorem sub_xx : (a - b).xx = a.xx - b.xx := rfl
@[simp] theorem mul_xx : (a * b).xx = a.c * b.xx + a.xx * b.c + a.x * b.x := rfl
@[simp] theorem natCast_xx : (n : A3 k).xx = 0 := rfl
@[simp] theorem intCast_xx : (z : A3 k).xx = 0 := rfl
@[simp] theorem nsmul_xx : (n • a).xx = (n : k) * a.xx := rfl
@[simp] theorem zsmul_xx : (z • a).xx = (z : k) * a.xx := rfl
@[simp] theorem zero_xy : (0 : A3 k).xy = 0 := rfl
@[simp] theorem one_xy : (1 : A3 k).xy = 0 := rfl
@[simp] theorem add_xy : (a + b).xy = a.xy + b.xy := rfl
@[simp] theorem neg_xy : (-a).xy = -a.xy := rfl
@[simp] theorem sub_xy : (a - b).xy = a.xy - b.xy := rfl
@[simp] theorem mul_xy : (a * b).xy = a.c * b.xy + a.xy * b.c + a.x * b.y + a.y * b.x := rfl
@[simp] theorem natCast_xy : (n : A3 k).xy = 0 := rfl
@[simp] theorem intCast_xy : (z : A3 k).xy = 0 := rfl
@[simp] theorem nsmul_xy : (n • a).xy = (n : k) * a.xy := rfl
@[simp] theorem zsmul_xy : (z • a).xy = (z : k) * a.xy := rfl
@[simp] theorem zero_yy : (0 : A3 k).yy = 0 := rfl
@[simp] theorem one_yy : (1 : A3 k).yy = 0 := rfl
@[simp] theorem add_yy : (a + b).yy = a.yy + b.yy := rfl
@[simp] theorem neg_yy : (-a).yy = -a.yy := rfl
@[simp] theorem sub_yy : (a - b).yy = a.yy - b.yy := rfl
@[simp] theorem mul_yy : (a * b).yy = a.c * b.yy + a.yy * b.c + a.y * b.y := rfl
@[simp] theorem natCast_yy : (n : A3 k).yy = 0 := rfl
@[simp] theorem intCast_yy : (z : A3 k).yy = 0 := rfl
@[simp] theorem nsmul_yy : (n • a).yy = (n : k) * a.yy := rfl
@[simp] theorem zsmul_yy : (z • a).yy = (z : k) * a.yy := rfl

instance : CommRing (A3 k) where
  add_assoc a b c := by apply A3.ext6 <;> simp [add_assoc]
  zero_add a := by apply A3.ext6 <;> simp
  add_zero a := by apply A3.ext6 <;> simp
  nsmul n a := n • a
  nsmul_zero a := by apply A3.ext6 <;> simp
  nsmul_succ n a := by apply A3.ext6 <;> simp <;> ring
  zsmul z a := z • a
  zsmul_zero' a := by apply A3.ext6 <;> simp
  zsmul_succ' n a := by apply A3.ext6 <;> simp <;> ring
  zsmul_neg' n a := by apply A3.ext6 <;> simp [Int.negSucc_eq] <;> ring
  neg_add_cancel a := by apply A3.ext6 <;> simp
  sub_eq_add_neg a b := by apply A3.ext6 <;> simp [sub_eq_add_neg]
  add_comm a b := by apply A3.ext6 <;> simp [add_comm]
  left_distrib a b c := by apply A3.ext6 <;> simp <;> ring
  right_distrib a b c := by apply A3.ext6 <;> simp <;> ring
  zero_mul a := by apply A3.ext6 <;> simp
  mul_zero a := by apply A3.ext6 <;> simp
  mul_assoc a b c := by apply A3.ext6 <;> simp <;> ring
  one_mul a := by apply A3.ext6 <;> simp
  mul_one a := by apply A3.ext6 <;> simp
  natCast_zero := by apply A3.ext6 <;> simp
  natCast_succ n := by apply A3.ext6 <;> simp
  intCast_ofNat n := by apply A3.ext6 <;> simp
  intCast_negSucc n := by apply A3.ext6 <;> simp [Int.negSucc_eq] <;> ring
  mul_comm a b := by apply A3.ext6 <;> simp <;> ring

/-- The scalars. -/
def ofk : k →+* A3 k where
  toFun r := ⟨r, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' r s := by apply A3.ext6 <;> simp
  map_zero' := rfl
  map_add' r s := by apply A3.ext6 <;> simp

instance : Algebra k (A3 k) := (ofk (k := k)).toAlgebra

@[simp] theorem smul_c (r : k) : (r • a).c = r * a.c := by
  rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, ofk]
@[simp] theorem smul_x (r : k) : (r • a).x = r * a.x := by
  rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, ofk]
@[simp] theorem smul_y (r : k) : (r • a).y = r * a.y := by
  rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, ofk]
@[simp] theorem smul_xx (r : k) : (r • a).xx = r * a.xx := by
  rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, ofk]
@[simp] theorem smul_xy (r : k) : (r • a).xy = r * a.xy := by
  rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, ofk]
@[simp] theorem smul_yy (r : k) : (r • a).yy = r * a.yy := by
  rw [Algebra.smul_def]; simp [RingHom.algebraMap_toAlgebra, ofk]

end A3

namespace A3

variable {k : Type} [Field k]

/-- Coordinates. -/
def coords : A3 k ≃ₗ[k] (Fin 6 → k) where
  toFun a := ![a.c, a.x, a.y, a.xx, a.xy, a.yy]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp
  left_inv a := by apply A3.ext6 <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

instance : Module.Finite k (A3 k) := Module.Finite.equiv coords.symm

theorem finrank_eq : Module.finrank k (A3 k) = 6 := by
  rw [coords.finrank_eq]; simp

instance : IsArtinianRing (A3 k) := IsArtinianRing.of_finite k (A3 k)

instance : Nontrivial (A3 k) :=
  ⟨⟨0, 1, fun h => by have := congrArg A3.c h; simp at this⟩⟩

theorem pow_c (a : A3 k) (n : ℕ) : (a ^ n).c = a.c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_c, ih, pow_succ]

theorem isUnit_of_c_ne_zero (a : A3 k) (h : a.c ≠ 0) : IsUnit a := by
  set u : A3 k := ⟨a.c⁻¹, -a.x / a.c ^ 2, -a.y / a.c ^ 2,
    a.x ^ 2 / a.c ^ 3 - a.xx / a.c ^ 2, 2 * a.x * a.y / a.c ^ 3 - a.xy / a.c ^ 2,
    a.y ^ 2 / a.c ^ 3 - a.yy / a.c ^ 2⟩ with hu
  have hmul : a * u = 1 := by
    apply A3.ext6 <;> simp [hu] <;> field_simp <;> ring
  exact ⟨⟨a, u, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

instance : IsLocalRing (A3 k) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : a.c = 0
  · right
    apply isUnit_of_c_ne_zero
    simp [h]
  · left
    exact isUnit_of_c_ne_zero a h

theorem isNilpotent_iff (a : A3 k) : IsNilpotent a ↔ a.c = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have : a.c ^ n = 0 := by rw [← pow_c, hn]; rfl
    exact IsNilpotent.eq_zero ⟨n, this⟩
  · intro h
    refine ⟨3, ?_⟩
    apply A3.ext6 <;> simp [pow_succ, h]

theorem triple_zero (a b c : A3 k) (ha : IsNilpotent a) (hb : IsNilpotent b)
    (hc : IsNilpotent c) : a * b * c = 0 := by
  rw [isNilpotent_iff] at ha hb hc
  apply A3.ext6 <;> simp [ha, hb, hc]

theorem exists_indep : ∃ x y : A3 k, IsNilpotent x ∧ IsNilpotent y ∧
    LinearIndependent k ![x * x, x * y, y * y] := by
  refine ⟨⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩, (isNilpotent_iff _).mpr rfl,
    (isNilpotent_iff _).mpr rfl, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h1 := congrArg A3.xx hg
  have h2 := congrArg A3.xy hg
  have h3 := congrArg A3.yy hg
  simp at h1 h2 h3
  intro i
  fin_cases i
  · simpa using h1
  · simpa using h2
  · simpa using h3

end A3

end MSE384902

namespace MSE384902

open Polynomial
open OMA.S_mse_384902 (monomialSubalgebra)

/-- Pure finite-set step: the shape of `G` and `Q`. -/
theorem shape (G Q : Finset ℕ) (hQ : 3 ≤ Q.card) (hGQ : G.card + Q.card = 5)
    (hsum : ∀ q ∈ Q, ∃ u ∈ G, ∃ v ∈ G, u + v = q) :
    ∃ a b, a ≠ b ∧ G = {a, b} ∧ Q = {2 * a, a + b, 2 * b} ∧
      ({2 * a, a + b, 2 * b} : Finset ℕ).card = 3 := by
  classical
  have hsub : Q ⊆ (G ×ˢ G).image (fun p => p.1 + p.2) := by
    intro q hq
    obtain ⟨u, hu, v, hv, rfl⟩ := hsum q hq
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  rcases Nat.lt_or_ge G.card 2 with hlt | hge
  · exfalso
    have hcard : ((G ×ˢ G).image (fun p => p.1 + p.2)).card ≤ 1 := by
      interval_cases hc : G.card
      · rw [Finset.card_eq_zero] at hc; subst hc; simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
        simp
    have := Finset.card_le_card hsub
    omega
  · have h2 : G.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have himg : (({a, b} : Finset ℕ) ×ˢ ({a, b} : Finset ℕ)).image (fun p => p.1 + p.2) ⊆
        {2 * a, a + b, 2 * b} := by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton] at hz
      obtain ⟨⟨p1, p2⟩, ⟨h1, h2⟩, rfl⟩ := hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp only at h1 h2 ⊢
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> omega
    have hQsub := hsub.trans himg
    have hc3 : ({2 * a, a + b, 2 * b} : Finset ℕ).card ≤ 3 := Finset.card_le_three
    have heq : Q = {2 * a, a + b, 2 * b} :=
      Finset.eq_of_subset_of_card_le hQsub (by omega)
    refine ⟨a, b, hab, rfl, heq, ?_⟩
    rw [← heq]; omega

variable {k : Type} [Field k]

theorem bvec_pow (S : Set ℕ) {N : ℕ} (h : (X : k[X]) ^ N ∈ monomialSubalgebra k S) {w : ℕ}
    (hw : w ∈ AddSubmonoid.closure S) (n : ℕ) : bvec S h w ^ n = bvec S h (n * w) := by
  induction n with
  | zero => simp [bvec_zero]
  | succ n ih =>
    have hnw : n * w ∈ AddSubmonoid.closure S := by
      have := AddSubmonoid.nsmul_mem _ hw n; rwa [smul_eq_mul] at this
    rw [pow_succ, ih, bvec_mul S h hnw hw]
    congr 1; ring

set_option maxHeartbeats 4000000 in
/-- The heart of the proof: `k[x,y]/(x,y)^3` is not `k[t^s : s ∈ S]/(t^N)`. -/
theorem key (S : Set ℕ) (N : ℕ) (h : (X : k[X]) ^ N ∈ monomialSubalgebra k S)
    (e : A3 k ≃ₐ[k] (monomialSubalgebra k S ⧸ IdN S h)) : False := by
  classical
  have hli := bvec_linearIndependent S h
  have hfin6 : Module.finrank k (monomialSubalgebra k S ⧸ IdN S h) = 6 := by
    rw [← e.toLinearEquiv.finrank_eq]; exact A3.finrank_eq
  haveI : Module.Finite k (monomialSubalgebra k S ⧸ IdN S h) :=
    Module.Finite.equiv e.toLinearEquiv
  let bas := Module.Basis.mk hli (by rw [← Set.image_eq_range, bvec_span])
  haveI : Finite (Wset S N) := Module.Finite.finite_basis bas
  have hWfin : (Wset S N).Finite := Set.toFinite _
  have hcardW : hWfin.toFinset.card = 6 := by
    rw [← hfin6, Module.finrank_eq_nat_card_basis bas, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ hWfin]
  have hM : N ∈ AddSubmonoid.closure S := N_mem S h
  -- N is positive
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have hempty : hWfin.toFinset = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro w hw
        rw [Set.Finite.mem_toFinset] at hw
        exact hw.2 ⟨by omega, by rw [h0, Nat.sub_zero]; exact hw.1⟩
      rw [hempty] at hcardW
      simp at hcardW
    · exact h0
  haveI : NeZero N := ⟨by omega⟩
  have h0W : (0 : ℕ) ∈ Wset S N := ⟨AddSubmonoid.zero_mem _, fun hc => by omega⟩
  have hne : ∀ w ∈ Wset S N, bvec S h w ≠ 0 := fun w hw => hli.ne_zero ⟨w, hw⟩
  have hone : (1 : monomialSubalgebra k S ⧸ IdN S h) ≠ 0 := by
    rw [← bvec_zero S h]; exact hne 0 h0W
  -- generators of the maximal ideal are nilpotent
  have hnilgen : ∀ w ∈ Wset S N, w ≠ 0 → IsNilpotent (bvec S h w) := by
    intro w hw hw0
    refine ⟨N, ?_⟩
    rw [bvec_pow S h hw.1 N]
    apply bvec_eq_zero S h
    · have := AddSubmonoid.nsmul_mem _ hw.1 N; rwa [smul_eq_mul] at this
    · rintro ⟨-, hc⟩
      apply hc
      have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
      refine ⟨by nlinarith, ?_⟩
      have e1 : N * w - N = N * (w - 1) := by
        rw [Nat.mul_sub, mul_one]
      rw [e1]
      have := AddSubmonoid.nsmul_mem _ hM (w - 1)
      rwa [smul_eq_mul, mul_comm] at this
  set Vp := Submodule.span k (bvec S h '' (Wset S N \ {0})) with hVp
  have hnilVp : ∀ z ∈ Vp, IsNilpotent z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, ⟨hw, hw0⟩, rfl⟩ := hx
      exact hnilgen w hw hw0
    | zero => exact IsNilpotent.zero
    | add x y _ _ hx hy => exact Commute.isNilpotent_add (Commute.all x y) hx hy
    | smul r x _ hx =>
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, by rw [_root_.smul_pow, hm, smul_zero]⟩
  have hnilmem : ∀ z, IsNilpotent z → z ∈ Vp := by
    intro z hz
    have hzspan : z ∈ Submodule.span k (bvec S h '' Wset S N) := by
      rw [bvec_span]; trivial
    have himg : bvec S h '' Wset S N = insert (bvec S h 0) (bvec S h '' (Wset S N \ {0})) := by
      rw [← Set.image_insert_eq, Set.insert_diff_singleton, Set.insert_eq_of_mem h0W]
    rw [himg, Submodule.mem_span_insert] at hzspan
    obtain ⟨c, n, hn, rfl⟩ := hzspan
    have hc : IsNilpotent (c • bvec S h 0) := by
      have h1 := Commute.isNilpotent_sub (Commute.all (c • bvec S h 0 + n) n) hz (hnilVp n hn)
      rwa [add_sub_cancel_right] at h1
    rw [bvec_zero] at hc ⊢
    obtain ⟨m, hm⟩ := hc
    rw [_root_.smul_pow, one_pow] at hm
    have hc0 : c = 0 := by
      by_contra hc0
      have h1 : (c ^ m)⁻¹ • (c ^ m • (1 : monomialSubalgebra k S ⧸ IdN S h)) = 1 :=
        inv_smul_smul₀ (pow_ne_zero _ hc0) 1
      rw [hm, smul_zero] at h1
      exact hone h1.symm
    rw [hc0, zero_smul, zero_add]; exact hn
  -- products of two elements of the maximal ideal
  set Qs : Set ℕ := {q | q ∈ Wset S N ∧ ∃ u ∈ Wset S N \ {0}, ∃ v ∈ Wset S N \ {0}, u + v = q}
    with hQs
  have hQsW : Qs ⊆ Wset S N := fun q hq => hq.1
  have hQfin : Qs.Finite := hWfin.subset hQsW
  set V2 := Submodule.span k (bvec S h '' Qs) with hV2
  have hmul : ∀ z ∈ Vp, ∀ z' ∈ Vp, z * z' ∈ V2 := by
    intro z hz z' hz'
    have hmm := Submodule.mul_mem_mul hz hz'
    rw [hVp, Submodule.span_mul_span] at hmm
    refine Submodule.span_le.mpr ?_ hmm
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    show bvec S h u * bvec S h v ∈ V2
    rw [bvec_mul S h hu.1.1 hv.1.1]
    by_cases huv : u + v ∈ Wset S N
    · exact Submodule.subset_span ⟨u + v, ⟨huv, u, hu, v, hv, rfl⟩, rfl⟩
    · rw [bvec_eq_zero S h (AddSubmonoid.add_mem _ hu.1.1 hv.1.1) huv]
      exact Submodule.zero_mem _
  -- transported properties
  have htriple : ∀ a b c : monomialSubalgebra k S ⧸ IdN S h,
      IsNilpotent a → IsNilpotent b → IsNilpotent c → a * b * c = 0 := by
    intro a b c ha hb hc
    have back : ∀ z, IsNilpotent z → IsNilpotent (e.symm z) := by
      rintro z ⟨m, hm⟩
      exact ⟨m, by rw [← map_pow, hm, map_zero]⟩
    have h1 := A3.triple_zero (e.symm a) (e.symm b) (e.symm c) (back a ha) (back b hb)
      (back c hc)
    have h2 := congrArg e h1
    rwa [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, map_zero] at h2
  obtain ⟨x, y, hx0, hy0, hxy⟩ := A3.exists_indep (k := k)
  have fwd : ∀ z, IsNilpotent z → IsNilpotent (e z) := by
    rintro z ⟨m, hm⟩
    exact ⟨m, by rw [← map_pow, hm, map_zero]⟩
  have hx := fwd x hx0
  have hy := fwd y hy0
  have hli3 : LinearIndependent k ![e x * e x, e x * e y, e y * e y] := by
    have h1 := hxy.map' e.toLinearEquiv.toLinearMap e.toLinearEquiv.ker
    have h2 : (⇑e.toLinearEquiv.toLinearMap ∘ ![x * x, x * y, y * y]) =
        ![e x * e x, e x * e y, e y * e y] := by
      ext i
      fin_cases i <;> simp [map_mul]
    rwa [h2] at h1
  have h3le : 3 ≤ hQfin.toFinset.card := by
    have hsub : Submodule.span k (Set.range ![e x * e x, e x * e y, e y * e y]) ≤ V2 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hmul _ (hnilmem _ hx) _ (hnilmem _ hx)
      · exact hmul _ (hnilmem _ hx) _ (hnilmem _ hy)
      · exact hmul _ (hnilmem _ hy) _ (hnilmem _ hy)
    have h1 := finrank_span_eq_card hli3
    have h2 := Submodule.finrank_mono hsub
    haveI : Fintype (bvec S h '' Qs) := (hQfin.image _).fintype
    have h3 := finrank_span_le_card (R := k) (bvec S h '' Qs)
    have h4 : (bvec S h '' Qs).toFinset.card ≤ hQfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card Qs hQfin]
      exact Set.ncard_image_le hQfin
    simp only [Fintype.card_fin] at h1
    rw [← hV2] at h3
    omega
  -- a product of two generators times a third generator vanishes
  have hnoadd : ∀ q ∈ Qs, ∀ w ∈ Wset S N \ {0}, q + w ∉ Wset S N := by
    rintro q ⟨-, u, hu, v, hv, rfl⟩ w hw hqw
    apply hne _ hqw
    have h1 := htriple _ _ _ (hnilgen u hu.1 hu.2) (hnilgen v hv.1 hv.2) (hnilgen w hw.1 hw.2)
    rw [bvec_mul S h hu.1.1 hv.1.1, bvec_mul S h (AddSubmonoid.add_mem _ hu.1.1 hv.1.1) hw.1.1]
      at h1
    exact h1
  -- the finite sets W, G, Q
  set Wf := hWfin.toFinset with hWf
  set Qf := hQfin.toFinset with hQf
  set Gf := (Wf.erase 0) \ Qf with hGf
  have hQfW : Qf ⊆ Wf.erase 0 := by
    intro q hq
    rw [hQf, Set.Finite.mem_toFinset] at hq
    obtain ⟨hqW, u, hu, v, hv, rfl⟩ := hq
    rw [Finset.mem_erase, hWf, Set.Finite.mem_toFinset]
    refine ⟨?_, hqW⟩
    have hu0 : u ≠ 0 := by simpa using hu.2
    omega
  have hGQ : Gf.card + Qf.card = 5 := by
    have h0mem : (0 : ℕ) ∈ Wf := by rw [hWf, Set.Finite.mem_toFinset]; exact h0W
    have hsz := Finset.card_le_card hQfW
    rw [hGf, Finset.card_sdiff_of_subset hQfW]
    rw [Finset.card_erase_of_mem h0mem] at hsz ⊢
    rw [hcardW] at hsz ⊢
    omega
  have hsumGQ : ∀ q ∈ Qf, ∃ u ∈ Gf, ∃ v ∈ Gf, u + v = q := by
    intro q hq
    have hq' := (Set.Finite.mem_toFinset _).mp hq
    obtain ⟨hqW, u, hu, v, hv, huv⟩ := hq'
    have hu0 : u ≠ 0 := by simpa using hu.2
    have hv0 : v ≠ 0 := by simpa using hv.2
    have huQ : u ∉ Qs := by
      intro huQ
      exact hnoadd u huQ v hv (by rw [huv]; exact hqW)
    have hvQ : v ∉ Qs := by
      intro hvQ
      exact hnoadd v hvQ u hu (by rw [add_comm, huv]; exact hqW)
    refine ⟨u, ?_, v, ?_, huv⟩
    · rw [hGf, Finset.mem_sdiff, Finset.mem_erase, hWf, hQf, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset]
      exact ⟨⟨hu0, hu.1⟩, huQ⟩
    · rw [hGf, Finset.mem_sdiff, Finset.mem_erase, hWf, hQf, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset]
      exact ⟨⟨hv0, hv.1⟩, hvQ⟩
  obtain ⟨a, b, hab, hG, hQ, hQ3⟩ := shape Gf Qf h3le hGQ hsumGQ
  have hmemG : ∀ g ∈ Gf, g ∈ Wset S N ∧ g ≠ 0 ∧ g ∉ Qf := by
    intro g hg
    rw [hGf, Finset.mem_sdiff, Finset.mem_erase, hWf, Set.Finite.mem_toFinset] at hg
    exact ⟨hg.1.2, hg.1.1, hg.2⟩
  have haG := hmemG a (by rw [hG]; simp)
  have hbG := hmemG b (by rw [hG]; simp)
  have hQW : ∀ q ∈ Qf, q ∈ Wset S N ∧ q ≠ 0 := by
    intro q hq
    have h1 := hQfW hq
    rw [Finset.mem_erase, hWf, Set.Finite.mem_toFinset] at h1
    exact ⟨h1.2, h1.1⟩
  have h2aQ : 2 * a ∈ Qf := by rw [hQ]; simp
  have habQ : a + b ∈ Qf := by rw [hQ]; simp
  have h2bQ : 2 * b ∈ Qf := by rw [hQ]; simp
  -- W = {0, a, b, 2a, a+b, 2b}
  have hWeq : ∀ w ∈ Wset S N, w = 0 ∨ w = a ∨ w = b ∨ w = 2 * a ∨ w = a + b ∨ w = 2 * b := by
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    by_cases hwQ : w ∈ Qf
    · rw [hQ] at hwQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwQ
      rcases hwQ with h1 | h1 | h1 <;> simp [h1]
    · have hwG : w ∈ Gf := by
        rw [hGf, Finset.mem_sdiff, Finset.mem_erase, hWf, Set.Finite.mem_toFinset]
        exact ⟨⟨hw0, hw⟩, hwQ⟩
      rw [hG] at hwG
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwG
      rcases hwG with h1 | h1 <;> simp [h1]
  -- the six exponents are distinct naturals
  have haQ : a ∉ Qf := haG.2.2
  have hbQ : b ∉ Qf := hbG.2.2
  rw [hQ] at haQ hbQ
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haQ hbQ
  rw [Finset.card_eq_three] at hQ3
  obtain ⟨p1, p2, p3, hp12, hp13, hp23, hpe⟩ := hQ3
  have hd13 : 2 * a ≠ a + b := by omega
  have hd14 : 2 * a ≠ 2 * b := by omega
  have hd15 : a + b ≠ 2 * b := by omega
  -- distinctness of the residues
  have hcast : ∀ u ∈ Wset S N, ∀ v ∈ Wset S N, u ≠ v → (u : ZMod N) ≠ (v : ZMod N) := by
    intro u hu v hv huv hc
    rw [ZMod.natCast_eq_natCast_iff'] at hc
    exact huv (Wset_inj S hM hu hv hc)
  -- closure of the residues under addition
  have hclos : ∀ u ∈ Wset S N, ∀ v ∈ Wset S N, ∃ w ∈ Wset S N, (w : ZMod N) = u + v := by
    intro u hu v hv
    obtain ⟨w, hw, hwm⟩ := exists_Wset S hNpos (u + v) (AddSubmonoid.add_mem _ hu.1 hv.1)
    refine ⟨w, hw, ?_⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    exact hwm
  have hA0 : a ≠ 0 := haG.2.1
  have hB0 : b ≠ 0 := hbG.2.1
  have W0 := h0W
  have Wa := haG.1
  have Wb := hbG.1
  have W2a := (hQW _ h2aQ).1
  have Wab := (hQW _ habQ).1
  have W2b := (hQW _ h2bQ).1
  have c2a : ((2 * a : ℕ) : ZMod N) = 2 • (a : ZMod N) := by push_cast; rw [two_nsmul, two_mul]
  have c2b : ((2 * b : ℕ) : ZMod N) = 2 • (b : ZMod N) := by push_cast; rw [two_nsmul, two_mul]
  have cab : ((a + b : ℕ) : ZMod N) = (a : ZMod N) + (b : ZMod N) := by push_cast; rfl
  have c0 : ((0 : ℕ) : ZMod N) = 0 := by simp
  -- the endgame
  apply no_six (a : ZMod N) (b : ZMod N)
  · intro s hs t ht
    have lift : ∀ r ∈ ({0, (a : ZMod N), (b : ZMod N), 2 • (a : ZMod N),
        (a : ZMod N) + (b : ZMod N), 2 • (b : ZMod N)} : Finset (ZMod N)),
        ∃ u ∈ Wset S N, (u : ZMod N) = r := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, W0, c0⟩
      · exact ⟨a, Wa, rfl⟩
      · exact ⟨b, Wb, rfl⟩
      · exact ⟨2 * a, W2a, c2a⟩
      · exact ⟨a + b, Wab, cab⟩
      · exact ⟨2 * b, W2b, c2b⟩
    obtain ⟨u, hu, rfl⟩ := lift s hs
    obtain ⟨v, hv, rfl⟩ := lift t ht
    obtain ⟨w, hw, hwe⟩ := hclos u hu v hv
    rw [← hwe]
    rcases hWeq w hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c0]; simp
    · simp
    · simp
    · rw [c2a]; simp
    · rw [cab]; simp
    · rw [c2b]; simp
  · rw [← c0]; exact hcast 0 W0 a Wa (Ne.symm hA0)
  · rw [← c0]; exact hcast 0 W0 b Wb (Ne.symm hB0)
  · rw [← c0, ← c2a]; exact hcast 0 W0 _ W2a (by omega)
  · rw [← c0, ← cab]; exact hcast 0 W0 _ Wab (by omega)
  · rw [← c0, ← c2b]; exact hcast 0 W0 _ W2b (by omega)
  · exact hcast a Wa b Wb hab
  · rw [← c2a]; exact hcast a Wa _ W2a haQ.1
  · rw [← cab]; exact hcast a Wa _ Wab haQ.2.1
  · rw [← c2b]; exact hcast a Wa _ W2b haQ.2.2
  · rw [← c2a]; exact hcast b Wb _ W2a hbQ.1
  · rw [← cab]; exact hcast b Wb _ Wab hbQ.2.1
  · rw [← c2b]; exact hcast b Wb _ W2b hbQ.2.2
  · rw [← c2a, ← cab]; exact hcast _ W2a _ Wab hd13
  · rw [← c2a, ← c2b]; exact hcast _ W2a _ W2b hd14
  · rw [← cab, ← c2b]; exact hcast _ Wab _ W2b hd15

/-- The theorem of the statement file, for the concrete ring `k[x,y]/(x,y)^3`. -/
theorem A3_not_monomialForm (k : Type) [Field k] :
    ¬ ∃ (S : Set ℕ) (N : ℕ) (h : (X : k[X]) ^ N ∈ monomialSubalgebra k S),
      Nonempty (A3 k ≃ₐ[k] (monomialSubalgebra k S ⧸
        Ideal.span {(⟨(X : k[X]) ^ N, h⟩ : monomialSubalgebra k S)})) := by
  rintro ⟨S, N, h, ⟨e⟩⟩
  exact key S N h e

end MSE384902

open OMA.S_mse_384902 in
theorem OMA.solution : type_of% @OMA.S_mse_384902.main := by
  intro k _ _
  refine ⟨MSE384902.A3 k, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  rintro ⟨S, N, h, ⟨e⟩⟩
  exact MSE384902.key S N h e

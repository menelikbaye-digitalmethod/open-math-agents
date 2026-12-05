import OMAStatements.S_mo_344592
import Mathlib

/-!
Disproof for MathOverflow 344592: a noetherian commutative ring `R` that is abstractly
isomorphic to its `I`-adic completion is `I`-adically complete, so the canonical map is
bijective.

Idea. Let `c : R → S` be the canonical map to the completion `S` and `e : S ≃ R` a ring
isomorphism; put `ψ = e ∘ c : R → R` and `a = ψ(I) R`. Then `R` is `a`-adically complete and
`ψ` induces isomorphisms `R / I ^ N ≃ R / a ^ N`. Step lemma: if `R` is complete for an ideal
`b`, then it is complete for `ψ(I + b) R` (the quotients `R / a ^ N ≃ R / I ^ N` are complete
for the image of `b`, and one passes to the limit over `N` with the Krull intersection
theorem). Hence `R` is complete for all terms of the ascending chain `J_0 = 0`,
`J_(n+1) = ψ(I + J_n) R`, which stabilises at some `J = ψ(I + J) R`. For such `J` the map
induced by `ψ` on `R / J` is onto with kernel `(I + J) / J`; an onto endomorphism of a
noetherian ring is one to one, so `I ≤ J`. Finally completeness for `J` and `I ≤ J` give
completeness for `I`.
-/

namespace OMA.P344592

open Ideal

section core

variable {R : Type*} [CommRing R]

/-- Elementwise separation for the `d`-adic topology of the ring. -/
def Haus (d : Ideal R) : Prop := ∀ x, (∀ n, x ∈ d ^ n) → x = 0

/-- Elementwise precompleteness for the `d`-adic topology of the ring. -/
def Prec (d : Ideal R) : Prop :=
  ∀ f : ℕ → R, (∀ n, f (n + 1) - f n ∈ d ^ n) → ∃ L, ∀ n, L - f n ∈ d ^ n

lemma cauchy_le (d : Ideal R) (f : ℕ → R) (hf : ∀ n, f (n + 1) - f n ∈ d ^ n) :
    ∀ m n, m ≤ n → f n - f m ∈ d ^ m := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 : f (n + 1) - f n ∈ d ^ m := Ideal.pow_le_pow_right hmn (hf n)
    have : f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) := by ring
    rw [this]
    exact add_mem h1 ih

lemma smul_top_eq (d : Ideal R) (n : ℕ) : (d ^ n • ⊤ : Submodule R R) = d ^ n := by
  ext x; simp

lemma iac_iff (d : Ideal R) : IsAdicComplete d R ↔ Haus d ∧ Prec d := by
  rw [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => h1 x fun n => ?_, fun f hf => ?_⟩
    · rw [SModEq.zero, smul_top_eq]; exact hx n
    · obtain ⟨L, hL⟩ := h2 f (fun {m n} hmn => by
        rw [SModEq.sub_mem, smul_top_eq]
        have := cauchy_le d f hf m n hmn
        have h : f m - f n = -(f n - f m) := by ring
        rw [h]; exact neg_mem this)
      refine ⟨L, fun n => ?_⟩
      have := hL n
      rw [SModEq.sub_mem, smul_top_eq] at this
      have h : L - f n = -(f n - L) := by ring
      rw [h]; exact neg_mem this
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => h1 x fun n => ?_, fun f hf => ?_⟩
    · have := hx n
      rwa [SModEq.zero, smul_top_eq] at this
    · obtain ⟨L, hL⟩ := h2 f (fun n => by
        have := hf (Nat.le_succ n)
        rw [SModEq.sub_mem, smul_top_eq] at this
        have h : f (n + 1) - f n = -(f n - f (n + 1)) := by ring
        rw [h]; exact neg_mem this)
      refine ⟨L, fun n => ?_⟩
      rw [SModEq.sub_mem, smul_top_eq]
      have h : f n - L = -(L - f n) := by ring
      rw [h]; exact neg_mem (hL n)

/-- Elements of `K.map ψ` are of the form `ψ k` modulo any power of `I.map ψ`. -/
lemma dec (ψ : R →+* R) (I : Ideal R) (h3 : ∀ N y, ∃ x, y - ψ x ∈ (I.map ψ) ^ N) (K : Ideal R) (N : ℕ) (y : R)
    (hy : y ∈ K.map ψ) : ∃ k ∈ K, y - ψ k ∈ (I.map ψ) ^ N := by
  unfold Ideal.map at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨k, hk, by simp⟩
  | zero => exact ⟨0, K.zero_mem, by simp⟩
  | add y1 y2 _ _ ih1 ih2 =>
    obtain ⟨k1, hk1, h1⟩ := ih1
    obtain ⟨k2, hk2, h2⟩ := ih2
    refine ⟨k1 + k2, K.add_mem hk1 hk2, ?_⟩
    have e : y1 + y2 - ψ (k1 + k2) = (y1 - ψ k1) + (y2 - ψ k2) := by rw [map_add]; ring
    rw [e]; exact add_mem h1 h2
  | smul s y _ ih =>
    obtain ⟨k, hk, h1⟩ := ih
    obtain ⟨t, ht⟩ := h3 N s
    refine ⟨t * k, K.mul_mem_left t hk, ?_⟩
    have e : s • y - ψ (t * k) = s * (y - ψ k) + (s - ψ t) * ψ k := by
      rw [map_mul, smul_eq_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_right _ _ ht)

variable [IsNoetherianRing R]

/-- Krull intersection in the quotient by `K`. -/
lemma krull (b K : Ideal R) (hb : b ≤ Ideal.jacobson ⊥) (x : R)
    (h : ∀ n, x ∈ b ^ n ⊔ K) : x ∈ K := by
  have hH : IsHausdorff b (R ⧸ K) := IsHausdorff.of_le_jacobson b (R ⧸ K) hb
  have h0 := hH.haus (Ideal.Quotient.mk K x) (fun n => by
    rw [SModEq.zero]
    obtain ⟨β, hβ, k, hk, rfl⟩ := Submodule.mem_sup.1 (h n)
    have e : Ideal.Quotient.mk K (β + k) = β • (1 : R ⧸ K) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hk, add_zero, Algebra.smul_def, mul_one]
      rfl
    rw [e]
    exact Submodule.smul_mem_smul hβ Submodule.mem_top)
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

/-- If `R` is complete for `J` and `I ≤ J`, then `R` is complete for `I`. -/
lemma of_le (I J : Ideal R) (hIJ : I ≤ J) (hJ : Haus J) (pJ : Prec J)
    (jJ : J ≤ Ideal.jacobson ⊥) : Haus I ∧ Prec I := by
  refine ⟨fun x hx => hJ x fun n => Ideal.pow_right_mono hIJ n (hx n), fun f hf => ?_⟩
  obtain ⟨L, hL⟩ := pJ f (fun n => Ideal.pow_right_mono hIJ n (hf n))
  refine ⟨L, fun n => krull J (I ^ n) jJ _ fun m => ?_⟩
  have h1 : L - f (n + m) ∈ J ^ m := Ideal.pow_le_pow_right (Nat.le_add_left m n) (hL (n + m))
  have h2 : f (n + m) - f n ∈ I ^ n := cauchy_le I f hf n (n + m) (Nat.le_add_right n m)
  have e : L - f n = (L - f (n + m)) + (f (n + m) - f n) := by ring
  rw [e]
  exact add_mem (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)

variable (ψ : R →+* R) (I : Ideal R)

omit [IsNoetherianRing R] in
lemma comap_mem (h2 : ∀ N x, ψ x ∈ (I.map ψ) ^ N → x ∈ I ^ N)
    (h3 : ∀ N y, ∃ x, y - ψ x ∈ (I.map ψ) ^ N) (K : Ideal R) (N : ℕ) (hK : I ^ N ≤ K)
    (r : R) (hr : ψ r ∈ K.map ψ) : r ∈ K := by
  obtain ⟨k, hk, h⟩ := dec ψ I h3 K N (ψ r) hr
  rw [← map_sub] at h
  have := hK (h2 N _ h)
  have e : r = (r - k) + k := by ring
  rw [e]; exact add_mem this hk

lemma star (h2 : ∀ N x, ψ x ∈ (I.map ψ) ^ N → x ∈ I ^ N)
    (h3 : ∀ N y, ∃ x, y - ψ x ∈ (I.map ψ) ^ N) (b : Ideal R) (jb : b ≤ Ideal.jacobson ⊥)
    (N : ℕ) (x : R) (hx : ∀ n, x ∈ ((I ⊔ b).map ψ) ^ n ⊔ (I.map ψ) ^ N) :
    x ∈ (I.map ψ) ^ N := by
  obtain ⟨r, hr⟩ := h3 N x
  have h4 : ∀ n, r ∈ (I ⊔ b) ^ n ⊔ I ^ N := by
    intro n
    apply comap_mem ψ I h2 h3 _ N le_sup_right
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_pow]
    have e : ψ r = x - (x - ψ r) := by ring
    rw [e]
    exact sub_mem (hx n) (Ideal.mem_sup_right hr)
  have h5 : r ∈ I ^ N := by
    apply krull b (I ^ N) jb
    intro n
    have h6 : (I ⊔ b) ^ (n + N) ⊔ I ^ N ≤ b ^ n ⊔ I ^ N := by
      refine sup_le ?_ le_sup_right
      rw [sup_comm I b]
      exact Ideal.sup_pow_add_le_pow_sup_pow
    exact h6 (h4 (n + N))
  have h7 : ψ r ∈ (I.map ψ) ^ N := by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem ψ h5
  have e : x = (x - ψ r) + ψ r := by ring
  rw [e]; exact add_mem hr h7

/-- The inductive step: completeness for `b` gives completeness for `(I ⊔ b).map ψ`. -/
theorem step (h2 : ∀ N x, ψ x ∈ (I.map ψ) ^ N → x ∈ I ^ N)
    (h3 : ∀ N y, ∃ x, y - ψ x ∈ (I.map ψ) ^ N)
    (ha : Haus (I.map ψ)) (pa : Prec (I.map ψ)) (ja : I.map ψ ≤ Ideal.jacobson ⊥)
    (b : Ideal R) (pb : Prec b) (jb : b ≤ Ideal.jacobson ⊥) :
    Haus ((I ⊔ b).map ψ) ∧ Prec ((I ⊔ b).map ψ) := by
  refine ⟨fun x hx => ha x fun N => star ψ I h2 h3 b jb N x fun n =>
    Ideal.mem_sup_left (hx n), fun f hf => ?_⟩
  -- Step 1: limits modulo each power of `I.map ψ`.
  have s1 : ∀ N, ∃ y, ∀ n, y - f n ∈ ((I ⊔ b).map ψ) ^ n ⊔ (I.map ψ) ^ N := by
    intro N
    have hβ : ∀ m, ∃ β ∈ b ^ m, f (N + m + 1) - f (N + m) - ψ β ∈ (I.map ψ) ^ N := by
      intro m
      have h := hf (N + m)
      rw [← Ideal.map_pow] at h
      obtain ⟨k, hk, hk'⟩ := dec ψ I h3 _ N _ h
      have hk2 : k ∈ b ^ m ⊔ I ^ N := by
        have h6 : (I ⊔ b) ^ (N + m) ≤ b ^ m ⊔ I ^ N := by
          rw [sup_comm I b, add_comm N m]
          exact Ideal.sup_pow_add_le_pow_sup_pow
        exact h6 hk
      obtain ⟨β, hβ, ι, hι, rfl⟩ := Submodule.mem_sup.1 hk2
      refine ⟨β, hβ, ?_⟩
      have h7 : ψ ι ∈ (I.map ψ) ^ N := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem ψ hι
      have e : f (N + m + 1) - f (N + m) - ψ β
          = (f (N + m + 1) - f (N + m) - ψ (β + ι)) + ψ ι := by rw [map_add]; ring
      rw [e]; exact add_mem hk' h7
    choose β hβ hβ' using hβ
    obtain ⟨L, hL⟩ := pb (fun n => ∑ m ∈ Finset.range n, β m) (fun n => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact hβ n)
    refine ⟨f N + ψ L, fun n => ?_⟩
    have i1 : ∀ n, f (N + n) - f N - ψ (∑ m ∈ Finset.range n, β m) ∈ (I.map ψ) ^ N := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : f (N + (n + 1)) - f N - ψ (∑ m ∈ Finset.range (n + 1), β m)
            = (f (N + n) - f N - ψ (∑ m ∈ Finset.range n, β m))
              + (f (N + n + 1) - f (N + n) - ψ (β n)) := by
          rw [Finset.sum_range_succ, map_add, ← add_assoc]; ring
        rw [e]; exact add_mem ih (hβ' n)
    have i2 : ψ (L - ∑ m ∈ Finset.range n, β m) ∈ ((I ⊔ b).map ψ) ^ n := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem ψ (Ideal.pow_right_mono le_sup_right n (hL n))
    have i3 : f (N + n) - f n ∈ ((I ⊔ b).map ψ) ^ n :=
      cauchy_le _ f hf n (N + n) (Nat.le_add_left n N)
    have e : f N + ψ L - f n = (ψ (L - ∑ m ∈ Finset.range n, β m) + (f (N + n) - f n))
        - (f (N + n) - f N - ψ (∑ m ∈ Finset.range n, β m)) := by
      rw [map_sub]; ring
    rw [e]
    exact sub_mem (Ideal.mem_sup_left (add_mem i2 i3)) (Ideal.mem_sup_right (i1 n))
  choose y hy using s1
  -- Step 2: the limits are Cauchy for `I.map ψ`.
  obtain ⟨Y, hY⟩ := pa y (fun N => star ψ I h2 h3 b jb N _ fun n => by
    have e : y (N + 1) - y N = (y (N + 1) - f n) - (y N - f n) := by ring
    rw [e]
    have hle : ((I ⊔ b).map ψ) ^ n ⊔ (I.map ψ) ^ (N + 1)
        ≤ ((I ⊔ b).map ψ) ^ n ⊔ (I.map ψ) ^ N :=
      sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ N)) _
    exact sub_mem (hle (hy (N + 1) n)) (hy N n))
  -- Step 3: `Y` is the limit.
  refine ⟨Y, fun n => krull (I.map ψ) _ ja _ fun N => ?_⟩
  have e : Y - f n = (Y - y N) + (y N - f n) := by ring
  rw [e]
  have := hy N n
  rw [sup_comm] at this
  exact add_mem (Ideal.mem_sup_left (hY N)) this

/-- A fixed point of `J ↦ (I ⊔ J).map ψ` contains `I`. -/
lemma le_of_fixed (h3 : ∀ N y, ∃ x, y - ψ x ∈ (I.map ψ) ^ N) (J : Ideal R)
    (hJ : (I ⊔ J).map ψ = J) : I ≤ J := by
  have haJ : I.map ψ ≤ J := by
    conv_rhs => rw [← hJ]
    exact Ideal.map_mono le_sup_left
  have hψJ : ∀ x ∈ I ⊔ J, ψ x ∈ J := fun x hx => by
    rw [← hJ]; exact Ideal.mem_map_of_mem ψ hx
  have mono : Monotone (fun n : ℕ => J.comap (ψ ^ n)) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    rw [Ideal.mem_comap] at hx ⊢
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact hψJ _ (Ideal.mem_sup_right hx)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) ⟨_, mono⟩
  have surj : ∀ n x, ∃ z, x - (ψ ^ n) z ∈ J := by
    intro n
    induction n with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨x', hx'⟩ := h3 1 x
      obtain ⟨z, hz⟩ := ih x'
      refine ⟨z, ?_⟩
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
      have e : x - ψ ((ψ ^ n) z) = (x - ψ x') + ψ (x' - (ψ ^ n) z) := by rw [map_sub]; ring
      rw [e]
      rw [pow_one] at hx'
      exact add_mem (haJ hx') (hψJ _ (Ideal.mem_sup_right hz))
  intro x hx
  obtain ⟨z, hz⟩ := surj n x
  have h1 : (ψ ^ n) z ∈ I ⊔ J := by
    have e : (ψ ^ n) z = x - (x - (ψ ^ n) z) := by ring
    rw [e]; exact sub_mem (Ideal.mem_sup_left hx) (Ideal.mem_sup_right hz)
  have h2 : z ∈ J.comap (ψ ^ (n + 1)) := by
    rw [Ideal.mem_comap, pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact hψJ _ h1
  have h4 : z ∈ J.comap (ψ ^ n) := by
    have := hn (n + 1) (Nat.le_succ n)
    simp only [OrderHom.coe_mk] at this
    rw [this]; exact h2
  rw [Ideal.mem_comap] at h4
  have e : x = (x - (ψ ^ n) z) + (ψ ^ n) z := by ring
  rw [e]; exact add_mem hz h4

/-- The core statement: if `ψ : R → R` exhibits `R` as an `I`-adic completion of itself,
then `R` is `I`-adically complete. -/
theorem core (h2 : ∀ N x, ψ x ∈ (I.map ψ) ^ N → x ∈ I ^ N)
    (h3 : ∀ N y, ∃ x, y - ψ x ∈ (I.map ψ) ^ N)
    (hc : IsAdicComplete (I.map ψ) R) : IsAdicComplete I R := by
  obtain ⟨ha, pa⟩ := (iac_iff _).1 hc
  have ja : I.map ψ ≤ Ideal.jacobson ⊥ := hc.le_jacobson_bot
  let Js : ℕ → Ideal R := fun n => Nat.rec ⊥ (fun _ J => (I ⊔ J).map ψ) n
  have Js_succ : ∀ n, Js (n + 1) = (I ⊔ Js n).map ψ := fun n => rfl
  have mono : Monotone Js := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [Js_succ n, Js_succ (n + 1)]
      exact Ideal.map_mono (sup_le_sup_left ih I)
  have compl : ∀ n, IsAdicComplete (Js n) R := by
    intro n
    induction n with
    | zero => exact (inferInstance : IsAdicComplete (⊥ : Ideal R) R)
    | succ n ih =>
      rw [Js_succ, iac_iff]
      exact step ψ I h2 h3 ha pa ja (Js n) ((iac_iff _).1 ih).2 ih.le_jacobson_bot
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) ⟨Js, mono⟩
  have hfix : (I ⊔ Js n).map ψ = Js n := by
    have := hn (n + 1) (Nat.le_succ n)
    simp only [OrderHom.coe_mk] at this
    rw [← Js_succ]; exact this.symm
  have hle : I ≤ Js n := le_of_fixed ψ I h3 (Js n) hfix
  obtain ⟨hJ, pJ⟩ := (iac_iff _).1 (compl n)
  exact (iac_iff _).2 (of_le I (Js n) hle hJ pJ (compl n).le_jacobson_bot)

end core

/-- For a noetherian ring, an abstract ring isomorphism with the `I`-adic completion forces
the canonical map to be bijective. -/
theorem final {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (e : R ≃+* AdicCompletion I R) :
    Function.Bijective (algebraMap R (AdicCompletion I R)) := by
  have fg : I.FG := IsNoetherian.noetherian I
  have hS : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) :=
    (IsAdicComplete.map_algebraMap_iff I (AdicCompletion I R)).2 (AdicCompletion.isAdicComplete fg)
  have hk : ∀ (N : ℕ) (y : AdicCompletion I R),
      y ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ N ↔ AdicCompletion.eval I R N y = 0 := by
    intro N y
    rw [← Ideal.map_pow, ← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval fg,
      Ideal.smul_top_eq_map]
    rfl
  let ψ : R →+* R := (e.symm.toRingHom).comp (algebraMap R (AdicCompletion I R))
  have hmap : I.map ψ = (I.map (algebraMap R (AdicCompletion I R))).map e.symm :=
    (Ideal.map_map _ _).symm
  have hmem : ∀ (N : ℕ) (y : AdicCompletion I R),
      e.symm y ∈ (I.map ψ) ^ N ↔ y ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ N := by
    intro N y
    rw [hmap, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, h⟩
      rwa [← e.symm.injective h]
    · intro h
      exact ⟨y, h, rfl⟩
  have hc : IsAdicComplete (I.map ψ) R := by
    rw [hmap]
    exact (IsAdicComplete.congr_ringEquiv _ e.symm).2 hS
  have h2 : ∀ N x, ψ x ∈ (I.map ψ) ^ N → x ∈ I ^ N := by
    intro N x hx
    have h1 : AdicCompletion.eval I R N (AdicCompletion.of I R x) = 0 :=
      (hk N _).1 ((hmem N _).1 hx)
    rw [AdicCompletion.eval_of] at h1
    have h4 : x ∈ (I ^ N • ⊤ : Submodule R R) := (Submodule.Quotient.mk_eq_zero _).1 h1
    rwa [smul_top_eq] at h4
  have h3 : ∀ N y, ∃ x, y - ψ x ∈ (I.map ψ) ^ N := by
    intro N y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R N (e y))
    refine ⟨x, ?_⟩
    have e1 : y - ψ x = e.symm (e y - AdicCompletion.of I R x) := by
      rw [map_sub, RingEquiv.symm_apply_apply]; rfl
    rw [e1, hmem, hk, map_sub, AdicCompletion.eval_of, ← hx]
    exact sub_self _
  have hfin : IsAdicComplete I R := core ψ I h2 h3 hc
  exact AdicCompletion.of_bijective_iff.2 hfin

end OMA.P344592

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344592.main) := by
  rintro ⟨R, _, _, I, ⟨e⟩, h⟩
  exact h (OMA.P344592.final I e)

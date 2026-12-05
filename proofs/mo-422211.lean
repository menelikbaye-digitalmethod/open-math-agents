import OMAStatements.S_mo_422211
import Mathlib

/-!
Disproof of the guess of MathOverflow 422211 at q = 11, n = 4: no element of the ideal
((1 - zeta)^4) of Z[zeta] has norm tr(x conj(x))/11 equal to 8.

Outline. Every x is an integer combination c_0 + c_1 zeta + ... + c_9 zeta^9 (power basis).
The trace form is tr(x conj(x)) = 11 (sum c_i^2) - (sum c_i)^2 (traces of the powers of zeta
from the matrix of the multiplication in the power basis). If x lies in ((1 - zeta)^4) then the
moments sum i^k c_i are divisible by 11 for k < 4 (the functional zeta^m -> m^k modulo 11 is well
defined and kills (1 - zeta)^4 zeta^m, a fourth finite difference of a polynomial of degree
less than 4). After subtracting (sum c_i)/11 from all eleven coefficients one gets an integer
vector of length 11 with sum 0, sum of squares 8 and moments divisible by 11; a kernel-checked
search shows that there is none.
-/

namespace OMA.P422211

open Polynomial OMA.S_mo_422211

/-- Depth-first search over the entries at the positions 0, ..., 6 (each in {-2, ..., 2}, pruned
when the sum of squares exceeds 8). At the leaf the entries at the positions 7, ..., 10 are
determined modulo 11 by the four congruences (sum and three moments; inverse Vandermonde matrix
modulo 11), hence determined, and the leaf is `true` when the total sum of squares is not 8. -/
def leaf (q s m1 m2 m3 : ℤ) : Bool :=
  !(q + ((1 * s + 0 * m1 + 1 * m2 + 2 * m3 + 2) % 11 - 2) * ((1 * s + 0 * m1 + 1 * m2 + 2 * m3 + 2) % 11 - 2)
    + ((7 * s + 4 * m1 + 2 * m2 + 5 * m3 + 2) % 11 - 2) * ((7 * s + 4 * m1 + 2 * m2 + 5 * m3 + 2) % 11 - 2)
    + ((6 * s + 4 * m1 + 4 * m2 + 6 * m3 + 2) % 11 - 2) * ((6 * s + 4 * m1 + 4 * m2 + 6 * m3 + 2) % 11 - 2)
    + ((7 * s + 3 * m1 + 4 * m2 + 9 * m3 + 2) % 11 - 2) * ((7 * s + 3 * m1 + 4 * m2 + 9 * m3 + 2) % 11 - 2)
    == 8)

/-- The search: `true` when no vector with the given prefix data has sum of squares 8, sum 0 and
moments divisible by 11. -/
def search : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, q, s, m1, m2, m3 => leaf q s m1 m2 m3
  | n + 1, i, q, s, m1, m2, m3 =>
      decide (8 < q) || ([-2, -1, 0, 1, 2] : List ℤ).all fun a =>
        search n (i + 1) (q + a * a) (s + a) (m1 + i * a) (m2 + i * i * a) (m3 + i * i * i * a)

/-- The property refuted by `search`: the list completes the prefix data to sum of squares 8,
sum 0 and the three moments divisible by 11. -/
def Bad : List ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop
  | [], _, q, s, m1, m2, m3 => q = 8 ∧ s = 0 ∧ m1 % 11 = 0 ∧ m2 % 11 = 0 ∧ m3 % 11 = 0
  | a :: l, i, q, s, m1, m2, m3 =>
      Bad l (i + 1) (q + a * a) (s + a) (m1 + i * a) (m2 + i * i * a) (m3 + i * i * i * a)

theorem Bad_le : ∀ (l : List ℤ) (i q s m1 m2 m3 : ℤ), Bad l i q s m1 m2 m3 → q ≤ 8 := by
  intro l
  induction l with
  | nil => intro i q s m1 m2 m3 h; exact le_of_eq h.1
  | cons a l ih =>
    intro i q s m1 m2 m3 h
    have := ih _ _ _ _ _ _ h
    nlinarith [mul_self_nonneg a]

theorem leaf_sound (q s m1 m2 m3 x7 x8 x9 x10 : ℤ) (hq : 0 ≤ q)
    (h : leaf q s m1 m2 m3 = true) : ¬ Bad [x7, x8, x9, x10] 7 q s m1 m2 m3 := by
  intro hb
  simp only [Bad] at hb
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have a7 : -2 ≤ x7 ∧ x7 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x8, mul_self_nonneg x9, mul_self_nonneg x10]
  have a8 : -2 ≤ x8 ∧ x8 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x7, mul_self_nonneg x9, mul_self_nonneg x10]
  have a9 : -2 ≤ x9 ∧ x9 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x7, mul_self_nonneg x8, mul_self_nonneg x10]
  have a10 : -2 ≤ x10 ∧ x10 ≤ 2 := by
    constructor <;> nlinarith [mul_self_nonneg x7, mul_self_nonneg x8, mul_self_nonneg x9]
  have e7 : x7 = (1 * s + 0 * m1 + 1 * m2 + 2 * m3 + 2) % 11 - 2 := by omega
  have e8 : x8 = (7 * s + 4 * m1 + 2 * m2 + 5 * m3 + 2) % 11 - 2 := by omega
  have e9 : x9 = (6 * s + 4 * m1 + 4 * m2 + 6 * m3 + 2) % 11 - 2 := by omega
  have e10 : x10 = (7 * s + 3 * m1 + 4 * m2 + 9 * m3 + 2) % 11 - 2 := by omega
  rw [leaf, ← e7, ← e8, ← e9, ← e10] at h
  simp [h1] at h

theorem search_sound : ∀ (l : List ℤ) (i q s m1 m2 m3 : ℤ), 0 ≤ q →
    search l.length i q s m1 m2 m3 = true → i + (l.length : ℤ) = 7 →
    ∀ x7 x8 x9 x10 : ℤ, ¬ Bad (l ++ [x7, x8, x9, x10]) i q s m1 m2 m3 := by
  intro l
  induction l with
  | nil =>
    intro i q s m1 m2 m3 hq hs hi x7 x8 x9 x10
    have hi7 : i = 7 := by simpa using hi
    subst hi7
    exact leaf_sound q s m1 m2 m3 x7 x8 x9 x10 hq hs
  | cons a l ih =>
    intro i q s m1 m2 m3 hq hs hi x7 x8 x9 x10 hb
    have hb' : Bad (l ++ [x7, x8, x9, x10]) (i + 1) (q + a * a) (s + a) (m1 + i * a)
        (m2 + i * i * a) (m3 + i * i * i * a) := hb
    have hle := Bad_le _ _ _ _ _ _ _ hb'
    have hq8 : q ≤ 8 := by nlinarith [mul_self_nonneg a]
    have ha1 : -2 ≤ a := by nlinarith
    have ha2 : a ≤ 2 := by nlinarith
    have hmem : a ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
      interval_cases a <;> simp
    simp only [List.length_cons, search, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
      at hs
    rcases hs with hs | hs
    · omega
    · refine ih _ _ _ _ _ _ (by nlinarith [mul_self_nonneg a]) (hs a hmem) ?_ x7 x8 x9 x10 hb'
      simp only [List.length_cons] at hi
      push_cast at hi
      linarith

theorem search_ok : search 7 0 0 0 0 0 0 = true := by decide +kernel

theorem search_final (L : List ℤ) (hL : L.length = 7) (x7 x8 x9 x10 : ℤ) :
    ¬ Bad (L ++ [x7, x8, x9, x10]) 0 0 0 0 0 0 := by
  have hsr : search L.length 0 0 0 0 0 0 = true := by
    rw [hL]
    exact search_ok
  exact search_sound L 0 0 0 0 0 0 le_rfl hsr (by rw [hL]; norm_num) x7 x8 x9 x10

theorem int_lemma (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ)
    (hn : 11 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2 + c5 ^ 2 + c6 ^ 2 + c7 ^ 2 + c8 ^ 2
      + c9 ^ 2) - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9) ^ 2 = 88)
    (h1 : (11 : ℤ) ∣ c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 + 6 * c6 + 7 * c7 + 8 * c8 + 9 * c9)
    (h2 : (11 : ℤ) ∣ c1 + 4 * c2 + 9 * c3 + 16 * c4 + 25 * c5 + 36 * c6 + 49 * c7 + 64 * c8
      + 81 * c9)
    (h3 : (11 : ℤ) ∣ c1 + 8 * c2 + 27 * c3 + 64 * c4 + 125 * c5 + 216 * c6 + 343 * c7 + 512 * c8
      + 729 * c9) : False := by
  have hs2 : ((11 : ℕ) : ℤ) ∣ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9) ^ 2 :=
    ⟨c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2 + c5 ^ 2 + c6 ^ 2 + c7 ^ 2 + c8 ^ 2 + c9 ^ 2 - 8,
      by push_cast; linarith⟩
  obtain ⟨u, hu⟩ := Int.Prime.dvd_pow' (by norm_num : Nat.Prime 11) hs2
  push_cast at hu
  have e1 : u * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9) = 11 * u * u := by
    rw [hu]; ring
  have e2 : (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9) ^ 2 = 121 * u * u := by
    rw [hu]; ring
  refine search_final [c0 - u, c1 - u, c2 - u, c3 - u, c4 - u, c5 - u, c6 - u] rfl
    (c7 - u) (c8 - u) (c9 - u) (-u) ?_
  simp only [List.cons_append, List.nil_append, Bad]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith [hn, e1, e2]
  · linarith
  · obtain ⟨w, hw⟩ := h1
    exact Int.emod_eq_zero_of_dvd ⟨w - 5 * u, by linarith⟩
  · obtain ⟨w, hw⟩ := h2
    exact Int.emod_eq_zero_of_dvd ⟨w - 35 * u, by linarith⟩
  · obtain ⟨w, hw⟩ := h3
    exact Int.emod_eq_zero_of_dvd ⟨w - 275 * u, by linarith⟩

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The ring `Z[zeta]` for `q = 11`. -/
abbrev R : Type := Zzeta 11

/-- The root of unity `zeta` for `q = 11`. -/
noncomputable abbrev z : R := zeta 11

theorem h0 : ∑ i ∈ Finset.range 11, z ^ i = 0 := by
  have h : AdjoinRoot.mk (cyclotomic 11 ℤ) (∑ i ∈ Finset.range 11, X ^ i) = 0 := by
    rw [← cyclotomic_prime ℤ 11]
    exact AdjoinRoot.mk_self
  simpa [map_sum, map_pow, AdjoinRoot.mk_X, zeta] using h

theorem h11 : z ^ 11 = 1 := by
  have h := geom_sum_mul z 11
  rw [h0, zero_mul] at h
  exact sub_eq_zero.mp h.symm

theorem hmonic : (cyclotomic 11 ℤ).Monic := cyclotomic.monic 11 ℤ

theorem hdeg : (cyclotomic 11 ℤ).natDegree = 10 := by
  rw [natDegree_cyclotomic, Nat.totient_prime (by norm_num)]

theorem hdim : (AdjoinRoot.powerBasis' hmonic).dim = 10 := by
  rw [AdjoinRoot.powerBasis'_dim, hdeg]

/-- The basis `1, zeta, ..., zeta^9`. -/
noncomputable def b : Module.Basis (Fin 10) ℤ R :=
  (AdjoinRoot.powerBasis' hmonic).basis.reindex (finCongr hdim)

theorem b_apply (i : Fin 10) : b i = z ^ (i : ℕ) := by
  simp [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, zeta]

theorem expand (x : R) : x = ∑ i, b.repr x i • z ^ (i : ℕ) := by
  conv_lhs => rw [← b.sum_repr x]
  simp [b_apply]

theorem z10 : z ^ 10 = -∑ i : Fin 10, b i := by
  have h := h0
  rw [Finset.sum_range_succ] at h
  simp only [b_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => z ^ i) 10]
  linear_combination h

theorem repr_pow (m : ℕ) (i : Fin 10) :
    b.repr (z ^ m) i = if m % 11 = 10 then -1 else if m % 11 = (i : ℕ) then 1 else 0 := by
  rw [pow_eq_pow_mod m h11]
  have hr : m % 11 < 11 := Nat.mod_lt _ (by norm_num)
  generalize m % 11 = r at hr ⊢
  by_cases h : r = 10
  · subst h
    rw [z10]
    simp [map_neg, map_sum, Finsupp.single_apply]
  · have hr' : r < 10 := by omega
    have e : z ^ r = b ⟨r, hr'⟩ := by rw [b_apply]
    rw [e, Module.Basis.repr_self]
    simp [h, Finsupp.single_apply, Fin.ext_iff]

theorem trace_eq (x : R) :
    Algebra.trace ℤ R x = ∑ i : Fin 10, b.repr (x * z ^ (i : ℕ)) i := by
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  simp [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, b_apply]

/-- The trace of `zeta^m`, as an explicit sum. -/
def g (m : ℕ) : ℤ :=
  ∑ i : Fin 10, if (m + (i : ℕ)) % 11 = 10 then -1 else if (m + (i : ℕ)) % 11 = (i : ℕ) then 1
    else 0

theorem trace_pow (m : ℕ) : Algebra.trace ℤ R (z ^ m) = g m := by
  rw [trace_eq]
  unfold g
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_add, repr_pow]

theorem g_val : ∀ i j : Fin 10,
    g ((i : ℕ) + 10 * (j : ℕ)) = (if i = j then 11 else 0) - 1 := by
  decide +kernel

theorem conj_root : eval₂ (Int.castRingHom R) (z ^ 10) (cyclotomic 11 ℤ) = 0 := by
  have key : ∀ p : ℤ[X], p = ∑ i ∈ Finset.range 11, X ^ i →
      eval₂ (Int.castRingHom R) (z ^ 10) p = 0 := by
    intro p hp
    rw [hp]
    have e : ∀ m, z ^ m = z ^ (m % 11) := fun m => pow_eq_pow_mod m h11
    have h := h0
    have e2 : ∀ k, (z ^ 10) ^ k = z ^ ((10 * k) % 11) := fun k => by
      rw [← pow_mul]
      exact e _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h ⊢
    norm_num at h ⊢
    rw [e2 2, e2 3, e2 4, e2 5, e2 6, e2 7, e2 8, e2 9, e2 10]
    norm_num
    linear_combination h
  exact key _ (cyclotomic_prime ℤ 11)

/-- Complex conjugation on `Z[zeta]`, `q = 11`. -/
noncomputable def cj : R →+* R := AdjoinRoot.lift (Int.castRingHom R) (z ^ 10) conj_root

theorem cj_z : cj z = z ^ 10 := by
  simp [cj, zeta]

theorem trace_form (x : R) :
    Algebra.trace ℤ R (x * cj x)
      = 11 * ∑ i, (b.repr x i) ^ 2 - (∑ i, b.repr x i) ^ 2 := by
  have hx := expand x
  generalize b.repr x = c at hx ⊢
  have hcx : cj x = ∑ j, c j • z ^ (10 * (j : ℕ)) := by
    rw [hx]
    simp [map_sum, cj_z, ← pow_mul]
  have hprod : x * cj x = ∑ i, ∑ j, (c i * c j) • z ^ ((i : ℕ) + 10 * (j : ℕ)) := by
    rw [hcx]
    nth_rewrite 1 [hx]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  rw [hprod]
  simp only [map_sum, map_zsmul, trace_pow, g_val, smul_eq_mul]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The `k`-th moment modulo 11 of the coefficient vector. -/
noncomputable def Mk (k : ℕ) : R →ₗ[ℤ] ZMod 11 :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => ∑ i : Fin 10, ((i : ℕ) : ZMod 11) ^ k * ((b.repr x i : ℤ) : ZMod 11)
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }

theorem Mk_apply (k : ℕ) (x : R) :
    Mk k x = ∑ i : Fin 10, ((i : ℕ) : ZMod 11) ^ k * ((b.repr x i : ℤ) : ZMod 11) := rfl

theorem mk_table : ∀ k : Fin 4, ∀ r : Fin 11,
    ∑ i : Fin 10, ((i : ℕ) : ZMod 11) ^ (k : ℕ)
      * (((if (r : ℕ) = 10 then -1 else if (r : ℕ) = (i : ℕ) then 1 else 0 : ℤ)) : ZMod 11)
      = ((r : ℕ) : ZMod 11) ^ (k : ℕ) := by
  decide +kernel

theorem Mk_pow (k : ℕ) (hk : k < 4) (m : ℕ) : Mk k (z ^ m) = (m : ZMod 11) ^ k := by
  rw [Mk_apply]
  simp only [repr_pow]
  have h := mk_table ⟨k, hk⟩ ⟨m % 11, Nat.mod_lt _ (by norm_num)⟩
  simp only at h
  rw [h, ZMod.natCast_mod]

theorem Mk_gen (k : ℕ) (hk : k < 4) (m : ℕ) : Mk k ((1 - z) ^ 4 * z ^ m) = 0 := by
  have e : (1 - z) ^ 4 * z ^ m = z ^ m - (4 : ℤ) • z ^ (m + 1) + (6 : ℤ) • z ^ (m + 2)
      - (4 : ℤ) • z ^ (m + 3) + z ^ (m + 4) := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [e]
  simp only [map_add, map_sub, map_zsmul, Mk_pow k hk]
  simp only [zsmul_eq_mul]
  push_cast
  interval_cases k <;> ring

theorem Mk_ideal (k : ℕ) (hk : k < 4) (x : R) (hx : x ∈ Ideal.span {(1 - z) ^ 4}) :
    Mk k x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [expand y, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, map_zsmul, mul_comm, Mk_gen k hk, smul_zero]

theorem moment_dvd (k : ℕ) (hk : k < 4) (x : R) (hx : x ∈ Ideal.span {(1 - z) ^ 4}) :
    (11 : ℤ) ∣ ∑ i : Fin 10, ((i : ℕ) : ℤ) ^ k * b.repr x i := by
  have h := Mk_ideal k hk x hx
  rw [Mk_apply] at h
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i : Fin 10, ((i : ℕ) : ℤ) ^ k * b.repr x i) 11).mp
    (by push_cast; exact h)
  exact_mod_cast h'

theorem sum10 (f : Fin 10 → ℤ) : ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩
    + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩
    + f ⟨8, by omega⟩ + f ⟨9, by omega⟩ := by
  rw [Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ]

theorem no_norm8 (x : R) (hx : x ∈ Ideal.span {(1 - z) ^ 4})
    (h : Algebra.trace ℤ R (x * cj x) = 88) : False := by
  rw [trace_form] at h
  have m1 := moment_dvd 1 (by norm_num) x hx
  have m2 := moment_dvd 2 (by norm_num) x hx
  have m3 := moment_dvd 3 (by norm_num) x hx
  generalize b.repr x = c at h m1 m2 m3
  simp only [sum10] at h m1 m2 m3
  norm_num at m1 m2 m3
  exact int_lemma _ _ _ _ _ _ _ _ _ _ h m1 m2 m3

end OMA.P422211

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422211.main) := by
  intro hmain
  have h := (hmain 11 (by norm_num) (by decide) 4 (by norm_num) (by norm_num) OMA.P422211.cj
    OMA.P422211.cj_z).1
  obtain ⟨x, hx, -, hn⟩ := h
  apply OMA.P422211.no_norm8 x hx
  unfold OMA.S_mo_422211.norm at hn
  have h2 : ((Algebra.trace ℤ (OMA.S_mo_422211.Zzeta 11) (x * OMA.P422211.cj x) : ℤ) : ℚ)
      = ((88 : ℤ) : ℚ) := by
    push_cast
    push_cast at hn
    linarith
  exact_mod_cast h2

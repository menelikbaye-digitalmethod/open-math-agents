import OMAStatements.S_oeis_a327551
import Mathlib

/-!
On the residues modulo `m = 2k+1` the shuffle is multiplication by `2` (`shuffle_eq`), so its
cycles are the fixed bottom card, the fixed residue `0`, and the orbits of `x ↦ 2x` on the
nonzero residues. This gives `shuffleCycles k = nonzeroCosets k + 2`.

For the second identity, let `K = GF(2^φ(m))` and `ζ ∈ K` a primitive `m`-th root of unity. The
monic irreducible factors of `X^m - 1` over `𝔽₂` are the minimal polynomials of the `ζ^i`
(`factors_eq`), and `minpoly (ζ^i) = minpoly (ζ^j)` exactly when `i` and `j` lie in the same orbit
of `x ↦ 2x` (`minpoly_eq_iff`):
* squaring does not change a minimal polynomial over `𝔽₂` (`minpoly_sq`);
* conversely, the orbit product `∏_{c ∈ O(i)} (X - ζ^c)` is fixed by Frobenius, hence has
  coefficients in `𝔽₂` (`orbit_poly`), so every root of `minpoly (ζ^i)` lies in `{ζ^c : c ∈ O(i)}`.
So `factorCount k` is the number of all orbits, `nonzeroCosets k + 1`.
-/

open Polynomial Finset

namespace OMA.P327551
open OMA.S_oeis_a327551

/-- Orbit of `x` under multiplication by `2`. -/
def orb (m : ℕ) (x : ZMod m) : Set (ZMod m) := Set.range (fun t : ℕ => (2 : ZMod m) ^ t * x)

lemma mem_orb_self (m : ℕ) (x : ZMod m) : x ∈ orb m x := ⟨0, by simp⟩

lemma orb_subset {m : ℕ} {x y : ZMod m} (h : y ∈ orb m x) : orb m y ⊆ orb m x := by
  obtain ⟨t, rfl⟩ := h
  rintro _ ⟨s, rfl⟩
  refine ⟨s + t, ?_⟩
  show (2 : ZMod m) ^ (s + t) * x = 2 ^ s * (2 ^ t * x)
  rw [pow_add, mul_assoc]

lemma card_image_congr {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : (s.image f).card = (s.image g).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.image_insert]
    have ih' := ih (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    have key : f a ∈ s.image f ↔ g a ∈ s.image g := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hya⟩
        exact ⟨y, hy, (h y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self a s)).mp hya⟩
      · rintro ⟨y, hy, hya⟩
        exact ⟨y, hy, (h y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self a s)).mpr hya⟩
    by_cases hf : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hf, Finset.insert_eq_of_mem (key.mp hf), ih']
    · rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem (fun hg => hf (key.mpr hg)),
        ih']

lemma card_orbits (m : ℕ) [NeZero m] [DecidableEq (Set (ZMod m))] :
    (Finset.univ.image (orb m)).card = ((Finset.univ.erase (0 : ZMod m)).image (orb m)).card + 1 := by
  rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod m)), Finset.image_insert,
    Finset.card_insert_of_notMem, Finset.erase_insert_eq_erase, Finset.erase_eq_of_notMem
      (Finset.notMem_erase _ _)]
  intro h
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
  have hx' : x ≠ 0 := Finset.ne_of_mem_erase hx
  have : x ∈ orb m 0 := hx0 ▸ mem_orb_self m x
  obtain ⟨t, ht⟩ := this
  exact hx' (by simpa using ht.symm)

/-! ### The shuffle is multiplication by `2` -/

lemma shuffle_eq (k : ℕ) : shuffle k = Option.map (fun i : Residue k => 2 * i) := by
  unfold shuffle
  congr 1
  funext i
  split_ifs with h
  · rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat]
  · have h2 : 2 * (i.val - (k + 1)) + 1 + (2 * k + 1) = 2 * i.val := by omega
    have : ((2 * (i.val - (k + 1)) + 1 : ℕ) : Residue k) + ((2 * k + 1 : ℕ) : Residue k) =
        ((2 * i.val : ℕ) : Residue k) := by
      rw [← Nat.cast_add, h2]
    rw [ZMod.natCast_self, add_zero] at this
    rw [this, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat]

lemma shuffle_iter (k t : ℕ) (x : Option (Residue k)) :
    (shuffle k)^[t] x = x.map (fun i => 2 ^ t * i) := by
  induction t generalizing x with
  | zero => cases x <;> simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, shuffle_eq, Option.map_map]
    congr 1
    funext i
    simp only [Function.comp, pow_succ]
    ring

lemma shuffleCycles_eq (k : ℕ) :
    shuffleCycles k = nonzeroCosets k + 2 := by
  classical
  have hn : nonzeroCosets k = ((Finset.univ.erase (0 : Residue k)).image (orb (2 * k + 1))).card := by
    unfold nonzeroCosets orb; convert rfl
  rw [hn, show ∀ a : ℕ, a + 2 = (a + 1) + 1 from fun a => rfl, ← card_orbits]
  unfold shuffleCycles
  have himg : (Finset.univ.image (fun x : Option (Residue k) =>
      Set.range (fun t : ℕ => (shuffle k)^[t] x))) =
      insert ({none} : Set (Option (Residue k)))
        ((Finset.univ : Finset (Residue k)).image (fun x => Set.image some (orb (2 * k + 1) x))) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | none => left; ext y; simp [shuffle_iter]
      | some i =>
        right; refine ⟨i, ?_⟩
        ext y
        simp only [orb, Set.mem_image, Set.mem_range, shuffle_iter, Option.map_some]
        constructor
        · rintro ⟨z, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, by ext y; simp [shuffle_iter]⟩
      · refine ⟨some i, ?_⟩
        ext y
        simp only [orb, Set.mem_image, Set.mem_range, shuffle_iter, Option.map_some]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  rw [himg, Finset.card_insert_of_notMem]
  · congr 1
    apply card_image_congr
    intro x _ y _
    exact (Set.image_injective.mpr (Option.some_injective _)).eq_iff
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    have : (none : Option (Residue k)) ∈ Set.image some (orb (2 * k + 1) x) := by
      rw [hx]; rfl
    obtain ⟨_, _, h'⟩ := this
    exact Option.some_ne_none _ h'


/-! ### Irreducible factors of `X^m - 1` over `𝔽₂` -/

section alg

variable {m : ℕ} [NeZero m]

/-- The field `GF(2^φ(m))`, which contains the `m`-th roots of unity when `m` is odd. -/
abbrev KF (m : ℕ) := GaloisField 2 (Nat.totient m)

lemma two_isUnit (hm : Odd m) : IsUnit (2 : ZMod m) := by
  have : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  exact (ZMod.isUnit_iff_coprime 2 m).mpr this

lemma exists_zeta (hm : Odd m) : ∃ ζ : KF m, IsPrimitiveRoot ζ m := by
  have hr : Nat.totient m ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have hcard : Nat.card (KF m) = 2 ^ Nat.totient m := GaloisField.card 2 _ hr
  have hcu : Nat.card (KF m)ˣ = 2 ^ Nat.totient m - 1 := by
    rw [Nat.card_units, hcard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (KF m)ˣ)
  have hdvd : m ∣ 2 ^ Nat.totient m - 1 := by
    have h := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp h.symm
  obtain ⟨c, hc⟩ := hdvd
  have hpos : 0 < 2 ^ Nat.totient m - 1 := by
    have : 2 ≤ 2 ^ Nat.totient m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.totient m := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hr)
    omega
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
  have hord : orderOf (g ^ c) = m := by
    rw [orderOf_pow_of_dvd hc0 (by rw [hg, hcu, hc]; exact dvd_mul_left c m), hg, hcu, hc,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)]
  refine ⟨((g ^ c : (KF m)ˣ) : KF m), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have h := IsPrimitiveRoot.orderOf (g ^ c)
  rw [hord] at h
  exact h

variable {ζ : KF m} (hζ : IsPrimitiveRoot ζ m)
include hζ

lemma zpow_inj {x y : ZMod m} (h : ζ ^ x.val = ζ ^ y.val) : x = y :=
  ZMod.val_injective m (hζ.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h)

lemma zpow_two_pow (t : ℕ) (x : ZMod m) : ζ ^ ((2 : ZMod m) ^ t * x).val = (ζ ^ x.val) ^ (2 ^ t) := by
  have e : (2 : ZMod m) ^ t * x = ((2 ^ t * x.val : ℕ) : ZMod m) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← pow_mul, mul_comm x.val, e, ZMod.val_natCast]
  have h := pow_mod_orderOf ζ (2 ^ t * x.val)
  rw [← hζ.eq_orderOf] at h
  exact h

lemma zpow_pow_m (x : ZMod m) : (ζ ^ x.val) ^ m = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

omit hζ in
lemma minpoly_sq (α : KF m) : minpoly (ZMod 2) (α ^ 2) = minpoly (ZMod 2) α := by
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  have h : aeval (α ^ 2) (minpoly (ZMod 2) α) = 0 := by
    rw [← expand_aeval, ZMod.expand_card, map_pow, minpoly.aeval, zero_pow two_ne_zero]
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h (minpoly.monic hint)).symm

omit hζ in
lemma minpoly_pow_two_pow (α : KF m) (t : ℕ) :
    minpoly (ZMod 2) (α ^ (2 ^ t)) = minpoly (ZMod 2) α := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, minpoly_sq, ih]

/-- The orbit product has coefficients in `𝔽₂`. -/
lemma orbit_poly (hm : Odd m) (x : ZMod m) [DecidablePred (· ∈ orb m x)] :
    ∃ P0 : (ZMod 2)[X], P0.map (algebraMap (ZMod 2) (KF m)) =
      ∏ c ∈ Finset.univ.filter (· ∈ orb m x), (X - C (ζ ^ c.val)) := by
  set S := Finset.univ.filter (· ∈ orb m x) with hS
  set P := ∏ c ∈ S, (X - C (ζ ^ c.val)) with hP
  have hu := two_isUnit hm
  have hinj : Function.Injective (fun c : ZMod m => 2 * c) := fun a b h => hu.mul_left_cancel h
  have himg : S.image (fun c : ZMod m => 2 * c) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
      rw [hS, Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨t, rfl⟩ := hc.2
      exact ⟨t + 1, by ring⟩
    · rw [Finset.card_image_of_injective _ hinj]
  have hfix : P.map (frobenius (KF m) 2) = P := by
    rw [hP, Polynomial.map_prod]
    conv_rhs => rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [Polynomial.map_sub, map_X, map_C, frobenius_def]
    congr 2
    have := zpow_two_pow hζ 1 c
    rw [pow_one, pow_one] at this
    exact this.symm
  have hcoeff : ∀ n, P.coeff n ∈ Set.range (algebraMap (ZMod 2) (KF m)) := by
    intro n
    have h := congrArg (fun Q => Polynomial.coeff Q n) hfix
    simp only [Polynomial.coeff_map, frobenius_def] at h
    have h2 : P.coeff n * (P.coeff n - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_two, h, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact ⟨0, by rw [h3, map_zero]⟩
    · exact ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h3).symm⟩
  have hl : P ∈ Polynomial.lifts (algebraMap (ZMod 2) (KF m)) :=
    (Polynomial.lifts_iff_coeff_lifts P).mpr hcoeff
  obtain ⟨P0, hP0⟩ := Polynomial.mem_lifts P |>.mp hl
  exact ⟨P0, hP0⟩

lemma minpoly_eq_iff (hm : Odd m) (x y : ZMod m) :
    minpoly (ZMod 2) (ζ ^ x.val) = minpoly (ZMod 2) (ζ ^ y.val) ↔ orb m x = orb m y := by
  classical
  constructor
  · -- if the minimal polynomials agree, `y` lies in the orbit of `x` (and symmetrically)
    have key : ∀ x y : ZMod m, minpoly (ZMod 2) (ζ ^ x.val) = minpoly (ZMod 2) (ζ ^ y.val) →
        y ∈ orb m x := by
      intro x y hxy
      obtain ⟨P0, hP0⟩ := orbit_poly hζ hm x
      have hx0 : aeval (ζ ^ x.val) P0 = 0 := by
        rw [aeval_def, ← eval_map, hP0, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orb_self m x⟩)
          (by simp)
      have hdvd : minpoly (ZMod 2) (ζ ^ x.val) ∣ P0 := minpoly.dvd _ _ hx0
      rw [hxy] at hdvd
      have hy0 : aeval (ζ ^ y.val) P0 = 0 := by
        obtain ⟨Q, hQ⟩ := hdvd
        rw [hQ, map_mul, minpoly.aeval, zero_mul]
      rw [aeval_def, ← eval_map, hP0, eval_prod, Finset.prod_eq_zero_iff] at hy0
      obtain ⟨c, hc, hc0⟩ := hy0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hc0
      rw [zpow_inj hζ hc0]
      exact (Finset.mem_filter.mp hc).2
    intro h
    exact Set.Subset.antisymm (orb_subset (key y x h.symm)) (orb_subset (key x y h))
  · intro h
    have hy : y ∈ orb m x := h ▸ mem_orb_self m y
    obtain ⟨t, rfl⟩ := hy
    rw [zpow_two_pow hζ, minpoly_pow_two_pow]

end alg


section final

variable {m : ℕ} [NeZero m]

open UniqueFactorizationMonoid

lemma monic_of_mem_factors {q f : (ZMod 2)[X]} (hq : q ∈ normalizedFactors f) : q.Monic := by
  have h1 := normalize_normalized_factor q hq
  have h0 : q ≠ 0 := fun h => zero_notMem_normalizedFactors f (h ▸ hq)
  rw [← h1]
  exact Polynomial.monic_normalize h0

lemma Xpow_ne_zero : ((X : (ZMod 2)[X]) ^ m - 1) ≠ 0 := by
  have := (monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne m)).ne_zero
  simpa using this

lemma minpoly_mem_factors {ζ : KF m} (hζ : IsPrimitiveRoot ζ m) (x : ZMod m) :
    minpoly (ZMod 2) (ζ ^ x.val) ∈ normalizedFactors ((X : (ZMod 2)[X]) ^ m - 1) := by
  have hint : IsIntegral (ZMod 2) (ζ ^ x.val) := Algebra.IsIntegral.isIntegral _
  have hdvd : minpoly (ZMod 2) (ζ ^ x.val) ∣ (X : (ZMod 2)[X]) ^ m - 1 := by
    apply minpoly.dvd
    simp [zpow_pow_m hζ x]
  obtain ⟨q, hq, hassoc⟩ :=
    exists_mem_normalizedFactors_of_dvd Xpow_ne_zero (minpoly.irreducible hint) hdvd
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic hint) (monic_of_mem_factors hq) hassoc]
  exact hq

lemma factor_is_minpoly {ζ : KF m} (hζ : IsPrimitiveRoot ζ m) (q : (ZMod 2)[X])
    (hq : q ∈ normalizedFactors ((X : (ZMod 2)[X]) ^ m - 1)) :
    ∃ x : ZMod m, minpoly (ZMod 2) (ζ ^ x.val) = q := by
  classical
  have hirr := irreducible_of_normalized_factor q hq
  have hqm : q.Monic := monic_of_mem_factors hq
  have hdvd := dvd_of_mem_normalizedFactors hq
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmapdvd : q.map (algebraMap (ZMod 2) (KF m)) ∣
      ∏ μ ∈ nthRootsFinset m (1 : KF m), (X - C μ) := by
    rw [← X_pow_sub_one_eq_prod hm0 hζ]
    have := Polynomial.map_dvd (algebraMap (ZMod 2) (KF m)) hdvd
    simpa using this
  have hne : q.map (algebraMap (ZMod 2) (KF m)) ≠ 0 :=
    Polynomial.map_ne_zero hirr.ne_zero
  have hnu : ¬ IsUnit (q.map (algebraMap (ZMod 2) (KF m))) := by
    intro hu
    have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_map] at h1
    exact (Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible hirr)).ne' h1
  obtain ⟨g, hg, hgd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  obtain ⟨μ, hμ, hgμ⟩ := (hg.prime.dvd_finsetProd_iff _).mp (dvd_trans hgd hmapdvd)
  have hassoc := hg.associated_of_dvd (irreducible_X_sub_C μ) hgμ
  have hroot : (X - C μ) ∣ q.map (algebraMap (ZMod 2) (KF m)) := dvd_trans hassoc.symm.dvd hgd
  rw [dvd_iff_isRoot] at hroot
  have haeval : aeval μ q = 0 := by rw [aeval_def, ← eval_map]; exact hroot
  have hμm : μ ^ m = 1 := (Polynomial.mem_nthRootsFinset hm0 1).mp hμ
  obtain ⟨i, hi, hiμ⟩ := hζ.eq_pow_of_pow_eq_one hμm
  refine ⟨(i : ZMod m), ?_⟩
  rw [ZMod.val_natCast_of_lt hi, hiμ]
  exact (minpoly.eq_of_irreducible_of_monic hirr haeval hqm).symm

theorem factor_count (hm : Odd m) [DecidableEq (Set (ZMod m))] :
    (normalizedFactors ((X : (ZMod 2)[X]) ^ m - 1)).toFinset.card =
      (Finset.univ.image (orb m)).card := by
  obtain ⟨ζ, hζ⟩ := exists_zeta hm
  have hset : (normalizedFactors ((X : (ZMod 2)[X]) ^ m - 1)).toFinset =
      Finset.univ.image (fun x : ZMod m => minpoly (ZMod 2) (ζ ^ x.val)) := by
    ext q
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hq; exact factor_is_minpoly hζ q hq
    · rintro ⟨x, rfl⟩; exact minpoly_mem_factors hζ x
  rw [hset]
  apply card_image_congr
  intro x _ y _
  exact minpoly_eq_iff hζ hm x y

end final

end OMA.P327551

open OMA.P327551 OMA.S_oeis_a327551 in
theorem OMA.solution : type_of% @OMA.S_oeis_a327551.main := by
  intro k
  have h1 := shuffleCycles_eq k
  refine ⟨h1, ?_⟩
  rw [h1]
  have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
  classical
  have hf : factorCount k = (Finset.univ.image (orb (2 * k + 1))).card := by
    unfold factorCount
    convert factor_count hodd
  have hn : nonzeroCosets k =
      ((Finset.univ.erase (0 : Residue k)).image (orb (2 * k + 1))).card := by
    unfold nonzeroCosets orb; convert rfl
  rw [hf, card_orbits, hn]

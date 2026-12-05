import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H1_R1
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Ring.Finset


/-!
The common generator order in this branch is prime. Its least prime factor
is an element order and exceeds n+1, while the order itself is below n squared.
Coordinates in that prime field identify the desired numbering with a
transversal of the multiplication table on the interval 1 through n.
The fully blocked condition survives the change of coordinates.

Sun's Remark 4.1(b) reports computations for n = 8 and cyclic orders
through 30. Ryser's formula verifies a single permanent residue for the power
d = 37. This gives an ordering for every eight-element set in each eligible
prime field, of order 11 through 61. Explicit orderings also settle (n,p) =
(10,13). In the remaining cases, the row permanent must vanish for every
positive power coprime to p - 1 whenever a suitable ordering fails to exist.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1


open Finset Matrix

/-- Dasgupta, Károlyi, Serra and Szegedy, *Transversals of additive Latin
squares*, Lemma 5. Reindexing one permanent sum suffices over any commutative ring. -/
theorem vandermonde_sum_det {K : Type*} [CommRing K] {n : ℕ} (a b : Fin n → K) :
    (∑ π : Equiv.Perm (Fin n), (vandermonde (fun i => b i * a (π i))).det) =
      (vandermonde b).det * (vandermonde a).permanent := by
  classical
  let A (π : Equiv.Perm (Fin n)) : K := ∏ i : Fin n, a (π i) ^ (i : ℕ)
  let B (τ : Equiv.Perm (Fin n)) : K :=
    ((Equiv.Perm.sign τ : ℤ) : K) * ∏ i : Fin n, b (τ i) ^ (i : ℕ)
  have hx (π : Equiv.Perm (Fin n)) :
      (vandermonde (fun i => b i * a (π i))).det = ∑ τ : Equiv.Perm (Fin n), B τ * A (π * τ) := by
    simp only [Matrix.det_apply', Matrix.vandermonde_apply, mul_pow, Finset.prod_mul_distrib,
      A, B, Equiv.Perm.mul_apply, mul_assoc]
  rw [show (vandermonde b).det = ∑ τ : Equiv.Perm (Fin n), B τ by
    simp only [Matrix.det_apply', Matrix.vandermonde_apply, B]]
  change _ = (∑ τ : Equiv.Perm (Fin n), B τ) * ∑ π : Equiv.Perm (Fin n), A π
  simp_rw [hx]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (B τ * ·) ((Group.mulRight_bijective τ).sum_comp A)

/-- Lemma 4 of Dasgupta–Károlyi–Serra–Szegedy. Rows may repeat. -/
theorem permanent_distinct_products {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (a b : Fin n → K) (ha : (vandermonde a).permanent ≠ 0) (hb : Function.Injective b) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => b (σ i) * a i) := by
  classical
  have hs : (∑ π : Equiv.Perm (Fin n), (vandermonde (fun i => b i * a (π i))).det) ≠ 0 := by
    rw [vandermonde_sum_det]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hb) ha
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hi := Matrix.det_vandermonde_ne_zero_iff.mp hπ
  refine ⟨π.symm, ?_⟩
  intro i j h
  apply π.symm.injective
  apply hi
  simpa using h

/-- Applying the power map to both lists preserves any proposed product equality.
Only injectivity on the indexed column values is needed for the powered list. -/
theorem permanent_distinct_products_pow {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (a b : Fin n → K) (d : ℕ) (ha : (vandermonde (fun i => a i ^ d)).permanent ≠ 0)
    (hb : Function.Injective (fun i => b i ^ d)) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => b (σ i) * a i) := by
  obtain ⟨σ, hσ⟩ := permanent_distinct_products (fun i => a i ^ d) (fun i => b i ^ d) ha hb
  refine ⟨σ, fun {i j} h => hσ ?_⟩
  simpa only [mul_pow] using congrArg (fun x : K => x ^ d) h

/-- The powered permanent criterion on a finite set, with its original elements as output. -/
theorem rainbow_of_permanent_pow {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (a : Fin n → K) (S : Finset K) (hn : S.card = n) (d : ℕ)
    (ha : (vandermonde (fun i => a i ^ d)).permanent ≠ 0)
    (hp : Set.InjOn (fun x : K => x ^ d) (S : Set K)) :
    ∃ b : Fin n → K, Function.Injective b ∧ Set.range b = (S : Set K) ∧
      Function.Injective (fun i => b i * a i) := by
  classical
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = n by
    simpa only [Fintype.card_coe] using hn)).symm
  let b (i : Fin n) : K := (e i).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.injective
  have hbp : Function.Injective (fun i => b i ^ d) :=
    fun i j h => hb (hp (e i).property (e j).property h)
  obtain ⟨σ, hs⟩ := permanent_distinct_products_pow a b d ha hbp
  refine ⟨fun i => b (σ i), hb.comp σ.injective, ?_, hs⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (e (σ i)).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨σ.symm i, by simp [b,hi]⟩

/-- A positive exponent coprime to the multiplicative group order also permutes the entire
prime field, including zero. -/
theorem prime_field_pow_injective {p d : ℕ} [hp : Fact p.Prime]
    (hd : 0 < d) (hc : (p - 1).Coprime d) :
    Function.Injective (fun z : ZMod p => z ^ d) := by
  have hcard : (Nat.card (ZMod p)ˣ).Coprime d := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  intro x y he
  by_cases hx : x = 0
  · subst x
    have hy : y ^ d = 0 := by simpa only [zero_pow hd.ne'] using he.symm
    exact (eq_zero_of_pow_eq_zero hy).symm
  by_cases hy : y = 0
  · subst y
    exact (hx (eq_zero_of_pow_eq_zero (n := d) (by simpa only [zero_pow hd.ne'] using he))).elim
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  have e : u ^ d = v ^ d := Units.ext (by
    simpa only [Units.val_pow_eq_pow_val, u, v, Units.val_mk0] using he)
  simpa only [u, v, Units.val_mk0] using congrArg Units.val (hcard.pow_left_bijective.injective e)

/-- A single nonvanishing twisted Vandermonde permanent suffices uniformly in the column set. -/
theorem rainbow_mod_prime_of_permanent_twist {p n : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (hn : S.card = n) (d : ℕ) (hd : 0 < d) (hc : (p - 1).Coprime d)
    (hper : (vandermonde (fun i : Fin n => (((i.val + 1 : ℕ) : ZMod p) ^ d))).permanent ≠ 0) :
    ∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (S : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p)) :=
  rainbow_of_permanent_pow _ S hn d hper (prime_field_pow_injective hd hc).injOn

/-- Ryser's permanent formula, with the subset indexing the excluded rows. -/
theorem permanent_ryser {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :
    M.permanent = ∑ t ∈ (univ : Finset ι).powerset,
      (-1 : ℤ) ^ t.card • ∏ j : ι, ∑ i ∈ tᶜ, M i j := by
  classical
  let avoid (r : ι) : Finset (ι → ι) := univ.filter (fun f => ∀ j, f j ≠ r)
  let weight (f : ι → ι) : R := ∏ j, M (f j) j
  have hsurj (f : ι → ι) :
      f ∈ (univ : Finset ι).inf (fun i => (avoid i)ᶜ) ↔ Function.Surjective f := by
    simp [Finset.mem_inf, avoid, Function.Surjective]
  have hper : M.permanent =
      ∑ f ∈ (univ : Finset ι).inf (fun i => (avoid i)ᶜ), weight f := by
    unfold Matrix.permanent
    refine Finset.sum_bij (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι))
      (fun σ _ => (hsurj _).2 σ.surjective) (fun _ _ _ _ h => Equiv.ext (congrFun h))
      (fun f hf => ?_) (fun _ _ => rfl)
    exact ⟨Equiv.ofBijective f ((hsurj f).1 hf).bijective_of_finite, mem_univ _, rfl⟩
  rw [hper, Finset.inclusion_exclusion_sum_inf_compl]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun z : R => (-1 : ℤ) ^ t.card • z) ?_
  have hinf : t.inf avoid = Fintype.piFinset (fun _ : ι => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, avoid, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_compl]
    exact ⟨fun h j hj => h (f j) hj j rfl, fun h i hi j e => h j (e.symm ▸ hi)⟩
  rw [hinf]
  exact Finset.sum_prod_piFinset _ (fun j i => M i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A single closed kernel calculation of a permanent residue. -/
theorem interval_eight_residue :
    (vandermonde (fun i : Fin 8 => ((i.val + 1 : ℕ) : ℤ) ^ 37)).permanent %
        558516101711461766587 = 209790766467061379051 := by
  rw [permanent_ryser]
  decide +kernel

private theorem zmod_ne_zero_of_remainder {p : ℕ} {z m r : ℤ}
    (hr : ¬ (p : ℤ) ∣ r) (hm : (p : ℤ) ∣ m) (hv : z % m = r) : (z : ZMod p) ≠ 0 := by
  intro h
  have hd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h
  have hdiff : (p : ℤ) ∣ z % m - z := hm.trans Int.dvd_emod_sub_self
  apply hr
  rw [← hv]
  simpa only [sub_add_cancel] using dvd_add hdiff hd

private theorem cast_interval_permanent {p n : ℕ} (d : ℕ) :
    (((vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ) ^ d)).permanent : ℤ) : ZMod p) =
      (vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ZMod p) ^ d)).permanent := by
  simp only [Matrix.permanent, vandermonde_apply, Int.cast_sum, Int.cast_prod,
    Int.cast_pow, Int.cast_natCast]

/-- One power map suffices for all fourteen primes in the order-eight range. The modulus
is their product, and the residue checks the integer permanent once for all of them. -/
theorem twist_order_eight {p : ℕ} [hp : Fact p.Prime] (hlo : 11 ≤ p) (hhi : p < 64) :
    (p - 1).Coprime 37 ∧
      (vandermonde (fun i : Fin 8 => ((i.val + 1 : ℕ) : ZMod p) ^ 37)).permanent ≠ 0 := by
  have hprimes : ∀ q : Fin 64, 11 ≤ q.val → q.val.Prime →
      (q.val - 1).Coprime 37 ∧
        (q.val : ℤ) ∣ 558516101711461766587 ∧ ¬ (q.val : ℤ) ∣ 209790766467061379051 := by
    decide +kernel
  obtain ⟨hc, hm, hr⟩ := hprimes ⟨p, hhi⟩ hlo hp.out
  refine ⟨hc, ?_⟩
  rw [← cast_interval_permanent]
  exact zmod_ne_zero_of_remainder hr hm interval_eight_residue

private theorem check13_ten :
    ∃ row13 : ℕ → Fin 10 → ZMod 13, ∀ t : ZMod 13, t ≠ 0 → t ≠ 1 →
      Function.Injective (row13 t.val) ∧
      (∀ i, row13 t.val i ≠ 0 ∧ row13 t.val i ≠ 1 ∧ row13 t.val i ≠ t) ∧
      Function.Injective (fun i : Fin 10 => row13 t.val i * ((i.val + 1 : ℕ) : ZMod 13)) := by
  let r : ℕ → Fin 10 → ZMod 13 := fun t =>
    match t with
    | 2 => ![3, 4, 5, 6, 9, 11, 7, 8, 12, 10]
    | 3 => ![2, 4, 6, 5, 8, 7, 9, 11, 12, 10]
    | 4 => ![2, 3, 6, 5, 8, 7, 9, 11, 12, 10]
    | 5 => ![2, 3, 4, 9, 8, 12, 6, 7, 11, 10]
    | 6 => ![2, 3, 4, 5, 8, 7, 9, 11, 12, 10]
    | 7 => ![2, 3, 4, 5, 8, 6, 9, 12, 11, 10]
    | 8 => ![2, 3, 4, 5, 6, 7, 9, 12, 11, 10]
    | 9 => ![2, 3, 4, 5, 6, 8, 10, 11, 7, 12]
    | 10 => ![2, 3, 4, 5, 7, 11, 8, 12, 9, 6]
    | 11 => ![2, 3, 4, 5, 8, 10, 9, 6, 12, 7]
    | 12 => ![2, 3, 4, 5, 8, 6, 9, 7, 11, 10]
    | _ => fun _ => 0
  refine ⟨r, ?_⟩
  dsimp only [r]
  decide +kernel

private theorem rainbow_two_omitted {n p : ℕ} (hp : p.Prime) (hsize : p = n + 3)
    (B : Finset (ZMod p)) (hc : B.card = n) (hz : 0 ∉ B) (cert :
    ∃ row : ℕ → Fin n → ZMod p, ∀ t : ZMod p, t ≠ 0 → t ≠ 1 →
      Function.Injective (row t.val) ∧
      (∀ i, row t.val i ≠ 0 ∧ row t.val i ≠ 1 ∧ row t.val i ≠ t) ∧
      Function.Injective (fun i : Fin n => row t.val i * ((i.val + 1 : ℕ) : ZMod p))) : (∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (B : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p))) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let M := (Finset.univ.erase (0 : ZMod p)) \ B
  have hsub : B ⊆ Finset.univ.erase 0 := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun h => hz (h ▸ ha), Finset.mem_univ _⟩
  have hmc : M.card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, hc]
    omega
  obtain ⟨u, v, huv, hm⟩ := Finset.card_eq_two.mp hmc
  have um : u ∈ M := by rw [hm]; simp
  have vm : v ∈ M := by rw [hm]; simp
  have u0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp um).1).1
  have v0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp vm).1).1
  have t1 : v / u ≠ 1 := by
    intro h
    exact huv.symm ((div_eq_one_iff_eq u0).mp h)
  obtain ⟨row, hchecked⟩ := cert
  obtain ⟨hinj, hrow, hprod⟩ := hchecked (v/u) (div_ne_zero v0 u0) t1
  let b := fun i : Fin n => u * row (v/u).val i
  have hb : Function.Injective b := fun _ _ h => hinj (mul_left_cancel₀ u0 h)
  have mem (i : Fin n) : b i ∈ B := by
    obtain ⟨h0,h1,ht⟩ := hrow i
    by_contra hn
    have hmem : b i ∈ M := Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨mul_ne_zero u0 h0, Finset.mem_univ _⟩, hn⟩
    rw [hm, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with he | he
    · exact h1 (by apply mul_left_cancel₀ u0; simpa [b] using he)
    · exact ht ((eq_div_iff u0).mpr (by simpa [b, mul_comm] using he))
  have him : Finset.univ.image b = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      exact mem i
    · rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin, hc]
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← him, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · intro i j h
    apply hprod
    apply mul_left_cancel₀ u0
    simpa only [b, mul_assoc] using h


private theorem rainbow_eight {n p : ℕ} [Fact p.Prime] (hn : n = 8)
    (hlo : n + 3 ≤ p) (hhi : p < n ^ 2) (B : Finset (ZMod p)) (hc : B.card = n) :
    ∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (B : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p)) := by
  subst n
  obtain ⟨hcop, hper⟩ := twist_order_eight (p := p) hlo hhi
  exact rainbow_mod_prime_of_permanent_twist B hc 37 (by decide) hcop hper

private theorem rainbow_thirteen_ten (B : Finset (ZMod 13)) (hc : B.card = 10)
    (hz : 0 ∉ B) : ∃ b : Fin 10 → ZMod 13, Function.Injective b ∧ Set.range b = (B : Set (ZMod 13)) ∧
      Function.Injective (fun i : Fin 10 => b i * ((i.val + 1 : ℕ) : ZMod 13)) :=
  rainbow_two_omitted (by decide : Nat.Prime 13) (by decide) B hc hz check13_ten

def H1 : Prop :=
  ∀ n p : ℕ, 9 ≤ n → n ≤ 16 → 13 ≤ p → (p = 13 → n ≠ 10) → p.Prime → n + 3 ≤ p → p < n ^ 2 →
    ∀ B : Finset (ZMod p), B.card = n → 0 ∉ B → 1 ∈ B →
      (∀ t ∈ B, ∃ s ∈ B, s ≠ t ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
        t * (n : ZMod p) = s * (k : ZMod p)) →
      (∀ d : ℕ, 0 < d → (p - 1).Coprime d →
        (Matrix.vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ZMod p) ^ d)).permanent = 0) →
      (∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (B : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p)))

def H2 : Prop :=
  ∀ n p : ℕ, 17 ≤ n → 13 ≤ p → p.Prime → n + 3 ≤ p → p < n ^ 2 →
    ∀ B : Finset (ZMod p), B.card = n → 0 ∉ B → 1 ∈ B →
      (∀ t ∈ B, ∃ s ∈ B, s ≠ t ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
        t * (n : ZMod p) = s * (k : ZMod p)) →
      (∀ d : ℕ, 0 < d → (p - 1).Coprime d →
        (Matrix.vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ZMod p) ^ d)).permanent = 0) →
      (∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (B : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p)))

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1.H1 := by
  classical
  intro hsmall hlarge n hn G _ _ hG A hA hblock hcls horder
  obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  let p := orderOf x
  obtain ⟨hlo,hhi⟩ := horder x hx
  change n + 3 ≤ p at hlo
  change p < n ^ 2 at hhi
  have hp : p.Prime := by
    have hq := Nat.minFac_prime (show p ≠ 1 by omega)
    have hqd : p.minFac ∣ orderOf x := Nat.minFac_dvd p
    have ho := orderOf_pow_orderOf_div (orderOf_pos x).ne' hqd
    have hh := hG (x ^ (p / p.minFac))
    rw [ho, Finset.mem_Icc] at hh
    have ht := hq.two_le
    have hlarge : n ≤ p.minFac := by omega
    by_contra hnp
    exact (not_le_of_gt hhi)
      ((Nat.pow_le_pow_left hlarge 2).trans (Nat.minFac_sq_le_self (by omega) hnp))
  letI : Fact p.Prime := ⟨hp⟩
  let f : ZMod p → G := fun t => x ^ t.val
  have hf : Function.Injective f := by
    intro s t heq
    change x ^ s.val = x ^ t.val at heq
    have he : s.val ≡ t.val [MOD p] := pow_eq_pow_iff_modEq.mp heq
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr he
  have pow_coord (t : ZMod p) (k : ℕ) : f (t * (k : ZMod p)) = (f t) ^ k := by
    change x ^ (t * (k : ZMod p)).val = (x ^ t.val) ^ k
    rw [← pow_mul, pow_eq_pow_iff_modEq]
    change _ ≡ _ [MOD p]
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    simp
  let B := Finset.univ.filter fun t : ZMod p => f t ∈ A
  have hB (t : ZMod p) : t ∈ B ↔ f t ∈ A := by simp [B]
  have him : B.image f = A := by
    ext a
    constructor
    · rintro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact (hB t).mp ht
    · intro ha
      have haC : a ∈ Subgroup.zpowers x := by
        rw [← hcls a ha x hx]
        exact Subgroup.mem_zpowers a
      rw [mem_zpowers_iff_mem_range_orderOf] at haC
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp haC
      have hak : f (k : ZMod p) = a := by
        simpa only [f, ZMod.val_natCast_of_lt (show k < p from Finset.mem_range.mp hk)] using he
      exact Finset.mem_image.mpr ⟨k, (hB _).mpr (by rw [hak]; exact ha), hak⟩
  have hcard : B.card = n := by
    rw [← hA, ← him, Finset.card_image_of_injective _ hf]
  have hzero : (0 : ZMod p) ∉ B := by
    intro hz
    have hone : (1 : G) ∈ A := by simpa [f] using (hB 0).mp hz
    have hl := (horder 1 hone).1
    rw [orderOf_one] at hl
    omega
  have hone : (1 : ZMod p) ∈ B := by
    apply (hB 1).mpr
    simpa [f, ZMod.val_one'' hp.ne_one] using hx
  have blocked (t : ZMod p) (ht : t ∈ B) :
      ∃ s ∈ B, s ≠ t ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ t * (n : ZMod p) = s * (k : ZMod p) := by
    obtain ⟨a, ha, hne, k, hk, hkn, he⟩ := hblock (f t) ((hB t).mp ht)
    rw [← him] at ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨s, hs, fun hst => hne (congrArg f hst), k, hk, hkn, hf ?_⟩
    simpa only [pow_coord] using he
  have hr : (∃ b : Fin n → ZMod p, Function.Injective b ∧ Set.range b = (B : Set (ZMod p)) ∧
      Function.Injective (fun i : Fin n => b i * ((i.val + 1 : ℕ) : ZMod p))) := by
    by_cases he8 : n = 8
    · exact rainbow_eight he8 hlo hhi B hcard
    have hn9 : 9 ≤ n := by omega
    have h13 : 13 ≤ p := by
      have hodd := hp.eq_two_or_odd
      omega
    by_contra hbad
    apply hbad
    have hzperm (d : ℕ) (hd : 0 < d) (hcop : (p - 1).Coprime d) :
        (Matrix.vandermonde (fun i : Fin n => ((i.val + 1 : ℕ) : ZMod p) ^ d)).permanent = 0 := by
      by_contra hper
      exact hbad (rainbow_mod_prime_of_permanent_twist B hcard d hd hcop hper)
    by_cases h16 : n ≤ 16
    · by_cases he : p = 13 ∧ n = 10
      · have small_pair (P N : ℕ) (hP : P = 13) (hN : N = 10) (S : Finset (ZMod P))
            (hs : S.card = N) (h0 : 0 ∉ S) : ∃ b : Fin N → ZMod P, Function.Injective b ∧
              Set.range b = (S : Set (ZMod P)) ∧
              Function.Injective (fun i : Fin N => b i * ((i.val + 1 : ℕ) : ZMod P)) := by
          subst P
          subst N
          exact rainbow_thirteen_ten S hs h0
        exact small_pair p n he.1 he.2 B hcard hzero
      · exact hsmall n p hn9 h16 h13 (fun hp hn => he ⟨hp, hn⟩) hp hlo hhi B hcard hzero hone blocked hzperm
    · exact hlarge n p (by omega) h13 hp hlo hhi B hcard hzero hone blocked hzperm
  obtain ⟨b, hb, hrange, hprods⟩ := hr
  refine ⟨fun i => f (b i), hf.comp hb, ?_, ?_⟩
  · change Set.range (f ∘ b) = _
    rw [Set.range_comp, hrange, ← him, Finset.coe_image]
  · intro i j heq
    apply hprods
    apply hf
    simpa only [pow_coord] using heq

end OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1


import OMAReductions.R_OeisA69191_conjecture_1_R1
import Mathlib

/-!
Full self-contained verification engine for OeisA69191.conjecture_1.R1.H1:
  Layer 1: Mod-p irreducibility lifts to Z[X] and Q[X]
  Layer 2: Krylov-Cayley-Hamilton characteristic polynomial identification
  Layer 3: Rabin irreducibility criterion over ZMod p
  Layer 4: Base-B Kronecker polynomial arithmetic + addition-chain Brent-Kung Rabin checker
  Layer 5: Ping-pong Hankel Kronecker Krylov checker + master theorem
-/

namespace PrimeMatrixIrred

open Matrix Polynomial

-- ============================================================================
-- Layer 1: Mod-p irreducibility lifts to Z[X] and Q[X]
-- ============================================================================

private lemma monic_irreducible_of_irreducible_map_zmod {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  refine ⟨fun hu => hirr.not_isUnit (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))), ?_⟩
  intro a b hab
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hf.leadingCoeff]
  have hua : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one b.leadingCoeff hlc
  have hub : IsUnit b.leadingCoeff := IsUnit.of_mul_eq_one_right a.leadingCoeff hlc
  have ha0 : (Int.castRingHom (ZMod p)) a.leadingCoeff ≠ 0 :=
    (hua.map (Int.castRingHom (ZMod p))).ne_zero
  have hb0 : (Int.castRingHom (ZMod p)) b.leadingCoeff ≠ 0 :=
    (hub.map (Int.castRingHom (ZMod p))).ne_zero
  have hda : (a.map (Int.castRingHom (ZMod p))).natDegree = a.natDegree :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact ha0))
  have hdb : (b.map (Int.castRingHom (ZMod p))).natDegree = b.natDegree :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hb0))
  have hmap : f.map (Int.castRingHom (ZMod p)) =
      a.map (Int.castRingHom (ZMod p)) * b.map (Int.castRingHom (ZMod p)) := by
    rw [hab, Polynomial.map_mul]
  rcases hirr.isUnit_or_isUnit hmap with h | h
  · left
    have hd0 : a.natDegree = 0 := by rw [← hda]; exact Polynomial.natDegree_eq_zero_of_isUnit h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hd0] using hua)
  · right
    have hd0 : b.natDegree = 0 := by rw [← hdb]; exact Polynomial.natDegree_eq_zero_of_isUnit h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hd0] using hub)

private lemma primeMatrix_map (R S : Type*) [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ) :
    (OeisA69191.primeMatrix R n).map φ = OeisA69191.primeMatrix S n := by
  ext i j
  simp only [Matrix.map_apply, OeisA69191.primeMatrix]
  split_ifs <;> simp

private lemma irreducible_primeMatrix_of_mod_prime {n p : ℕ} [Fact p.Prime]
    (hirr : Irreducible (OeisA69191.primeMatrix (ZMod p) n).charpoly) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  have hmod : (OeisA69191.primeMatrix ℤ n).charpoly.map (Int.castRingHom (ZMod p)) =
      (OeisA69191.primeMatrix (ZMod p) n).charpoly := by
    rw [← Matrix.charpoly_map, primeMatrix_map]
  have hirrZ : Irreducible (OeisA69191.primeMatrix ℤ n).charpoly :=
    monic_irreducible_of_irreducible_map_zmod (Matrix.charpoly_monic _) (hmod.symm ▸ hirr)
  have hq : (OeisA69191.primeMatrix ℤ n).charpoly.map (algebraMap ℤ ℚ) =
      (OeisA69191.primeMatrix ℚ n).charpoly := by
    rw [← Matrix.charpoly_map, primeMatrix_map]
  rw [← hq]
  exact ((Matrix.charpoly_monic _).isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hirrZ

-- ============================================================================
-- Layer 2: Krylov-Cayley-Hamilton characteristic polynomial identification
-- ============================================================================

private lemma charpoly_eq_of_irreducible_annihilates_vec {n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (g : (ZMod p)[X])
    (hg_monic : g.Monic) (hg_deg : g.natDegree = n) (hg_irr : Irreducible g)
    (v : Fin n → ZMod p) (hv : v ≠ 0) (hann : (Polynomial.aeval A g).mulVec v = 0) :
    A.charpoly = g := by
  set d := EuclideanDomain.gcd g A.charpoly
  have hd_ann : (Polynomial.aeval A d).mulVec v = 0 := by
    dsimp only [d]
    rw [EuclideanDomain.gcd_eq_gcd_ab g A.charpoly, mul_comm g, mul_comm A.charpoly,
      map_add, map_mul, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hann, Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero,
      add_zero]
  obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_left g A.charpoly
  have hnd : ¬ IsUnit d := by
    intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have h1 : (Polynomial.aeval A (1 : (ZMod p)[X])).mulVec v = 0 := by
      rw [← hu', mul_comm d u, map_mul, ← Matrix.mulVec_mulVec, hd_ann, Matrix.mulVec_zero]
    rw [map_one, Matrix.one_mulVec] at h1
    exact hv h1
  have ht_unit : IsUnit t := (hg_irr.isUnit_or_isUnit ht).resolve_left hnd
  have hg_dvd_d : g ∣ d := by
    obtain ⟨u, hu⟩ := ht_unit.exists_right_inv
    exact ⟨u, by rw [ht, mul_assoc, hu, mul_one]⟩
  obtain ⟨q, hq⟩ := hg_dvd_d.trans (EuclideanDomain.gcd_dvd_right g A.charpoly)
  have hcp_monic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hcp_deg : A.charpoly.natDegree = n := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hcp_monic.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have hmul := hg_monic.natDegree_mul' hq_ne
    rw [← hq, hcp_deg, hg_deg] at hmul
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [hcp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hq_one : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg Polynomial.C hq_lc
  rw [hq, hq_one, mul_one]

-- ============================================================================
-- Layer 3: Rabin irreducibility criterion over ZMod p
-- ============================================================================

private lemma dvd_of_pow_sub_one_dvd_pow_sub_one {p d n : ℕ} (hp : 2 ≤ p) (hd : 0 < d)
    (hdvd : p ^ d - 1 ∣ p ^ n - 1) : d ∣ n := by
  have hmod : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  set r := n % d
  have hr : r < d := Nat.mod_lt n hd
  have h1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ p ^ (d * (n / d)) := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
  have hsplit : p ^ n - 1 = p ^ r * (p ^ (d * (n / d)) - 1) + (p ^ r - 1) := by
    have hpow : (p : ℤ) ^ n = (p : ℤ) ^ r * (p : ℤ) ^ (d * (n / d)) := by
      rw [← pow_add, add_comm, ← hmod]
    zify [h2, h3, Nat.one_le_pow n p (by omega)]
    rw [hpow]
    ring
  have hdvd1 : p ^ d - 1 ∣ p ^ (d * (n / d)) - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right d (n / d))
  have hdvd_r : p ^ d - 1 ∣ p ^ r - 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd1 (p ^ r))).mp (hsplit ▸ hdvd)
  have hlt : p ^ r - 1 < p ^ d - 1 := by
    have : p ^ r < p ^ d := Nat.pow_lt_pow_right (by omega) hr
    omega
  have hr0 : p ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt
  have hr_eq : r = 0 := by
    by_contra hne
    have : 2 ≤ p ^ r := le_trans hp (Nat.le_self_pow hne p)
    omega
  exact Nat.dvd_of_mod_eq_zero hr_eq

private lemma pow_char_pow_eq_self_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) (c : ZMod p) :
    c ^ (p ^ k) = c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma irreducible_of_rabin {p n : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hn : 0 < n) (hg_monic : g.Monic) (hg_deg : g.natDegree = n)
    (hfrob : g ∣ Polynomial.X ^ (p ^ n) - Polynomial.X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime (Polynomial.X ^ (p ^ (n / q)) - Polynomial.X) g) :
    Irreducible g := by
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hg_nu : ¬ IsUnit g := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hnot
  obtain ⟨h, hh_irr, hh_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne
  have hh_ne : h ≠ 0 := hh_irr.ne_zero
  have hh_deg_pos : 0 < h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    have : IsUnit h := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc
        apply hh_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero]))
    exact hh_irr.not_isUnit this
  have hh_deg_le : h.natDegree ≤ n := by
    rw [← hg_deg]
    exact Polynomial.natDegree_le_of_dvd hh_dvd hg_ne
  have hh_deg_lt : h.natDegree < n := by
    rcases lt_or_eq_of_le hh_deg_le with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨c, hc⟩ := hh_dvd
      have hc_ne : c ≠ 0 := fun h0 => hg_ne (by rw [hc, h0, mul_zero])
      have hc_deg : c.natDegree = 0 := by
        have := Polynomial.natDegree_mul hh_ne hc_ne
        rw [← hc, hg_deg, heq] at this
        omega
      have hc_unit : IsUnit c := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hc_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, h0, map_zero])))
      exact hnot (hc ▸ (associated_mul_unit_right h c hc_unit).irreducible hh_irr)
  have : Fact (Irreducible h) := ⟨hh_irr⟩
  let K := AdjoinRoot h
  let pb := AdjoinRoot.powerBasis hh_ne
  have : Fintype K := Module.fintypeOfFintype (pb.basis)
  have hcardK : Fintype.card K = p ^ h.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim]
  let α : K := AdjoinRoot.root h
  have hα_frob : α ^ (p ^ n) = α := by
    have h0 : AdjoinRoot.mk h (Polynomial.X ^ (p ^ n) - Polynomial.X) = 0 :=
      (AdjoinRoot.mk_eq_zero).mpr (hh_dvd.trans hfrob)
    rw [← AdjoinRoot.aeval_eq, map_sub, map_pow, Polynomial.aeval_X] at h0
    exact sub_eq_zero.mp h0
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hall_frob : ∀ x : K, x ^ (p ^ n) = x := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, add_pow_char_pow, ih₁, ih₂]
    | monomial m c =>
      rw [Polynomial.aeval_monomial, mul_pow, ← map_pow, pow_char_pow_eq_self_zmod,
        ← pow_mul, mul_comm m, pow_mul, hα_frob]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hζ_ord : orderOf ζ = p ^ h.natDegree - 1 := by
    have := orderOf_eq_card_of_forall_mem_zpowers hζ
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardK] at this
    exact this
  have hζ_pow : ζ ^ (p ^ n - 1) = 1 := by
    apply Units.ext
    push_cast
    have hp1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hmul : (ζ : K) ^ (p ^ n - 1) * (ζ : K) = 1 * (ζ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, one_mul, hall_frob]
    exact mul_right_cancel₀ ζ.ne_zero hmul
  have hdvd_pow : p ^ h.natDegree - 1 ∣ p ^ n - 1 := by
    rw [← hζ_ord]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hd_dvd_n : h.natDegree ∣ n :=
    dvd_of_pow_sub_one_dvd_pow_sub_one (Fact.out : p.Prime).two_le hh_deg_pos hdvd_pow
  obtain ⟨m, hm⟩ := hd_dvd_n
  have hm_ne_one : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hm
    omega
  obtain ⟨q, hq_prime, hq_dvd_m⟩ := Nat.exists_prime_and_dvd hm_ne_one
  have hq_dvd_n : q ∣ n := hm ▸ dvd_mul_of_dvd_right hq_dvd_m h.natDegree
  have hd_dvd_div : h.natDegree ∣ n / q := by
    obtain ⟨t, ht⟩ := hq_dvd_m
    refine ⟨t, ?_⟩
    rw [hm, ht, ← mul_assoc, mul_comm h.natDegree q, mul_assoc,
      Nat.mul_div_right _ hq_prime.pos]
  have hα_div : α ^ (p ^ (n / q)) = α := by
    by_cases hα0 : α = 0
    · rw [hα0, zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne']
    · let u : Kˣ := Units.mk0 α hα0
      have hu_ord : orderOf u ∣ p ^ h.natDegree - 1 := by
        rw [← hcardK, ← Fintype.card_units]
        exact orderOf_dvd_card
      have hu_dvd : orderOf u ∣ p ^ (n / q) - 1 :=
        hu_ord.trans (Nat.pow_sub_one_dvd_pow_sub_one p hd_dvd_div)
      have hu_pow : u ^ (p ^ (n / q) - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hu_dvd
      have hu_val : α ^ (p ^ (n / q) - 1) = 1 := by
        simpa [u] using congrArg Units.val hu_pow
      have hp1 : 1 ≤ p ^ (n / q) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      calc α ^ (p ^ (n / q)) = α ^ (p ^ (n / q) - 1) * α := by
            rw [← pow_succ, Nat.sub_add_cancel hp1]
        _ = 1 * α := by rw [hu_val]
        _ = α := one_mul α
  have hh_dvd_div : h ∣ Polynomial.X ^ (p ^ (n / q)) - Polynomial.X := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_pow, Polynomial.aeval_X,
      hα_div, sub_self]
  exact hh_irr.not_isUnit ((hcop q hq_prime hq_dvd_n).isUnit_of_dvd' hh_dvd_div hh_dvd)

-- ============================================================================
-- Layer 4: Computational checker definitions (Kronecker base B = 2^52)
-- ============================================================================

def B : Nat := 4503599627370496
def B2 : Nat := B * B
def B3 : Nat := B2 * B
def primeMask280 : Nat := 0x8828208200a08a20020028a00a08220828028220008a28808220a20a08228828228a2b

def isPrimeLoop (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else isPrimeLoop p fuel (d + 1)

def isPrime (p : Nat) : Bool :=
  if p < 2 then false else isPrimeLoop p p 2

def stripFactor : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | fuel + 1, n, q => if n % q == 0 then stripFactor fuel (n / q) q else n

def checkCoversPrimes (n : Nat) (qs : List Nat) : Bool :=
  qs.all isPrime &&
  (qs.foldl (fun acc q => stripFactor 10 acc q) n == 1)

def mkPows4 : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | d + 1, cur, acc => mkPows4 d (cur * cur) (cur :: acc)

def mkUnpackPows : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | d + 1, curB, curP, acc => mkUnpackPows d (curB * curB) (curP * curP) ((curB, curP) :: acc)

def unpackDC : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (mB, mP) :: rest, x =>
    if x < mP then unpackDC rest x
    else unpackDC rest (x % mP) + unpackDC rest (x / mP) * mB

def modLimbs4 (p : Nat) : List Nat → Nat → Nat
  | [], x =>
    if x < B then x % p
    else
      let x0 := x % B
      let r1 := x / B
      if r1 < B then (x0 % p) + (r1 % p) * B
      else
        let x1 := r1 % B
        let r2 := r1 / B
        if r2 < B then (x0 % p) + (x1 % p) * B + (r2 % p) * B2
        else (x0 % p) + (x1 % p) * B + ((r2 % B) % p) * B2 + ((r2 / B) % p) * B3
  | m :: ms, x =>
    if x < m then modLimbs4 p ms x
    else modLimbs4 p ms (x % m) + modLimbs4 p ms (x / m) * m

def isZeroModLimbs4 (p : Nat) : List Nat → Nat → Bool
  | [], x =>
    if x < B then x % p == 0
    else
      let x0 := x % B
      if x0 % p != 0 then false
      else
        let r1 := x / B
        if r1 < B then r1 % p == 0
        else if (r1 % B) % p != 0 then false
        else
          let r2 := r1 / B
          if r2 < B then r2 % p == 0
          else (r2 % B) % p == 0 && (r2 / B) % p == 0
  | m :: ms, x =>
    if x < m then isZeroModLimbs4 p ms x
    else isZeroModLimbs4 p ms (x % m) && isZeroModLimbs4 p ms (x / m)

def mulMod (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg a b : Nat) : Option Nat :=
  let ab := a * b
  let negQ := modLimbs4 p pows4 (((ab / mN) * gInvNeg) / mNm1)
  let s := ab + negQ * gFull
  if isZeroModLimbs4 p pows4 (s / mN) then
    some (modLimbs4 p pows4 (s % mN))
  else
    none

def powModAux (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg : Nat) :
    Nat → Nat → Nat → Nat → Option Nat
  | 0, e, res, _ => if e == 0 then some res else none
  | fuel + 1, e, res, base =>
    if e == 0 then some res
    else
      let res' := if e % 2 == 1 then mulMod p pows4 mN mNm1 gFull gInvNeg res base else some res
      match res' with
      | none => none
      | some r =>
        let e' := e / 2
        if e' == 0 then some r
        else
          match mulMod p pows4 mN mNm1 gFull gInvNeg base base with
          | none => none
          | some b2 => powModAux p pows4 mN mNm1 gFull gInvNeg fuel e' r b2

def buildBaby (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg b : Nat) :
    Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, cur, acc => some (acc.reverse, cur)
  | k + 1, cur, acc =>
    match mulMod p pows4 mN mNm1 gFull gInvNeg cur b with
    | none => none
    | some nxt => buildBaby p pows4 mN mNm1 gFull gInvNeg b k nxt (cur :: acc)

def linComb (p : Nat) (pows4 : List Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => modLimbs4 p pows4 acc
  | blk, bi :: rest, acc =>
    if blk == 0 then modLimbs4 p pows4 acc
    else
      let ci := blk % B
      let acc' := if ci == 0 then acc else acc + ci * bi
      linComb p pows4 (blk / B) rest acc'

def hornerBlocks (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg bm : Nat)
    (baby : List Nat) (bM : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | k + 1, a, acc =>
    let mShift := bM ^ k
    let blk := a / mShift
    let aLo := a % mShift
    let cj := linComb p pows4 blk baby 0
    if acc == 0 then
      hornerBlocks p pows4 mN mNm1 gFull gInvNeg bm baby bM k aLo cj
    else
      match mulMod p pows4 mN mNm1 gFull gInvNeg acc bm with
      | none => none
      | some prod =>
        let acc' := modLimbs4 p pows4 (prod + cj)
        hornerBlocks p pows4 mN mNm1 gFull gInvNeg bm baby bM k aLo acc'

def composeMod (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg m nBlocks bM a b : Nat) :
    Option Nat :=
  match buildBaby p pows4 mN mNm1 gFull gInvNeg b (m - 1) b [1] with
  | none => none
  | some (baby, bm) =>
    hornerBlocks p pows4 mN mNm1 gFull gInvNeg bm baby bM nBlocks a 0

def lookupExp : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (e, f) :: rest, target => if e == target then some f else lookupExp rest target

def runChain (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg m nBlocks bM : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], tbl => some tbl
  | (e1, e2) :: rest, tbl =>
    match lookupExp tbl e1, lookupExp tbl e2 with
    | some f1, some f2 =>
      match composeMod p pows4 mN mNm1 gFull gInvNeg m nBlocks bM f1 f2 with
      | none => none
      | some f3 => runChain p pows4 mN mNm1 gFull gInvNeg m nBlocks bM rest ((e1 + e2, f3) :: tbl)
    | _, _ => none

def subX (p x : Nat) : Nat :=
  let c0 := x % B
  let hi := x / B
  let c1 := hi % B
  let rest := hi / B
  c0 + ((c1 + p - 1) % p) * B + rest * B2

def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

def ceilLog2 (n : Nat) : Nat := ceilLog2Aux 16 n

def mkPrimePolysGo : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, fwd, rev => (fwd, rev)
  | k + 1, bits, powB, fwd, rev =>
    let b := bits % 2
    mkPrimePolysGo k (bits / 2) (powB * B) (fwd + b * powB) (rev * B + b)

def mkPrimePolys (len : Nat) : Nat × Nat :=
  mkPrimePolysGo len (primeMask280 % (2 ^ len)) 1 0 0

def krylovLoop (p : Nat) (pows4 : List Nat) (mN mNm1 pFwd pRev : Nat) :
    Nat → Bool → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, accE, accO => (accE, accO)
  | k + 1, isEven, v, gRem, accE, accO =>
    let gk := gRem % B
    if isEven then
      let accE' := if gk == 0 then accE else accE + gk * v
      let vNext := modLimbs4 p pows4 (((pRev * v) / mNm1) % mN)
      krylovLoop p pows4 mN mNm1 pFwd pRev k false vNext (gRem / B) accE' accO
    else
      let accO' := if gk == 0 then accO else accO + gk * v
      let vNext := modLimbs4 p pows4 (((pFwd * v) / mNm1) % mN)
      krylovLoop p pows4 mN mNm1 pFwd pRev k true vNext (gRem / B) accE accO'

def checkAntiSumZero (p : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, aE, aO, mPow =>
    let loE := aE % B
    let hiO := aO / mPow
    if (loE + hiO) % p != 0 then false
    else checkAntiSumZero p k (aE / B) (aO % mPow) (mPow / B)

def checkKrylov (n p : Nat) (pows4 : List Nat) (mN mNm1 gFull : Nat) : Bool :=
  let (pFwd, pRev) := mkPrimePolys (2 * n - 1)
  let (accE, accO) := krylovLoop p pows4 mN mNm1 pFwd pRev (n + 1) true 1 gFull 0 0
  checkAntiSumZero p n accE accO mNm1

def checkAll (n p gP gInvP : Nat) (steps usP : List (Nat × Nat)) : Bool :=
  if 2 ≤ n && n ≤ 140 && isPrime p && (n + 2) * p * p ≤ B && 2 * n * p * p ≤ B then
    let pn := p ^ n
    if gP < pn && gInvP < pn then
      let d1 := ceilLog2 n
      let d4 := ceilLog2 ((n + 3) / 4)
      if n ≤ 2 ^ d1 && n ≤ 4 * 2 ^ d4 then
        let uPows := mkUnpackPows d1 B p []
        let pows4 := mkPows4 d4 (B2 * B2) []
        let mN := B ^ n
        let mNm1 := B ^ (n - 1)
        let gLo := unpackDC uPows gP
        let gFull := gLo + mN
        let gInvNeg := unpackDC uPows gInvP
        if checkKrylov n p pows4 mN mNm1 gFull then
          let m := Nat.sqrt n + 1
          let bM := B ^ m
          let nBlocks := (n + m - 1) / m
          if 1 ≤ m && m ≤ n && n ≤ nBlocks * m && m * p * p ≤ B then
            if checkCoversPrimes n (usP.map Prod.fst) then
              match powModAux p pows4 mN mNm1 gFull gInvNeg 16 p 1 B with
              | none => false
              | some h1 =>
                match runChain p pows4 mN mNm1 gFull gInvNeg m nBlocks bM steps [(1, h1)] with
                | none => false
                | some tbl =>
                  match lookupExp tbl n with
                  | none => false
                  | some xn =>
                    if xn == B then
                      usP.all fun (q, uP) =>
                        if uP < pn then
                          match lookupExp tbl (n / q) with
                          | none => false
                          | some xq =>
                            let u := unpackDC uPows uP
                            match mulMod p pows4 mN mNm1 gFull gInvNeg u (subX p xq) with
                            | none => false
                            | some r => r == 1
                        else false
                    else false
            else false
          else false
        else false
      else false
    else false
  else false

-- ============================================================================
-- Layer 4b: Primality and prime-factor coverage soundness
-- ============================================================================

private lemma isPrimeLoop_sound {p fuel d : ℕ} (h : isPrimeLoop p fuel d = true) :
    ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero => simp [isPrimeLoop] at h
  | succ fuel ih =>
    simp only [isPrimeLoop] at h
    by_cases hgt : d * d > p
    · intro k hdk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : p % d == 0
      · simp [hdvd] at h
      · simp only [hdvd, Bool.false_eq_true, ↓reduceIte] at h
        intro k hdk hkk hk_dvd
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact hdvd (by simp [Nat.dvd_iff_mod_eq_zero.mp hk_dvd])
        · exact ih h k (by omega) hkk hk_dvd

private lemma isPrime_sound {p : ℕ} (h : isPrime p = true) : p.Prime := by
  simp only [isPrime] at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    have hp2 : 2 ≤ p := by omega
    have hndvd := isPrimeLoop_sound h
    rw [Nat.prime_def]
    refine ⟨hp2, fun d hd => ?_⟩
    by_cases hd1 : d = 1
    · left; exact hd1
    by_cases hdp : d = p
    · right; exact hdp
    exfalso
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_ge2 : 2 ≤ d := by omega
    have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdp
    have hq_ge2 : 2 ≤ p / d := by
      have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd
      cases hq : p / d with
      | zero => rw [hq, mul_zero] at hmul; omega
      | succ m =>
        cases m with
        | zero => rw [hq] at hmul; simp at hmul; omega
        | succ _ => omega
    by_cases hle : d * d ≤ p
    · exact hndvd d hd_ge2 hle hd
    · have hq_dvd : p / d ∣ p := Nat.div_dvd_of_dvd hd
      have hq_le : (p / d) * (p / d) ≤ p := by
        have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd
        have hlt_qd : p / d < d := by nlinarith
        nlinarith
      exact hndvd (p / d) hq_ge2 hq_le hq_dvd

private lemma stripFactor_dvd {q₀ q fuel n : ℕ} (hq₀ : q₀.Prime) (hq : q.Prime) (hne : q₀ ≠ q)
    (hdvd : q₀ ∣ n) : q₀ ∣ stripFactor fuel n q := by
  induction fuel generalizing n with
  | zero => exact hdvd
  | succ fuel ih =>
    simp only [stripFactor]
    split_ifs with hmod
    · have hq_dvd : q ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      have hmul : q₀ ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hq_dvd]
      rcases hq₀.dvd_mul.mp hmul with h1 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq₀ hq).mp h1) hne
      · exact ih h2
    · exact hdvd

private lemma foldl_stripFactor_dvd {q₀ : ℕ} (hq₀ : q₀.Prime) (qs : List ℕ) (acc : ℕ)
    (hprimes : ∀ q ∈ qs, q.Prime) (hnotmem : q₀ ∉ qs) (hdvd : q₀ ∣ acc) :
    q₀ ∣ qs.foldl (fun a q => stripFactor 10 a q) acc := by
  induction qs generalizing acc with
  | nil => exact hdvd
  | cons q rest ih =>
    simp only [List.foldl_cons]
    have hqp : q.Prime := hprimes q (List.mem_cons_self ..)
    have hne : q₀ ≠ q := fun heq => hnotmem (heq ▸ List.mem_cons_self ..)
    have hnotmem' : q₀ ∉ rest := fun hm => hnotmem (List.mem_cons_of_mem q hm)
    have hprimes' : ∀ r ∈ rest, r.Prime := fun r hr => hprimes r (List.mem_cons_of_mem q hr)
    exact ih _ hprimes' hnotmem' (stripFactor_dvd hq₀ hqp hne hdvd)

private lemma checkCoversPrimes_sound {n : ℕ} {qs : List ℕ}
    (h : checkCoversPrimes n qs = true) : ∀ q, q.Prime → q ∣ n → q ∈ qs := by
  simp only [checkCoversPrimes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨hall, hfold⟩
  intro q hqp hdvd
  by_contra hnotmem
  have h1 : q ∣ qs.foldl (fun a r => stripFactor 10 a r) n :=
    foldl_stripFactor_dvd hqp qs n (fun r hr => isPrime_sound (hall r hr)) hnotmem hdvd
  rw [hfold] at h1
  exact hqp.not_dvd_one h1

-- ============================================================================
-- Layer 4c: Base-B Kronecker polynomial theory
-- ============================================================================

private lemma B_pos : 0 < B := by decide
private lemma B_gt_one : 1 < B := by decide

private noncomputable def toPolyNat : ℕ → ℕ → ℕ[X]
  | 0, _ => 0
  | k + 1, x => Polynomial.C (x % B) + Polynomial.X * toPolyNat k (x / B)

private noncomputable def toPolyZ (p k x : ℕ) : (ZMod p)[X] :=
  (toPolyNat k x).map (Nat.castRingHom (ZMod p))

private def LimbsBound (k M x : ℕ) : Prop :=
  x < B ^ k ∧ ∀ i, (toPolyNat k x).coeff i < M

private lemma coeff_toPolyNat (k x i : ℕ) :
    (toPolyNat k x).coeff i = if i < k then (x / B ^ i) % B else 0 := by
  induction k generalizing x i with
  | zero => simp [toPolyNat]
  | succ k ih =>
    cases i with
    | zero =>
      simp [toPolyNat]
    | succ i =>
      simp only [toPolyNat, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, Nat.succ_lt_succ_iff]
      split_ifs with h
      · rw [Nat.div_div_eq_div_mul, pow_succ']
      · rfl

private lemma coeff_toPolyZ (p k x i : ℕ) :
    (toPolyZ p k x).coeff i = if i < k then (((x / B ^ i) % B : ℕ) : ZMod p) else 0 := by
  rw [toPolyZ, Polynomial.coeff_map, coeff_toPolyNat]
  split_ifs <;> simp

private lemma toPolyNat_zero (k : ℕ) : toPolyNat k 0 = 0 := by
  ext i
  rw [coeff_toPolyNat]
  simp

private lemma toPolyZ_zero (p k : ℕ) : toPolyZ p k 0 = 0 := by
  simp [toPolyZ, toPolyNat_zero]

private lemma toPolyNat_eq_of_lt {k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (hx : x < B ^ k₁) :
    toPolyNat k₂ x = toPolyNat k₁ x := by
  ext i
  rw [coeff_toPolyNat, coeff_toPolyNat]
  split_ifs with h1 h2
  · rfl
  · have hpow : B ^ k₁ ≤ B ^ i := Nat.pow_le_pow_right B_pos (by omega)
    have hdiv : x / B ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hpow)
    simp [hdiv]
  · omega
  · rfl

private lemma toPolyZ_eq_of_lt {p k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (hx : x < B ^ k₁) :
    toPolyZ p k₂ x = toPolyZ p k₁ x := by
  simp only [toPolyZ, toPolyNat_eq_of_lt hle hx]

private lemma limbsBound_mono_k {k₁ k₂ M x : ℕ} (hle : k₁ ≤ k₂) (h : LimbsBound k₁ M x) :
    LimbsBound k₂ M x := by
  refine ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right B_pos hle), fun i => ?_⟩
  rw [toPolyNat_eq_of_lt hle h.1]
  exact h.2 i

private lemma limbsBound_mono_M {k M₁ M₂ x : ℕ} (hle : M₁ ≤ M₂) (h : LimbsBound k M₁ x) :
    LimbsBound k M₂ x :=
  ⟨h.1, fun i => lt_of_lt_of_le (h.2 i) hle⟩

private lemma eval_B_toPolyNat (k x : ℕ) : (toPolyNat k x).eval B = x % B ^ k := by
  induction k generalizing x with
  | zero => simp [toPolyNat, Nat.mod_one]
  | succ k ih =>
    simp only [toPolyNat, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih, pow_succ']
    have h1 : x % (B * B ^ k) = x % (B * B ^ k) % B + B * (x % (B * B ^ k) / B) :=
      (Nat.mod_add_div _ B).symm
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h1
    exact h1.symm

private lemma eval_B_toPolyNat_of_lt {k x : ℕ} (hx : x < B ^ k) :
    (toPolyNat k x).eval B = x := by
  rw [eval_B_toPolyNat, Nat.mod_eq_of_lt hx]

private lemma eval_B_lt_pow {k : ℕ} {P : ℕ[X]} (hcoeff : ∀ i, P.coeff i < B)
    (hdeg : ∀ i ≥ k, P.coeff i = 0) : P.eval B < B ^ k := by
  induction k generalizing P with
  | zero =>
    have hP0 : P = 0 := by ext i; exact hdeg i (Nat.zero_le _)
    simp [hP0]
  | succ k ih =>
    have hdecomp : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
      ext i
      cases i with
      | zero => simp
      | succ i => simp [Polynomial.coeff_divX]
    have hdivX_lt : P.divX.eval B < B ^ k :=
      ih (fun i => by simpa [Polynomial.coeff_divX] using hcoeff (i + 1))
         (fun i hi => by simpa [Polynomial.coeff_divX] using hdeg (i + 1) (by omega))
    have hc0 : P.coeff 0 < B := hcoeff 0
    have heval : P.eval B = P.coeff 0 + B * P.divX.eval B := by
      conv_lhs => rw [hdecomp]
      simp
    rw [heval, pow_succ']
    have : B * P.divX.eval B + B ≤ B * B ^ k := by
      have : P.divX.eval B + 1 ≤ B ^ k := hdivX_lt
      nlinarith
    omega

private lemma toPolyNat_eval_B_eq {k : ℕ} {P : ℕ[X]} (hcoeff : ∀ i, P.coeff i < B)
    (hdeg : ∀ i ≥ k, P.coeff i = 0) : toPolyNat k (P.eval B) = P := by
  induction k generalizing P with
  | zero =>
    have hP0 : P = 0 := by ext i; exact hdeg i (Nat.zero_le _)
    simp [hP0, toPolyNat]
  | succ k ih =>
    have hdecomp : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
      ext i
      cases i with
      | zero => simp
      | succ i => simp [Polynomial.coeff_divX]
    have heval : P.eval B = P.coeff 0 + B * P.divX.eval B := by
      conv_lhs => rw [hdecomp]
      simp
    have hc0 : P.coeff 0 < B := hcoeff 0
    have hmod : P.eval B % B = P.coeff 0 := by
      rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
    have hdiv : P.eval B / B = P.divX.eval B := by
      rw [heval, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hc0, zero_add]
    rw [toPolyNat, hmod, hdiv]
    rw [ih (fun i => by simpa [Polynomial.coeff_divX] using hcoeff (i + 1))
           (fun i hi => by simpa [Polynomial.coeff_divX] using hdeg (i + 1) (by omega))]
    exact hdecomp.symm

private lemma limbsBound_of_poly {k M : ℕ} {P : ℕ[X]} (hM : M ≤ B)
    (hcoeff : ∀ i, P.coeff i < M) (hdeg : ∀ i ≥ k, P.coeff i = 0) :
    LimbsBound k M (P.eval B) ∧ toPolyNat k (P.eval B) = P := by
  have hB : ∀ i, P.coeff i < B := fun i => lt_of_lt_of_le (hcoeff i) hM
  have hto : toPolyNat k (P.eval B) = P := toPolyNat_eval_B_eq hB hdeg
  refine ⟨⟨eval_B_lt_pow hB hdeg, fun i => ?_⟩, hto⟩
  rw [hto]
  exact hcoeff i

private lemma toPolyNat_split (k₁ k₂ x : ℕ) :
    toPolyNat (k₁ + k₂) x =
      toPolyNat k₁ (x % B ^ k₁) + Polynomial.X ^ k₁ * toPolyNat k₂ (x / B ^ k₁) := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_toPolyNat, coeff_toPolyNat,
    coeff_toPolyNat]
  by_cases hi : i < k₁
  · have hi2 : i < k₁ + k₂ := by omega
    have hnot : ¬ k₁ ≤ i := by omega
    simp only [hi, hi2, hnot, ↓reduceIte, add_zero]
    have hdvd : B ^ (i + 1) ∣ B ^ k₁ := Nat.pow_dvd_pow B (by omega)
    obtain ⟨t, ht⟩ := hdvd
    have hmod_div : (x % B ^ k₁) / B ^ i % B = (x / B ^ i) % B := by
      have h1 : B ^ k₁ = B ^ i * (B * t) := by rw [ht, pow_succ, mul_assoc]
      rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    exact hmod_div.symm
  · have hle : k₁ ≤ i := by omega
    simp only [hi, hle, ↓reduceIte, zero_add]
    by_cases hi2 : i < k₁ + k₂
    · have hi3 : i - k₁ < k₂ := by omega
      simp only [hi2, hi3, ↓reduceIte]
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hle]
    · have hi3 : ¬ i - k₁ < k₂ := by omega
      simp only [hi2, hi3, ↓reduceIte]

private lemma toPolyZ_split (p k₁ k₂ x : ℕ) :
    toPolyZ p (k₁ + k₂) x =
      toPolyZ p k₁ (x % B ^ k₁) + Polynomial.X ^ k₁ * toPolyZ p k₂ (x / B ^ k₁) := by
  simp only [toPolyZ, toPolyNat_split, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma limbsBound_mod {k₁ k₂ M x : ℕ} (h : LimbsBound (k₁ + k₂) M x) :
    LimbsBound k₁ M (x % B ^ k₁) := by
  refine ⟨Nat.mod_lt _ (pow_pos B_pos k₁), fun i => ?_⟩
  have hsp := congrArg (fun P => P.coeff i) (toPolyNat_split k₁ k₂ x)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hsp
  by_cases hi : i < k₁
  · have hnot : ¬ k₁ ≤ i := by omega
    simp only [hnot, ↓reduceIte, add_zero] at hsp
    rw [← hsp]
    exact h.2 i
  · rw [coeff_toPolyNat]
    simp only [hi, ↓reduceIte]
    exact lt_of_le_of_lt (Nat.zero_le _) (h.2 0)

private lemma limbsBound_div {k₁ k₂ M x : ℕ} (h : LimbsBound (k₁ + k₂) M x) :
    LimbsBound k₂ M (x / B ^ k₁) := by
  refine ⟨by rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos k₁), ← pow_add, add_comm]; exact h.1, fun i => ?_⟩
  have hsp := congrArg (fun P => P.coeff (k₁ + i)) (toPolyNat_split k₁ k₂ x)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_toPolyNat k₁] at hsp
  have hnot : ¬ k₁ + i < k₁ := by omega
  have hle : k₁ ≤ k₁ + i := by omega
  simp only [hnot, hle, ↓reduceIte, zero_add, Nat.add_sub_cancel_left] at hsp
  rw [← hsp]
  exact h.2 (k₁ + i)

private lemma toPolyNat_add {k M₁ M₂ a b : ℕ}
    (ha : LimbsBound k M₁ a) (hb : LimbsBound k M₂ b) (hM : M₁ + M₂ ≤ B) :
    LimbsBound k (M₁ + M₂) (a + b) ∧ toPolyNat k (a + b) = toPolyNat k a + toPolyNat k b := by
  set P := toPolyNat k a + toPolyNat k b
  have heval : P.eval B = a + b := by
    simp [P, eval_B_toPolyNat_of_lt ha.1, eval_B_toPolyNat_of_lt hb.1]
  have hcoeff : ∀ i, P.coeff i < M₁ + M₂ := fun i => by
    simp only [P, Polynomial.coeff_add]
    exact Nat.add_lt_add (ha.2 i) (hb.2 i)
  have hdeg : ∀ i ≥ k, P.coeff i = 0 := fun i hi => by
    simp [P, coeff_toPolyNat, Nat.not_lt.mpr hi]
  simpa only [heval] using limbsBound_of_poly hM hcoeff hdeg

private lemma toPolyNat_mul_aux {k₁ k₂ M₁ M₂ a b : ℕ}
    (ha : LimbsBound k₁ M₁ a) (hb : LimbsBound k₂ M₂ b)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hM : k₁ * M₁ * M₂ ≤ B) :
    LimbsBound (k₁ + k₂ - 1) (k₁ * M₁ * M₂) (a * b) ∧
    toPolyNat (k₁ + k₂ - 1) (a * b) = toPolyNat k₁ a * toPolyNat k₂ b := by
  set P := toPolyNat k₁ a * toPolyNat k₂ b
  have heval : P.eval B = a * b := by
    simp [P, eval_B_toPolyNat_of_lt ha.1, eval_B_toPolyNat_of_lt hb.1]
  have hM₁_pos : 0 < M₁ := lt_of_le_of_lt (Nat.zero_le _) (ha.2 0)
  have hM₂_pos : 0 < M₂ := lt_of_le_of_lt (Nat.zero_le _) (hb.2 0)
  have hcoeff : ∀ i, P.coeff i < k₁ * M₁ * M₂ := by
    intro i
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s => (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff s)]
    have hsum_le : ∑ r ∈ Finset.range (i + 1),
          (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff (i - r) ≤
        ∑ _r ∈ Finset.range k₁, (M₁ - 1) * (M₂ - 1) := by
      calc ∑ r ∈ Finset.range (i + 1),
              (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff (i - r)
          = ∑ r ∈ Finset.range (min (i + 1) k₁),
              (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff (i - r) := by
            symm
            apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))
            intro r hr hnot
            rw [Finset.mem_range] at hr hnot
            have hge : ¬ r < k₁ := by omega
            simp [coeff_toPolyNat, hge]
        _ ≤ ∑ _r ∈ Finset.range (min (i + 1) k₁), (M₁ - 1) * (M₂ - 1) := by
            apply Finset.sum_le_sum
            intro r _
            exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (ha.2 r)) (Nat.le_sub_one_of_lt (hb.2 (i - r)))
        _ ≤ ∑ _r ∈ Finset.range k₁, (M₁ - 1) * (M₂ - 1) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.min_le_right _ _))
    have hlt : k₁ * ((M₁ - 1) * (M₂ - 1)) < k₁ * M₁ * M₂ := by
      have h1 : (M₁ - 1) * (M₂ - 1) < M₁ * M₂ := by
        have h1a : M₁ - 1 < M₁ := by omega
        have h2a : M₂ - 1 < M₂ := by omega
        calc (M₁ - 1) * (M₂ - 1) ≤ (M₁ - 1) * M₂ := Nat.mul_le_mul_left _ (Nat.le_of_lt h2a)
          _ < M₁ * M₂ := Nat.mul_lt_mul_of_pos_right h1a hM₂_pos
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left h1 hk₁
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
    exact lt_of_le_of_lt hsum_le hlt
  have hdeg : ∀ i ≥ k₁ + k₂ - 1, P.coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s => (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff s)]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_range] at hr
    by_cases h1 : r < k₁
    · have h2 : ¬ i - r < k₂ := by omega
      simp [coeff_toPolyNat k₂, h2]
    · simp [coeff_toPolyNat k₁, h1]
  simpa only [heval] using limbsBound_of_poly hM hcoeff hdeg

private lemma toPolyNat_scalar_mul {k M₁ M₂ c b : ℕ}
    (hc : c < M₁) (hb : LimbsBound k M₂ b) (hM : M₁ * M₂ ≤ B) :
    LimbsBound k (M₁ * M₂) (c * b) ∧ toPolyNat k (c * b) = Polynomial.C c * toPolyNat k b := by
  set P := Polynomial.C c * toPolyNat k b
  have heval : P.eval B = c * b := by
    simp [P, eval_B_toPolyNat_of_lt hb.1]
  have hM₂_pos : 0 < M₂ := lt_of_le_of_lt (Nat.zero_le _) (hb.2 0)
  have hcoeff : ∀ i, P.coeff i < M₁ * M₂ := fun i => by
    rw [Polynomial.coeff_C_mul]
    have h1 : c ≤ M₁ - 1 := Nat.le_sub_one_of_lt hc
    have h2 : (toPolyNat k b).coeff i < M₂ := hb.2 i
    calc c * (toPolyNat k b).coeff i ≤ (M₁ - 1) * (toPolyNat k b).coeff i := Nat.mul_le_mul_right _ h1
      _ < (M₁ - 1) * M₂ + M₂ := by
        have : (M₁ - 1) * (toPolyNat k b).coeff i ≤ (M₁ - 1) * M₂ := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
        omega
      _ = M₁ * M₂ := by
        have hM₁_pos : 1 ≤ M₁ := by omega
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left M₂ hM₁_pos)]
  have hdeg : ∀ i ≥ k, P.coeff i = 0 := fun i hi => by
    simp [P, coeff_toPolyNat, Nat.not_lt.mpr hi]
  simpa only [heval] using limbsBound_of_poly hM hcoeff hdeg

private lemma toPolyZ_one {p k : ℕ} (hk : 0 < k) : toPolyZ p k 1 = 1 := by
  ext i
  rw [coeff_toPolyZ, Polynomial.coeff_one]
  cases i with
  | zero => simp [hk, Nat.mod_eq_of_lt B_gt_one]
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with h
    · have : 1 / B ^ (i + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le B_gt_one (Nat.le_self_pow (by omega) B))
      simp [this]
    · rfl

private lemma limbsBound_one {k M : ℕ} (hk : 0 < k) (hM : 1 < M) : LimbsBound k M 1 := by
  refine ⟨lt_of_lt_of_le B_gt_one (Nat.le_self_pow (by omega) B), fun i => ?_⟩
  rw [coeff_toPolyNat]
  cases i with
  | zero => simp [hk, Nat.mod_eq_of_lt B_gt_one, hM]
  | succ i =>
    split_ifs with h
    · have : 1 / B ^ (i + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le B_gt_one (Nat.le_self_pow (by omega) B))
      simp [this]; omega
    · omega

private lemma toPolyZ_X {p k : ℕ} (hk : 2 ≤ k) : toPolyZ p k B = Polynomial.X := by
  ext i
  rw [coeff_toPolyZ, Polynomial.coeff_X]
  match i with
  | 0 => simp [show 0 < k by omega]
  | 1 => simp [show 1 < k by omega, Nat.div_self B_pos, Nat.mod_eq_of_lt B_gt_one]
  | i + 2 =>
    have hne : (1 : ℕ) ≠ i + 2 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs with h
    · have hpow : B < B ^ (i + 2) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ < B ^ (i + 2) := Nat.pow_lt_pow_right B_gt_one (by omega)
      simp [Nat.div_eq_of_lt hpow]
    · rfl

private lemma limbsBound_X {k M : ℕ} (hk : 2 ≤ k) (hM : 1 < M) : LimbsBound k M B := by
  refine ⟨by
    calc B = B ^ 1 := (pow_one B).symm
      _ < B ^ k := Nat.pow_lt_pow_right B_gt_one (by omega), fun i => ?_⟩
  rw [coeff_toPolyNat]
  match i with
  | 0 => simp [show 0 < k by omega]; omega
  | 1 => simp [show 1 < k by omega, Nat.div_self B_pos, Nat.mod_eq_of_lt B_gt_one, hM]
  | i + 2 =>
    split_ifs with h
    · have hpow : B < B ^ (i + 2) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ < B ^ (i + 2) := Nat.pow_lt_pow_right B_gt_one (by omega)
      simp [Nat.div_eq_of_lt hpow]; omega
    · omega

-- ============================================================================
-- Layer 4d: unpackDC, modLimbs4, isZeroModLimbs4, subX soundness
-- ============================================================================

private inductive UnpackPowsValid (p : ℕ) : ℕ → List (Nat × Nat) → Prop
  | nil : UnpackPowsValid p 1 []
  | cons {w : ℕ} {rest : List (Nat × Nat)} :
      UnpackPowsValid p w rest → UnpackPowsValid p (w + w) ((B ^ w, p ^ w) :: rest)

private lemma mkUnpackPows_valid (p d : ℕ) :
    ∀ k acc, UnpackPowsValid p (2 ^ k) acc →
      UnpackPowsValid p (2 ^ (d + k)) (mkUnpackPows d (B ^ (2 ^ k)) (p ^ (2 ^ k)) acc) := by
  induction d with
  | zero =>
    intro k acc h
    simpa [mkUnpackPows] using h
  | succ d ih =>
    intro k acc h
    simp only [mkUnpackPows]
    have hB : B ^ 2 ^ k * B ^ 2 ^ k = B ^ 2 ^ (k + 1) := by
      rw [← pow_add, pow_succ, mul_two]
    have hP : p ^ 2 ^ k * p ^ 2 ^ k = p ^ 2 ^ (k + 1) := by
      rw [← pow_add, pow_succ, mul_two]
    rw [hB, hP]
    have hcons : UnpackPowsValid p (2 ^ (k + 1)) ((B ^ 2 ^ k, p ^ 2 ^ k) :: acc) := by
      have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_two]
      rw [← this]
      exact UnpackPowsValid.cons h
    have hstep := ih (k + 1) ((B ^ 2 ^ k, p ^ 2 ^ k) :: acc) hcons
    have heq : d + (k + 1) = d + 1 + k := by omega
    rwa [heq] at hstep

private lemma unpackDC_spec {p w : ℕ} {ps : List (Nat × Nat)} (hp : 0 < p) (hpB : p ≤ B)
    (hvalid : UnpackPowsValid p w ps) :
    ∀ x < p ^ w, LimbsBound w p (unpackDC ps x) ∧
      ∀ i < w, (toPolyNat w (unpackDC ps x)).coeff i = (x / p ^ i) % p := by
  induction hvalid with
  | nil =>
    intro x hx
    simp only [pow_one] at hx
    simp only [unpackDC]
    refine ⟨⟨lt_of_lt_of_le hx (by simpa using hpB), fun i => ?_⟩, fun i hi => ?_⟩
    · rw [coeff_toPolyNat]
      cases i with
      | zero => simp [Nat.mod_eq_of_lt (lt_of_lt_of_le hx hpB), hx]
      | succ i => simp [hp]
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [coeff_toPolyNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hx hpB), Nat.mod_eq_of_lt hx]
  | @cons w rest _ ih =>
    intro x hx
    simp only [unpackDC]
    split_ifs with hlt
    · obtain ⟨hb, hc⟩ := ih x hlt
      refine ⟨limbsBound_mono_k (by omega) hb, fun i hi => ?_⟩
      rw [toPolyNat_eq_of_lt (by omega) hb.1]
      by_cases hiw : i < w
      · exact hc i hiw
      · rw [coeff_toPolyNat]
        simp only [hiw, ↓reduceIte]
        have hdiv : x / p ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp (by omega)))
        simp [hdiv]
    · have hlo_lt : x % p ^ w < p ^ w := Nat.mod_lt x (pow_pos hp w)
      have hhi_lt : x / p ^ w < p ^ w := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp w), ← pow_add]
        exact hx
      obtain ⟨hb_lo, hc_lo⟩ := ih (x % p ^ w) hlo_lt
      obtain ⟨hb_hi, hc_hi⟩ := ih (x / p ^ w) hhi_lt
      set lo := unpackDC rest (x % p ^ w)
      set hi := unpackDC rest (x / p ^ w)
      have hval_lt : lo + hi * B ^ w < B ^ (w + w) := by
        rw [pow_add]
        have h1 : lo < B ^ w := hb_lo.1
        have h2 : hi + 1 ≤ B ^ w := hb_hi.1
        nlinarith
      have hmod : (lo + hi * B ^ w) % B ^ w = lo := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lo.1]
      have hdiv : (lo + hi * B ^ w) / B ^ w = hi := by
        rw [Nat.add_mul_div_right _ _ (pow_pos B_pos w), Nat.div_eq_of_lt hb_lo.1, zero_add]
      have hpoly : toPolyNat (w + w) (lo + hi * B ^ w) =
          toPolyNat w lo + Polynomial.X ^ w * toPolyNat w hi := by
        rw [toPolyNat_split, hmod, hdiv]
      refine ⟨⟨hval_lt, fun i => ?_⟩, fun i hi_lt => ?_⟩
      · rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega), zero_add]
          exact hb_hi.2 (i - w)
        · rw [add_zero]
          exact hb_lo.2 i
      · rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega), zero_add, hc_hi (i - w) (by omega),
            Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hge]
        · rw [add_zero, hc_lo i (by omega)]
          have hdvd : p ^ (i + 1) ∣ p ^ w := Nat.pow_dvd_pow p (by omega)
          obtain ⟨t, ht⟩ := hdvd
          have h1 : p ^ w = p ^ i * (p * t) := by rw [ht, pow_succ, mul_assoc]
          rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private lemma unpackDC_limbsBound_n {p n w : ℕ} {ps : List (Nat × Nat)}
    (hp : 0 < p) (hpB : p ≤ B) (hnw : n ≤ w) (hvalid : UnpackPowsValid p w ps)
    {x : ℕ} (hx : x < p ^ n) : LimbsBound n p (unpackDC ps x) := by
  have hxw : x < p ^ w := lt_of_lt_of_le hx (Nat.pow_le_pow_right hp hnw)
  obtain ⟨hbw, hcw⟩ := unpackDC_spec hp hpB hvalid x hxw
  have hzero : ∀ i ≥ n, (toPolyNat w (unpackDC ps x)).coeff i = 0 := by
    intro i hi
    by_cases hiw : i < w
    · rw [hcw i hiw]
      have hdiv : x / p ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right hp hi))
      simp [hdiv]
    · rw [coeff_toPolyNat]
      simp [hiw]
  have hltBn : unpackDC ps x < B ^ n := by
    have hev := eval_B_toPolyNat_of_lt hbw.1
    rw [← hev]
    exact eval_B_lt_pow (fun i => lt_of_lt_of_le (hbw.2 i) hpB) hzero
  refine ⟨hltBn, fun i => ?_⟩
  rw [← toPolyNat_eq_of_lt hnw hltBn]
  exact hbw.2 i

private inductive Pows4Valid : ℕ → List Nat → Prop
  | nil : Pows4Valid 4 []
  | cons {w : ℕ} {ms : List Nat} : Pows4Valid w ms → Pows4Valid (w + w) (B ^ w :: ms)

private lemma mkPows4_valid (d : ℕ) :
    ∀ k acc, Pows4Valid (4 * 2 ^ k) acc →
      Pows4Valid (4 * 2 ^ (d + k)) (mkPows4 d (B ^ (4 * 2 ^ k)) acc) := by
  induction d with
  | zero =>
    intro k acc h
    simpa [mkPows4] using h
  | succ d ih =>
    intro k acc h
    simp only [mkPows4]
    have hB : B ^ (4 * 2 ^ k) * B ^ (4 * 2 ^ k) = B ^ (4 * 2 ^ (k + 1)) := by
      rw [← pow_add, pow_succ]; ring_nf
    rw [hB]
    have hcons : Pows4Valid (4 * 2 ^ (k + 1)) (B ^ (4 * 2 ^ k) :: acc) := by
      have : 4 * 2 ^ k + 4 * 2 ^ k = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [← this]
      exact Pows4Valid.cons h
    have hstep := ih (k + 1) _ hcons
    have heq : d + (k + 1) = d + 1 + k := by omega
    rwa [heq] at hstep

private lemma modLimbs4_nil_eq {p x : ℕ} :
    modLimbs4 p [] x =
      (x % B % p) + (x / B % B % p) * B + (x / B ^ 2 % B % p) * B2 + (x / B ^ 3 % p) * B3 := by
  simp only [modLimbs4]
  have hB2 : B ^ 2 = B * B := by ring
  have hB3 : B ^ 3 = B * B * B := by ring
  have hdiv2 : x / B / B = x / B ^ 2 := by rw [Nat.div_div_eq_div_mul, hB2]
  have hdiv3 : x / B / B / B = x / B ^ 3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hB3, mul_assoc]
  by_cases h1 : x < B
  · have hd1 : x / B = 0 := Nat.div_eq_of_lt h1
    have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2, hd1, Nat.zero_div]
    have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, hd1, Nat.zero_div, Nat.zero_div]
    simp [h1, Nat.mod_eq_of_lt h1, hd1, hd2, hd3]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x / B < B
    · have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2]; exact Nat.div_eq_of_lt h2
      have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, Nat.div_eq_of_lt h2, Nat.zero_div]
      simp [h2, Nat.mod_eq_of_lt h2, hd2, hd3]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x / B / B < B
      · have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3]; exact Nat.div_eq_of_lt h3
        rw [hdiv2] at h3
        simp [h3, hdiv2, Nat.mod_eq_of_lt h3, hd3]
      · simp only [h3, ↓reduceIte]
        rw [hdiv3, hdiv2]

private lemma modLimbs4_spec {p w : ℕ} {ms : List Nat} (hp : 0 < p) (hpB : p ≤ B)
    (hvalid : Pows4Valid w ms) :
    ∀ x < B ^ w, LimbsBound w p (modLimbs4 p ms x) ∧
      (∀ i < w, (toPolyNat w (modLimbs4 p ms x)).coeff i = (toPolyNat w x).coeff i % p) := by
  induction hvalid with
  | nil =>
    intro x hx
    rw [modLimbs4_nil_eq]
    have hx3 : x / B ^ 3 < B := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos 3), ← pow_succ']
      exact hx
    set c0 := x % B % p
    set c1 := x / B % B % p
    set c2 := x / B ^ 2 % B % p
    set c3 := x / B ^ 3 % p
    set P : ℕ[X] := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
    have hc0 : c0 < p := Nat.mod_lt _ hp
    have hc1 : c1 < p := Nat.mod_lt _ hp
    have hc2 : c2 < p := Nat.mod_lt _ hp
    have hc3 : c3 < p := Nat.mod_lt _ hp
    have hPcoeff : ∀ i, P.coeff i = match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => 0 := by
      intro i
      match i with
      | 0 => simp [P]
      | 1 => simp [P]
      | 2 => simp [P]
      | 3 => simp [P]
      | i + 4 => simp [P]
    have hP_eval : P.eval B = c0 + c1 * B + c2 * B2 + c3 * B3 := by
      simp [P, B2, B3]; ring
    have hP_lt : ∀ i, P.coeff i < p := fun i => by
      rw [hPcoeff]
      match i with
      | 0 => exact hc0
      | 1 => exact hc1
      | 2 => exact hc2
      | 3 => exact hc3
      | i + 4 => exact hp
    have hP_deg : ∀ i ≥ 4, P.coeff i = 0 := fun i hi => by
      rw [hPcoeff]
      match i with
      | 0 | 1 | 2 | 3 => omega
      | i + 4 => rfl
    obtain ⟨hb, hto⟩ := limbsBound_of_poly hpB hP_lt hP_deg
    rw [hP_eval] at hb hto
    refine ⟨hb, fun i hi => ?_⟩
    rw [hto, hPcoeff, coeff_toPolyNat]
    simp only [hi, ↓reduceIte]
    match i with
    | 0 => simp [c0]
    | 1 => simp [c1]
    | 2 => simp [c2]
    | 3 => simp [c3, Nat.mod_eq_of_lt hx3]
  | @cons w ms _ ih =>
    intro x hx
    simp only [modLimbs4]
    split_ifs with hlt
    · obtain ⟨hb, hc⟩ := ih x hlt
      refine ⟨limbsBound_mono_k (by omega) hb, fun i hi => ?_⟩
      rw [toPolyNat_eq_of_lt (by omega) hb.1, toPolyNat_eq_of_lt (by omega) hlt]
      by_cases hiw : i < w
      · exact hc i hiw
      · rw [coeff_toPolyNat, coeff_toPolyNat]
        simp [hiw]
    · have hlo_lt : x % B ^ w < B ^ w := Nat.mod_lt x (pow_pos B_pos w)
      have hhi_lt : x / B ^ w < B ^ w := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos w), ← pow_add]
        exact hx
      obtain ⟨hb_lo, hc_lo⟩ := ih (x % B ^ w) hlo_lt
      obtain ⟨hb_hi, hc_hi⟩ := ih (x / B ^ w) hhi_lt
      set lo := modLimbs4 p ms (x % B ^ w)
      set hi := modLimbs4 p ms (x / B ^ w)
      have hval_lt : lo + hi * B ^ w < B ^ (w + w) := by
        rw [pow_add]
        have h1 : lo < B ^ w := hb_lo.1
        have h2 : hi + 1 ≤ B ^ w := hb_hi.1
        nlinarith
      have hmod : (lo + hi * B ^ w) % B ^ w = lo := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lo.1]
      have hdiv : (lo + hi * B ^ w) / B ^ w = hi := by
        rw [Nat.add_mul_div_right _ _ (pow_pos B_pos w), Nat.div_eq_of_lt hb_lo.1, zero_add]
      have hpoly : toPolyNat (w + w) (lo + hi * B ^ w) =
          toPolyNat w lo + Polynomial.X ^ w * toPolyNat w hi := by
        rw [toPolyNat_split, hmod, hdiv]
      refine ⟨⟨hval_lt, fun i => ?_⟩, fun i hi_lt => ?_⟩
      · rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega), zero_add]
          exact hb_hi.2 (i - w)
        · rw [add_zero]
          exact hb_lo.2 i
      · rw [hpoly, toPolyNat_split w w x, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega),
            coeff_toPolyNat w (x % B ^ w) i, if_neg (by omega), zero_add, zero_add]
          exact hc_hi (i - w) (by omega)
        · rw [add_zero, add_zero]
          exact hc_lo i (by omega)

private lemma modLimbs4_limbsBound_n {p n w : ℕ} {ms : List Nat}
    (hp : 0 < p) (hpB : p ≤ B) (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {x : ℕ} (hx : x < B ^ n) :
    LimbsBound n p (modLimbs4 p ms x) ∧ toPolyZ p n (modLimbs4 p ms x) = toPolyZ p n x := by
  have hxw : x < B ^ w := lt_of_lt_of_le hx (Nat.pow_le_pow_right B_pos hnw)
  obtain ⟨hbw, hcw⟩ := modLimbs4_spec hp hpB hvalid x hxw
  have hzero : ∀ i ≥ n, (toPolyNat w (modLimbs4 p ms x)).coeff i = 0 := by
    intro i hi
    by_cases hiw : i < w
    · rw [hcw i hiw, toPolyNat_eq_of_lt hnw hx, coeff_toPolyNat]
      simp [Nat.not_lt.mpr hi]
    · rw [coeff_toPolyNat]
      simp [hiw]
  have hltBn : modLimbs4 p ms x < B ^ n := by
    have hev := eval_B_toPolyNat_of_lt hbw.1
    rw [← hev]
    exact eval_B_lt_pow (fun i => lt_of_lt_of_le (hbw.2 i) hpB) hzero
  refine ⟨⟨hltBn, fun i => ?_⟩, ?_⟩
  · rw [← toPolyNat_eq_of_lt hnw hltBn]
    exact hbw.2 i
  · ext i
    rw [toPolyZ, toPolyZ, Polynomial.coeff_map, Polynomial.coeff_map]
    by_cases hin : i < n
    · have hiw : i < w := by omega
      rw [← toPolyNat_eq_of_lt hnw hltBn, ← toPolyNat_eq_of_lt hnw hx, hcw i hiw]
      simp [ZMod.natCast_mod]
    · rw [coeff_toPolyNat, coeff_toPolyNat]
      simp [hin]

private lemma isZeroModLimbs4_spec {p w : ℕ} {ms : List Nat} (hvalid : Pows4Valid w ms) :
    ∀ x < B ^ w, isZeroModLimbs4 p ms x = true → toPolyZ p w x = 0 := by
  induction hvalid with
  | nil =>
    intro x hx h
    have hx3 : x / B ^ 3 < B := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos 3), ← pow_succ']
      exact hx
    have hB2 : B ^ 2 = B * B := by ring
    have hB3 : B ^ 3 = B * B * B := by ring
    have hdiv2 : x / B / B = x / B ^ 2 := by rw [Nat.div_div_eq_div_mul, hB2]
    have hdiv3 : x / B / B / B = x / B ^ 3 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hB3, mul_assoc]
    simp only [isZeroModLimbs4] at h
    have h0123 : x % B % p = 0 ∧ x / B % B % p = 0 ∧ x / B ^ 2 % B % p = 0 ∧ x / B ^ 3 % p = 0 := by
      by_cases h1 : x < B
      · simp only [h1, ↓reduceIte, beq_iff_eq] at h
        have hd1 : x / B = 0 := Nat.div_eq_of_lt h1
        have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2, hd1, Nat.zero_div]
        have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, hd1, Nat.zero_div, Nat.zero_div]
        exact ⟨by rwa [Nat.mod_eq_of_lt h1], by simp [hd1], by simp [hd2], by simp [hd3]⟩
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : x % B % p != 0
        · simp [h2] at h
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          have h2' : x % B % p = 0 := by simpa [bne_iff_ne] using h2
          by_cases h3 : x / B < B
          · simp only [h3, ↓reduceIte, beq_iff_eq] at h
            have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2]; exact Nat.div_eq_of_lt h3
            have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, Nat.div_eq_of_lt h3, Nat.zero_div]
            exact ⟨h2', by rwa [Nat.mod_eq_of_lt h3], by simp [hd2], by simp [hd3]⟩
          · simp only [h3, ↓reduceIte] at h
            by_cases h4 : x / B % B % p != 0
            · simp [h4] at h
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              have h4' : x / B % B % p = 0 := by simpa [bne_iff_ne] using h4
              by_cases h5 : x / B / B < B
              · simp only [h5, ↓reduceIte, beq_iff_eq] at h
                have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3]; exact Nat.div_eq_of_lt h5
                rw [hdiv2] at h5 h
                exact ⟨h2', h4', by rwa [Nat.mod_eq_of_lt h5], by simp [hd3]⟩
              · simp only [h5, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
                rw [hdiv2] at h
                have hdiv3' : x / B ^ 2 / B = x / B ^ 3 := by
                  rw [Nat.div_div_eq_div_mul, ← pow_succ]
                rw [hdiv3'] at h
                exact ⟨h2', h4', h.1, h.2⟩
    ext i
    rw [coeff_toPolyZ, Polynomial.coeff_zero]
    match i with
    | 0 => simp [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h0123.1]
    | 1 => simp [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h0123.2.1]
    | 2 => simp [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h0123.2.2.1]
    | 3 =>
      simp only [show 3 < 4 by omega, ↓reduceIte, Nat.mod_eq_of_lt hx3]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0123.2.2.2)
    | i + 4 => simp
  | @cons w ms _ ih =>
    intro x hx h
    simp only [isZeroModLimbs4] at h
    split_ifs at h with hlt
    · rw [toPolyZ_eq_of_lt (by omega) hlt]
      exact ih x hlt h
    · simp only [Bool.and_eq_true] at h
      have hlo_lt : x % B ^ w < B ^ w := Nat.mod_lt x (pow_pos B_pos w)
      have hhi_lt : x / B ^ w < B ^ w := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos w), ← pow_add]
        exact hx
      rw [toPolyZ_split, ih _ hlo_lt h.1, ih _ hhi_lt h.2, mul_zero, add_zero]

private lemma isZeroModLimbs4_n {p n w : ℕ} {ms : List Nat}
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms) {x : ℕ} (hx : x < B ^ n)
    (h : isZeroModLimbs4 p ms x = true) : toPolyZ p n x = 0 := by
  have hxw : x < B ^ w := lt_of_lt_of_le hx (Nat.pow_le_pow_right B_pos hnw)
  rw [← toPolyZ_eq_of_lt hnw hx]
  exact isZeroModLimbs4_spec hvalid x hxw h

private lemma subX_spec {p n x : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hpB : p ≤ B)
    (hx : LimbsBound n p x) :
    LimbsBound n p (subX p x) ∧ toPolyZ p n (subX p x) = toPolyZ p n x - Polynomial.X := by
  set c0 := x % B
  set c1 := (x / B) % B
  set rest := x / B / B
  have hdecomp : x = c0 + c1 * B + rest * B2 := by
    have h1 : x = x % B + B * (x / B) := (Nat.mod_add_div x B).symm
    have h2 : x / B = (x / B) % B + B * (x / B / B) := (Nat.mod_add_div (x / B) B).symm
    simp only [c0, c1, rest, B2]
    nlinarith
  have hc0 : c0 < p := by
    have := hx.2 0; rw [coeff_toPolyNat] at this; simpa [show 0 < n by omega] using this
  have hc1 : c1 < p := by
    have := hx.2 1; rw [coeff_toPolyNat] at this; simpa [show 1 < n by omega] using this
  have hc1' : (c1 + p - 1) % p < p := Nat.mod_lt _ hp
  have hc0B : c0 < B := lt_of_lt_of_le hc0 hpB
  have hc1'B : (c1 + p - 1) % p < B := lt_of_lt_of_le hc1' hpB
  have hrest_lt : rest < B ^ (n - 2) := by
    rw [Nat.div_lt_iff_lt_mul B_pos, Nat.div_lt_iff_lt_mul B_pos]
    have hpow : B ^ (n - 2) * B * B = B ^ n := by
      rw [← pow_succ, ← pow_succ]; congr 1; omega
    rw [hpow]; exact hx.1
  have hsubX_lt : subX p x < B ^ n := by
    have h1 : c0 + (c1 + p - 1) % p * B < B * B := by nlinarith
    have h2 : (rest + 1) * (B * B) ≤ B ^ (n - 2) * (B * B) := Nat.mul_le_mul_right _ hrest_lt
    have hpow : B ^ (n - 2) * (B * B) = B ^ n := by
      rw [← mul_assoc, ← pow_succ, ← pow_succ]; congr 1; omega
    rw [hpow] at h2
    change c0 + (c1 + p - 1) % p * B + rest * (B * B) < B ^ n
    linarith
  have hmodB : subX p x % B = c0 := by
    simp only [subX, B2]
    have : c0 + (c1 + p - 1) % p * B + rest * (B * B) =
        c0 + B * ((c1 + p - 1) % p + rest * B) := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0B]
  have hdivB : subX p x / B = (c1 + p - 1) % p + rest * B := by
    simp only [subX, B2]
    have : c0 + (c1 + p - 1) % p * B + rest * (B * B) =
        c0 + B * ((c1 + p - 1) % p + rest * B) := by ring
    rw [this, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hc0B, zero_add]
  have hdivB_mod : subX p x / B % B = (c1 + p - 1) % p := by
    rw [hdivB, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1'B]
  have hdivB2 : subX p x / B / B = rest := by
    rw [hdivB, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hc1'B, zero_add]
  have hcoeff_eq : ∀ i ≥ 2, (toPolyNat n (subX p x)).coeff i = (toPolyNat n x).coeff i := by
    intro i hi
    rw [coeff_toPolyNat, coeff_toPolyNat]
    split_ifs with hin
    · have hpow : B ^ i = B * B * B ^ (i - 2) := by
        rw [← pow_two, ← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivB2]
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    · rfl
  refine ⟨⟨hsubX_lt, fun i => ?_⟩, ?_⟩
  · match i with
    | 0 => rw [coeff_toPolyNat]; simp [show 0 < n by omega, hmodB, hc0]
    | 1 => rw [coeff_toPolyNat]; simp [show 1 < n by omega, hdivB_mod, hc1']
    | i + 2 => rw [hcoeff_eq (i + 2) (by omega)]; exact hx.2 (i + 2)
  · ext i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X]
    match i with
    | 0 =>
      simp [coeff_toPolyZ, show 0 < n by omega, hmodB, c0]
    | 1 =>
      simp only [coeff_toPolyZ, show 1 < n by omega, ↓reduceIte, pow_one, hdivB_mod]
      rw [ZMod.natCast_mod]
      have hge : 1 ≤ c1 + p := by omega
      rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    | i + 2 =>
      simp only [toPolyZ, Polynomial.coeff_map, hcoeff_eq (i + 2) (by omega)]
      simp

-- ============================================================================
-- Layer 4e: mulMod, powModAux, composeMod, runChain soundness
-- ============================================================================

private lemma mulMod_spec {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg a b r : ℕ}
    (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (ha : LimbsBound n p a) (hb : LimbsBound n p b)
    (hmul : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg a b = some r) :
    LimbsBound n p r ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n r - toPolyZ p n a * toPolyZ p n b) := by
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  have hnp2 : n * p * p ≤ B := by nlinarith
  simp only [mulMod] at hmul
  by_cases hzero : isZeroModLimbs4 p ms ((a * b + modLimbs4 p ms ((a * b / B ^ n) * gInvNeg / B ^ (n - 1)) * gFull) / B ^ n) = true
  · simp only [hzero, ↓reduceIte, Option.some.injEq] at hmul
    subst hmul
    obtain ⟨hab_b, hab_p⟩ := toPolyNat_mul_aux ha hb (by omega) (by omega) hnp2
    have h2n : n + n - 1 ≤ 2 * n := by omega
    have hab_lt_2nm1 : a * b < B ^ (n + n - 1) := hab_b.1
    have hab_div_lt : a * b / B ^ n < B ^ (n - 1) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos n), ← pow_add]
      have : n - 1 + n = n + n - 1 := by omega
      rw [this]
      exact hab_lt_2nm1
    have hprod_lt : (a * b / B ^ n) * gInvNeg < B ^ (2 * n - 1) := by
      calc (a * b / B ^ n) * gInvNeg < B ^ (n - 1) * B ^ n :=
            Nat.mul_lt_mul_of_lt_of_lt hab_div_lt hgi.1
        _ = B ^ (2 * n - 1) := by rw [← pow_add]; congr 1; omega
    have hnegQ_in_lt : ((a * b / B ^ n) * gInvNeg) / B ^ (n - 1) < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos (n - 1)), ← pow_add]
      have : n + (n - 1) = 2 * n - 1 := by omega
      rw [this]
      exact hprod_lt
    set negQ := modLimbs4 p ms (((a * b / B ^ n) * gInvNeg) / B ^ (n - 1))
    obtain ⟨hnegQ_b, _⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hnegQ_in_lt
    obtain ⟨hqg_b, hqg_p⟩ := toPolyNat_mul_aux hnegQ_b hg (by omega) (by omega) hnp2
    have h2neq : n + (n + 1) - 1 = 2 * n := by omega
    rw [h2neq] at hqg_b hqg_p
    have hab_b2 : LimbsBound (2 * n) (n * p * p) (a * b) := limbsBound_mono_k h2n hab_b
    have hab_p2 : toPolyNat (2 * n) (a * b) = toPolyNat n a * toPolyNat n b := by
      rw [toPolyNat_eq_of_lt h2n hab_b.1, hab_p]
    obtain ⟨hs_b, hs_p⟩ := toPolyNat_add hab_b2 hqg_b (by linarith)
    set s := a * b + negQ * gFull
    have hs_div_lt : s / B ^ n < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos n), ← pow_add, ← two_mul]
      exact hs_b.1
    have hs_mod_lt : s % B ^ n < B ^ n := Nat.mod_lt s (pow_pos B_pos n)
    obtain ⟨hr_b, hr_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hs_mod_lt
    have hhi_z : toPolyZ p n (s / B ^ n) = 0 := isZeroModLimbs4_n hnw hvalid hs_div_lt hzero
    refine ⟨hr_b, ⟨toPolyZ p n negQ, ?_⟩⟩
    have hsplit : toPolyZ p (n + n) s = toPolyZ p n (s % B ^ n) + Polynomial.X ^ n * toPolyZ p n (s / B ^ n) :=
      toPolyZ_split p n n s
    rw [← two_mul, hhi_z, mul_zero, add_zero] at hsplit
    have hs_z : toPolyZ p (2 * n) s =
        toPolyZ p n a * toPolyZ p n b + toPolyZ p n negQ * toPolyZ p (n + 1) gFull := by
      rw [toPolyZ, hs_p, hab_p2, hqg_p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
      rfl
    rw [hr_z, ← hsplit, hs_z]
    ring
  · simp [hzero] at hmul

private lemma powModAux_spec {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg : ℕ} (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg) :
    ∀ fuel e res base r,
      LimbsBound n p res → LimbsBound n p base →
      powModAux p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg fuel e res base = some r →
      LimbsBound n p r ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n r - toPolyZ p n res * (toPolyZ p n base) ^ e) := by
  set G := toPolyZ p (n + 1) gFull
  intro fuel
  induction fuel with
  | zero =>
    intro e res base r hres hbase h
    simp only [powModAux] at h
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have he : e = 0 := by simpa using he0
      subst he
      exact ⟨hres, by simp⟩
    · simp [he0] at h
  | succ fuel ih =>
    intro e res base r hres hbase h
    simp only [powModAux] at h
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have he : e = 0 := by simpa using he0
      subst he
      exact ⟨hres, by simp⟩
    · simp only [he0, Bool.false_eq_true, ↓reduceIte] at h
      set resOpt := if e % 2 == 1 then mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg res base else some res
      cases hresOpt : resOpt with
      | none => simp [hresOpt] at h
      | some r1 =>
        simp only [hresOpt] at h
        have hr1 : LimbsBound n p r1 ∧
            G ∣ (toPolyZ p n r1 - toPolyZ p n res * (toPolyZ p n base) ^ (e % 2)) := by
          dsimp only [resOpt] at hresOpt
          by_cases hodd : e % 2 == 1
          · simp only [hodd, ↓reduceIte] at hresOpt
            have h1 : e % 2 = 1 := by simpa using hodd
            rw [h1, pow_one]
            exact mulMod_spec hn hp h2np2 hnw hvalid hg hgi hres hbase hresOpt
          · simp only [hodd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hresOpt
            have h0 : e % 2 = 0 := by
              have : e % 2 ≠ 1 := by simpa using hodd
              omega
            subst hresOpt
            rw [h0, pow_zero, mul_one, sub_self]
            exact ⟨hres, dvd_zero G⟩
        by_cases he'0 : e / 2 == 0
        · simp only [he'0, ↓reduceIte, Option.some.injEq] at h
          subst h
          have he' : e / 2 = 0 := by simpa using he'0
          have he_eq : e = e % 2 := by omega
          rw [he_eq]
          exact hr1
        · simp only [he'0, Bool.false_eq_true, ↓reduceIte] at h
          cases hb2 : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg base base with
          | none => simp [hb2] at h
          | some b2 =>
            simp only [hb2] at h
            obtain ⟨hb2_b, hb2_d⟩ := mulMod_spec hn hp h2np2 hnw hvalid hg hgi hbase hbase hb2
            obtain ⟨hr_b, hr_d⟩ := ih (e / 2) r1 b2 r hr1.1 hb2_b h
            refine ⟨hr_b, ?_⟩
            have hpow_d : G ∣ (toPolyZ p n b2 ^ (e / 2) - (toPolyZ p n base * toPolyZ p n base) ^ (e / 2)) :=
              hb2_d.trans (sub_dvd_pow_sub_pow _ _ _)
            have he_split : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
            have halg : toPolyZ p n r - toPolyZ p n res * toPolyZ p n base ^ e =
                (toPolyZ p n r - toPolyZ p n r1 * toPolyZ p n b2 ^ (e / 2)) +
                toPolyZ p n r1 * (toPolyZ p n b2 ^ (e / 2) - (toPolyZ p n base * toPolyZ p n base) ^ (e / 2)) +
                (toPolyZ p n r1 - toPolyZ p n res * toPolyZ p n base ^ (e % 2)) *
                  (toPolyZ p n base * toPolyZ p n base) ^ (e / 2) := by
              have hbp : (toPolyZ p n base * toPolyZ p n base) ^ (e / 2) * toPolyZ p n base ^ (e % 2) =
                  toPolyZ p n base ^ e := by
                rw [← sq, ← pow_mul, ← pow_add, ← he_split]
              linear_combination toPolyZ p n res * hbp
            rw [halg]
            exact dvd_add (dvd_add hr_d (dvd_mul_of_dvd_right hpow_d _))
              (dvd_mul_of_dvd_left hr1.2 _)

private lemma buildBaby_spec {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg b : ℕ} (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (hb : LimbsBound n p b) :
    ∀ k cur acc baby bm,
      LimbsBound n p cur →
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n cur - (toPolyZ p n b) ^ acc.length) →
      (∀ (i : ℕ) (hi : i < acc.length),
        LimbsBound n p (acc.reverse[i]'(by simpa using hi)) ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n (acc.reverse[i]'(by simpa using hi)) - (toPolyZ p n b) ^ i)) →
      buildBaby p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg b k cur acc = some (baby, bm) →
      baby.length = acc.length + k ∧
      LimbsBound n p bm ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n bm - (toPolyZ p n b) ^ (acc.length + k)) ∧
      (∀ (i : ℕ) (hi : i < baby.length),
        LimbsBound n p baby[i] ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n baby[i] - (toPolyZ p n b) ^ i)) := by
  set G := toPolyZ p (n + 1) gFull
  set Bp := toPolyZ p n b
  intro k
  induction k with
  | zero =>
    intro cur acc baby bm hcur hcur_d hacc h
    simp only [buildBaby] at h
    injection h with hp1
    injection hp1 with hbaby hbm
    subst hbaby; subst hbm
    refine ⟨by simp, hcur, by simpa using hcur_d, fun i hi => ?_⟩
    exact hacc i (by simpa using hi)
  | succ k ih =>
    intro cur acc baby bm hcur hcur_d hacc h
    simp only [buildBaby] at h
    cases hnxt : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg cur b with
    | none => simp [hnxt] at h
    | some nxt =>
      simp only [hnxt] at h
      obtain ⟨hnxt_b, hnxt_d⟩ := mulMod_spec hn hp h2np2 hnw hvalid hg hgi hcur hb hnxt
      have hnxt_pow : G ∣ (toPolyZ p n nxt - Bp ^ (cur :: acc).length) := by
        simp only [List.length_cons, pow_succ]
        have halg : toPolyZ p n nxt - Bp ^ acc.length * Bp =
            (toPolyZ p n nxt - toPolyZ p n cur * Bp) +
            (toPolyZ p n cur - Bp ^ acc.length) * Bp := by ring
        rw [halg]
        exact dvd_add hnxt_d (dvd_mul_of_dvd_left hcur_d Bp)
      have hacc' : ∀ (i : ℕ) (hi : i < (cur :: acc).length),
          LimbsBound n p ((cur :: acc).reverse[i]'(by simpa using hi)) ∧
          G ∣ (toPolyZ p n ((cur :: acc).reverse[i]'(by simpa using hi)) - Bp ^ i) := by
        intro i hi
        simp only [List.reverse_cons]
        by_cases hlt : i < acc.length
        · have hlt' : i < acc.reverse.length := by simpa using hlt
          rw [List.getElem_append_left hlt']
          exact hacc i hlt
        · have heq : i = acc.length := by simp only [List.length_cons] at hi; omega
          subst heq
          have hge : acc.reverse.length ≤ acc.length := by simp
          rw [List.getElem_append_right hge]
          simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hcur, hcur_d⟩
      obtain ⟨hlen, hbm_b, hbm_d, hbaby⟩ := ih nxt (cur :: acc) baby bm hnxt_b hnxt_pow hacc' h
      simp only [List.length_cons] at hlen hbm_d
      refine ⟨by omega, hbm_b, ?_, hbaby⟩
      have : acc.length + 1 + k = acc.length + (k + 1) := by omega
      rwa [this] at hbm_d

private lemma linComb_spec {p n w : ℕ} {ms : List Nat}
    (hp : 0 < p) (hpB : p ≤ B) (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    (G Bp : (ZMod p)[X]) :
    ∀ (bs : List Nat) (j M blk acc : ℕ),
      LimbsBound bs.length p blk →
      LimbsBound n M acc →
      M + bs.length * (p * p) ≤ B →
      (∀ (i : ℕ) (hi : i < bs.length),
        LimbsBound n p bs[i] ∧ G ∣ (toPolyZ p n bs[i] - Bp ^ (j + i))) →
      LimbsBound n p (linComb p ms blk bs acc) ∧
        G ∣ (toPolyZ p n (linComb p ms blk bs acc) -
          (toPolyZ p n acc + Bp ^ j * (toPolyZ p bs.length blk).comp Bp)) := by
  intro bs
  induction bs with
  | nil =>
    intro j M blk acc _ hacc hM _
    have hz : toPolyZ p 0 blk = 0 := by simp [toPolyZ, toPolyNat]
    simp only [linComb, List.length_nil, hz, Polynomial.zero_comp, mul_zero, add_zero]
    obtain ⟨hr_b, hr_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hacc.1
    exact ⟨hr_b, by rw [hr_z, sub_self]; exact dvd_zero G⟩
  | cons bi rest ih =>
    intro j M blk acc hblk hacc hM hbs
    simp only [linComb]
    by_cases hblk0 : blk == 0
    · simp only [hblk0, ↓reduceIte]
      have h0 : blk = 0 := by simpa using hblk0
      subst h0
      rw [toPolyZ_zero, Polynomial.zero_comp, mul_zero, add_zero]
      obtain ⟨hr_b, hr_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hacc.1
      exact ⟨hr_b, by rw [hr_z, sub_self]; exact dvd_zero G⟩
    · simp only [hblk0, Bool.false_eq_true, ↓reduceIte]
      have hci : blk % B < p := by
        have := hblk.2 0
        rw [coeff_toPolyNat] at this
        simpa using this
      have hbi : LimbsBound n p bi ∧ G ∣ (toPolyZ p n bi - Bp ^ j) := by
        have h0 := hbs 0 (by simp)
        simpa [List.getElem_cons_zero] using h0
      have hdiv_b : LimbsBound rest.length p (blk / B) := by
        have hsp := limbsBound_div (k₁ := 1) (k₂ := rest.length) (by simpa [add_comm] using hblk)
        simpa using hsp
      have hM_step : M + p * p ≤ B := by
        simp only [List.length_cons] at hM
        nlinarith
      have hppB : p * p ≤ B := by nlinarith
      set ci := blk % B
      set acc' := if ci == 0 then acc else acc + ci * bi
      have hacc' : LimbsBound n (M + p * p) acc' ∧
          toPolyZ p n acc' = toPolyZ p n acc + Polynomial.C (ci : ZMod p) * toPolyZ p n bi := by
        dsimp only [acc']
        by_cases hci0 : ci == 0
        · simp only [hci0, ↓reduceIte]
          have h0 : ci = 0 := by simpa using hci0
          rw [h0]; simp [limbsBound_mono_M (Nat.le_add_right M (p * p)) hacc]
        · simp only [hci0, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hcb_b, hcb_p⟩ := toPolyNat_scalar_mul hci hbi.1 hppB
          obtain ⟨hadd_b, hadd_p⟩ := toPolyNat_add hacc hcb_b hM_step
          refine ⟨hadd_b, ?_⟩
          rw [toPolyZ, hadd_p, hcb_p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
          rfl
      have hrest : ∀ (i : ℕ) (hi : i < rest.length),
          LimbsBound n p rest[i] ∧ G ∣ (toPolyZ p n rest[i] - Bp ^ (j + 1 + i)) := by
        intro i hi
        have h := hbs (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        have heq : j + (i + 1) = j + 1 + i := by omega
        rwa [heq] at h
      have hM_next : (M + p * p) + rest.length * (p * p) ≤ B := by
        simp only [List.length_cons] at hM
        linarith
      obtain ⟨hr_b, hr_d⟩ := ih (j + 1) (M + p * p) (blk / B) acc' hdiv_b hacc'.1 hM_next hrest
      refine ⟨hr_b, ?_⟩
      have hblk_poly : toPolyZ p (rest.length + 1) blk =
          Polynomial.C (ci : ZMod p) + Polynomial.X * toPolyZ p rest.length (blk / B) := by
        rw [toPolyZ, toPolyNat, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
        rfl
      have hcomp : (toPolyZ p (bi :: rest).length blk).comp Bp =
          Polynomial.C (ci : ZMod p) + Bp * (toPolyZ p rest.length (blk / B)).comp Bp := by
        simp only [List.length_cons, hblk_poly, Polynomial.add_comp, Polynomial.C_comp,
          Polynomial.mul_comp, Polynomial.X_comp]
      rw [hcomp]
      rw [hacc'.2] at hr_d
      have halg : toPolyZ p n (linComb p ms (blk / B) rest acc') -
          (toPolyZ p n acc + Bp ^ j * (Polynomial.C (ci : ZMod p) +
            Bp * (toPolyZ p rest.length (blk / B)).comp Bp)) =
          (toPolyZ p n (linComb p ms (blk / B) rest acc') -
            (toPolyZ p n acc + Polynomial.C (ci : ZMod p) * toPolyZ p n bi +
              Bp ^ (j + 1) * (toPolyZ p rest.length (blk / B)).comp Bp)) +
          Polynomial.C (ci : ZMod p) * (toPolyZ p n bi - Bp ^ j) := by
        rw [pow_succ]; ring
      rw [halg]
      exact dvd_add hr_d (dvd_mul_of_dvd_right hbi.2 _)

private lemma hornerBlocks_spec {p n w m : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B) (hmp2 : 1 + m * (p * p) ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg bm b : ℕ} {baby : List Nat}
    (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (hbm_b : LimbsBound n p bm)
    (hbm_d : toPolyZ p (n + 1) gFull ∣ (toPolyZ p n bm - (toPolyZ p n b) ^ m))
    (hbaby_len : baby.length = m)
    (hbaby : ∀ (i : ℕ) (hi : i < baby.length),
      LimbsBound n p baby[i] ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n baby[i] - (toPolyZ p n b) ^ i)) :
    ∀ k a acc r,
      LimbsBound (k * m) p a → LimbsBound n p acc →
      hornerBlocks p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg bm baby (B ^ m) k a acc = some r →
      LimbsBound n p r ∧
        toPolyZ p (n + 1) gFull ∣
          (toPolyZ p n r -
            (toPolyZ p n acc * (toPolyZ p n b) ^ (k * m) +
              (toPolyZ p (k * m) a).comp (toPolyZ p n b))) := by
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  have h2pB : p + p ≤ B := by
    have : 1 ≤ n * p := by nlinarith
    nlinarith
  set G := toPolyZ p (n + 1) gFull
  set Bp := toPolyZ p n b
  intro k
  induction k with
  | zero =>
    intro a acc r ha hacc h
    simp only [hornerBlocks] at h
    injection h with hr; subst hr
    simp only [Nat.zero_mul, pow_zero, mul_one, toPolyZ, toPolyNat, Polynomial.map_zero,
      Polynomial.zero_comp, add_zero, sub_self]
    exact ⟨hacc, dvd_zero G⟩
  | succ k ih =>
    intro a acc r ha hacc h
    simp only [hornerBlocks] at h
    have hmShift : (B ^ m) ^ k = B ^ (k * m) := by rw [← pow_mul, mul_comm]
    rw [hmShift] at h
    have hkm : (k + 1) * m = k * m + m := by ring
    rw [hkm] at ha
    have hblk_b : LimbsBound m p (a / B ^ (k * m)) := limbsBound_div ha
    have haLo_b : LimbsBound (k * m) p (a % B ^ (k * m)) := limbsBound_mod ha
    have h0_b : LimbsBound n 1 0 := ⟨pow_pos B_pos n, fun i => by simp [toPolyNat_zero]⟩
    have hM_lc : 1 + baby.length * (p * p) ≤ B := by rwa [hbaby_len]
    obtain ⟨hcj_b, hcj_d⟩ := linComb_spec hp hpB hnw hvalid G Bp baby 0 1 (a / B ^ (k * m)) 0
      (by rwa [hbaby_len]) h0_b hM_lc (by simpa using hbaby)
    simp only [toPolyZ_zero, pow_zero, one_mul, zero_add, hbaby_len] at hcj_d
    have hsplit : toPolyZ p (k * m + m) a =
        toPolyZ p (k * m) (a % B ^ (k * m)) +
        Polynomial.X ^ (k * m) * toPolyZ p m (a / B ^ (k * m)) :=
      toPolyZ_split p (k * m) m a
    have hcomp_split : (toPolyZ p ((k + 1) * m) a).comp Bp =
        (toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp +
        Bp ^ (k * m) * (toPolyZ p m (a / B ^ (k * m))).comp Bp := by
      rw [hkm, hsplit, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    split_ifs at h with hacc0
    · have h0 : acc = 0 := by simpa using hacc0
      subst h0
      obtain ⟨hr_b, hr_d⟩ := ih (a % B ^ (k * m)) _ r haLo_b hcj_b h
      refine ⟨hr_b, ?_⟩
      rw [toPolyZ_zero, zero_mul, zero_add, hcomp_split]
      have halg : toPolyZ p n r -
          ((toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp +
            Bp ^ (k * m) * (toPolyZ p m (a / B ^ (k * m))).comp Bp) =
          (toPolyZ p n r - (toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) * Bp ^ (k * m) +
            (toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp)) +
          Bp ^ (k * m) * (toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) -
            (toPolyZ p m (a / B ^ (k * m))).comp Bp) := by ring
      rw [halg]
      exact dvd_add hr_d (dvd_mul_of_dvd_right hcj_d _)
    · cases hprod : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg acc bm with
      | none => simp [hprod] at h
      | some prod =>
        simp only [hprod] at h
        obtain ⟨hprod_b, hprod_d⟩ := mulMod_spec hn hp h2np2 hnw hvalid hg hgi hacc hbm_b hprod
        obtain ⟨hsum_b, hsum_p⟩ := toPolyNat_add hprod_b hcj_b h2pB
        obtain ⟨hacc'_b, hacc'_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hsum_b.1
        obtain ⟨hr_b, hr_d⟩ := ih (a % B ^ (k * m)) _ r haLo_b hacc'_b h
        refine ⟨hr_b, ?_⟩
        rw [hcomp_split, hkm, pow_add]
        have hacc'_eq : toPolyZ p n (modLimbs4 p ms (prod + linComb p ms (a / B ^ (k * m)) baby 0)) =
            toPolyZ p n prod + toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) := by
          rw [hacc'_z]
          simp only [toPolyZ, hsum_p, Polynomial.map_add]
        rw [hacc'_eq] at hr_d
        have halg : toPolyZ p n r -
            (toPolyZ p n acc * (Bp ^ (k * m) * Bp ^ m) +
              ((toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp +
                Bp ^ (k * m) * (toPolyZ p m (a / B ^ (k * m))).comp Bp)) =
            (toPolyZ p n r - ((toPolyZ p n prod +
                toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0)) * Bp ^ (k * m) +
              (toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp)) +
            Bp ^ (k * m) * (toPolyZ p n prod - toPolyZ p n acc * toPolyZ p n bm) +
            Bp ^ (k * m) * toPolyZ p n acc * (toPolyZ p n bm - Bp ^ m) +
            Bp ^ (k * m) * (toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) -
              (toPolyZ p m (a / B ^ (k * m))).comp Bp) := by ring
        rw [halg]
        exact dvd_add (dvd_add (dvd_add hr_d (dvd_mul_of_dvd_right hprod_d _))
          (dvd_mul_of_dvd_right hbm_d _)) (dvd_mul_of_dvd_right hcj_d _)

private lemma composeMod_spec {p n w m nBlocks : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 1 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnb : n ≤ nBlocks * m)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg a b r : ℕ}
    (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (ha : LimbsBound n p a) (hb : LimbsBound n p b)
    (h : composeMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg m nBlocks (B ^ m) a b = some r) :
    LimbsBound n p r ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n r - (toPolyZ p n a).comp (toPolyZ p n b)) := by
  simp only [composeMod] at h
  cases hbb : buildBaby p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg b (m - 1) b [1] with
  | none => simp [hbb] at h
  | some pair =>
    rcases pair with ⟨baby, bm⟩
    simp only [hbb] at h
    have hacc0 : ∀ (i : ℕ) (hi : i < ([1] : List Nat).length),
        LimbsBound n p ([1] : List Nat).reverse[i] ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n ([1] : List Nat).reverse[i] - (toPolyZ p n b) ^ i) := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.reverse_singleton, List.getElem_cons_zero, pow_zero]
      exact ⟨limbsBound_one (by omega) hp, by rw [toPolyZ_one (by omega), sub_self]; exact dvd_zero _⟩
    obtain ⟨hlen, hbm_b, hbm_d, hbaby⟩ :=
      buildBaby_spec hn (by omega) h2np2 hnw hvalid hg hgi hb (m - 1) b [1] baby bm
        hb (by simp) hacc0 hbb
    simp only [List.length_singleton] at hlen hbm_d
    have h1m : 1 + (m - 1) = m := by omega
    rw [h1m] at hlen hbm_d
    have hmp2 : 1 + m * (p * p) ≤ B := by
      have hle : m * (p * p) ≤ n * (p * p) := Nat.mul_le_mul_right _ hmn
      have hpos : 1 ≤ n * (p * p) := by nlinarith
      nlinarith
    have h0_b : LimbsBound n p 0 := ⟨pow_pos B_pos n, fun i => by simp [toPolyNat_zero]; omega⟩
    have ha_big : LimbsBound (nBlocks * m) p a := limbsBound_mono_k hnb ha
    obtain ⟨hr_b, hr_d⟩ :=
      hornerBlocks_spec hn (by omega) h2np2 hmp2 hnw hvalid hg hgi hbm_b hbm_d hlen hbaby
        nBlocks a 0 r ha_big h0_b h
    simp only [toPolyZ_zero, zero_mul, zero_add] at hr_d
    rw [toPolyZ_eq_of_lt hnb ha.1] at hr_d
    exact ⟨hr_b, hr_d⟩

-- Frobenius composition over (ZMod p)[X]
private lemma comp_sub_dvd {p : ℕ} (G u h₁ h₂ : (ZMod p)[X]) (hd : G ∣ h₁ - h₂) :
    G ∣ u.comp h₁ - u.comp h₂ := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.add_comp]
    have : u₁.comp h₁ + u₂.comp h₁ - (u₁.comp h₂ + u₂.comp h₂) =
        (u₁.comp h₁ - u₁.comp h₂) + (u₂.comp h₁ - u₂.comp h₂) := by ring
    rw [this]
    exact dvd_add ih₁ ih₂
  | monomial k c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (hd.trans (sub_dvd_pow_sub_pow h₁ h₂ k)) _

private lemma comp_X_pow_char_pow {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (e : ℕ) :
    g.comp (Polynomial.X ^ (p ^ e)) = g ^ (p ^ e) := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, ih₁, ih₂, add_pow_char_pow]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, pow_char_pow_eq_self_zmod,
      ← pow_mul, ← pow_mul, mul_comm k]

private lemma frob_compose_dvd {p : ℕ} [Fact p.Prime] {G f₁ f₂ : (ZMod p)[X]} {e₁ e₂ : ℕ}
    (h1 : G ∣ f₁ - Polynomial.X ^ (p ^ e₁)) (h2 : G ∣ f₂ - Polynomial.X ^ (p ^ e₂)) :
    G ∣ f₁.comp f₂ - Polynomial.X ^ (p ^ (e₁ + e₂)) := by
  have hd1 : G ∣ f₁.comp f₂ - f₁.comp (Polynomial.X ^ (p ^ e₂)) := comp_sub_dvd G f₁ f₂ _ h2
  obtain ⟨q, hq⟩ := h1
  have hf1 : f₁ = Polynomial.X ^ (p ^ e₁) + G * q := by linear_combination hq
  have hd2 : G ∣ f₁.comp (Polynomial.X ^ (p ^ e₂)) - Polynomial.X ^ (p ^ (e₁ + e₂)) := by
    rw [hf1, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, ← pow_add, add_comm e₂ e₁, add_sub_cancel_left, comp_X_pow_char_pow]
    have hpos : 1 ≤ p ^ e₂ := Nat.one_le_pow e₂ p (Fact.out : p.Prime).pos
    exact dvd_mul_of_dvd_left (dvd_pow_self G (by omega)) _
  have halg : f₁.comp f₂ - Polynomial.X ^ (p ^ (e₁ + e₂)) =
      (f₁.comp f₂ - f₁.comp (Polynomial.X ^ (p ^ e₂))) +
      (f₁.comp (Polynomial.X ^ (p ^ e₂)) - Polynomial.X ^ (p ^ (e₁ + e₂))) := by ring
  rw [halg]
  exact dvd_add hd1 hd2

private lemma lookupExp_mem {tbl : List (Nat × Nat)} {e f : ℕ}
    (h : lookupExp tbl e = some f) : (e, f) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupExp] at h
  | cons hd tl ih =>
    rcases hd with ⟨e', f'⟩
    simp only [lookupExp] at h
    split_ifs at h with heq
    · injection h with hf; subst hf
      have : e' = e := by simpa using heq
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private lemma runChain_spec {p n w m nBlocks : ℕ} [Fact p.Prime] {ms : List Nat}
    (hn : 2 ≤ n) (h2np2 : 2 * n * p * p ≤ B)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnb : n ≤ nBlocks * m)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg : ℕ} (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg) :
    ∀ steps tbl tbl',
      (∀ ef ∈ tbl, LimbsBound n p ef.2 ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n ef.2 - Polynomial.X ^ (p ^ ef.1))) →
      runChain p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg m nBlocks (B ^ m) steps tbl = some tbl' →
      ∀ ef ∈ tbl', LimbsBound n p ef.2 ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n ef.2 - Polynomial.X ^ (p ^ ef.1)) := by
  intro steps
  induction steps with
  | nil =>
    intro tbl tbl' htbl h
    simp only [runChain] at h
    injection h with heq; subst heq
    exact htbl
  | cons step rest ih =>
    rcases step with ⟨e1, e2⟩
    intro tbl tbl' htbl h
    simp only [runChain] at h
    cases hl1 : lookupExp tbl e1 with
    | none => simp [hl1] at h
    | some f1 =>
      cases hl2 : lookupExp tbl e2 with
      | none => simp [hl1, hl2] at h
      | some f2 =>
        simp only [hl1, hl2] at h
        cases hc : composeMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg m nBlocks (B ^ m) f1 f2 with
        | none => simp [hc] at h
        | some f3 =>
          simp only [hc] at h
          have hf1 := htbl (e1, f1) (lookupExp_mem hl1)
          have hf2 := htbl (e2, f2) (lookupExp_mem hl2)
          obtain ⟨hf3_b, hf3_comp⟩ :=
            composeMod_spec hn (Fact.out : p.Prime).one_lt h2np2 hm1 hmn hnb hnw hvalid
              hg hgi hf1.1 hf2.1 hc
          have hf3_frob : toPolyZ p (n + 1) gFull ∣
              (toPolyZ p n f3 - Polynomial.X ^ (p ^ (e1 + e2))) := by
            have hfc := frob_compose_dvd hf1.2 hf2.2
            have halg : toPolyZ p n f3 - Polynomial.X ^ (p ^ (e1 + e2)) =
                (toPolyZ p n f3 - (toPolyZ p n f1).comp (toPolyZ p n f2)) +
                ((toPolyZ p n f1).comp (toPolyZ p n f2) - Polynomial.X ^ (p ^ (e1 + e2))) := by ring
            rw [halg]
            exact dvd_add hf3_comp hfc
          refine ih ((e1 + e2, f3) :: tbl) tbl' ?_ h
          intro ef hef
          rcases List.mem_cons.mp hef with rfl | hmem
          · exact ⟨hf3_b, hf3_frob⟩
          · exact htbl ef hmem

-- ============================================================================
-- Layer 5: Ping-pong Hankel Kronecker Krylov soundness
-- ============================================================================

private lemma primeMask280_bit :
    ∀ k : Fin 280, (primeMask280 / 2 ^ k.val) % 2 = if (k.val + 2).Prime then 1 else 0 := by
  decide +kernel

private lemma mkPrimePolysGo_full :
    ∀ (k bits j fwd rev : ℕ),
      fwd < B ^ j →
      (∀ i < j, (toPolyNat j fwd).coeff i < 2) →
      rev < B ^ j →
      (∀ i < j, (toPolyNat j rev).coeff i < 2) →
      let res := mkPrimePolysGo k bits (B ^ j) fwd rev
      LimbsBound (j + k) 2 res.1 ∧
      LimbsBound (j + k) 2 res.2 ∧
      (∀ i < j, (toPolyNat (j + k) res.1).coeff i = (toPolyNat j fwd).coeff i) ∧
      (∀ i < k, (toPolyNat (j + k) res.1).coeff (j + i) = (bits / 2 ^ i) % 2) ∧
      (∀ i < k, (toPolyNat (j + k) res.2).coeff i = (bits / 2 ^ (k - 1 - i)) % 2) ∧
      (∀ i < j, (toPolyNat (j + k) res.2).coeff (k + i) = (toPolyNat j rev).coeff i) := by
  intro k
  induction k with
  | zero =>
    intro bits j fwd rev hfwd hfwd_c hrev hrev_c
    simp only [mkPrimePolysGo, Nat.add_zero]
    refine ⟨⟨hfwd, fun i => ?_⟩, ⟨hrev, fun i => ?_⟩, fun i _ => trivial,
      fun i hi => by omega, fun i hi => by omega, fun i _ => by simp⟩
    · by_cases hi : i < j
      · exact hfwd_c i hi
      · rw [coeff_toPolyNat]; simp [hi]
    · by_cases hi : i < j
      · exact hrev_c i hi
      · rw [coeff_toPolyNat]; simp [hi]
  | succ k ih =>
    intro bits j fwd rev hfwd hfwd_c hrev hrev_c
    simp only [mkPrimePolysGo]
    set b := bits % 2
    have hb2 : b < 2 := Nat.mod_lt bits (by decide)
    have hbB : b < B := lt_of_lt_of_le hb2 (by decide)
    have hpow : B ^ j * B = B ^ (j + 1) := (pow_succ B j).symm
    rw [hpow]
    have hfwd'_lt : fwd + b * B ^ j < B ^ (j + 1) := by
      rw [pow_succ]
      have : b + 1 ≤ B := hbB
      nlinarith
    have hfwd'_split : toPolyNat (j + 1) (fwd + b * B ^ j) =
        toPolyNat j fwd + Polynomial.X ^ j * Polynomial.C b := by
      rw [toPolyNat_split j 1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfwd,
        Nat.add_mul_div_right _ _ (pow_pos B_pos j), Nat.div_eq_of_lt hfwd, zero_add]
      simp [toPolyNat, Nat.mod_eq_of_lt hbB]
    have hfwd'_c : ∀ i < j + 1, (toPolyNat (j + 1) (fwd + b * B ^ j)).coeff i < 2 := by
      intro i hi
      rw [hfwd'_split, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      split_ifs with hge
      · have hij : i = j := by omega
        subst i
        rw [coeff_toPolyNat j fwd j, if_neg (by omega), zero_add, Nat.sub_self,
          Polynomial.coeff_C_zero]
        exact hb2
      · rw [add_zero]
        exact hfwd_c i (by omega)
    have hrev'_lt : rev * B + b < B ^ (j + 1) := by
      rw [pow_succ]
      have : rev + 1 ≤ B ^ j := hrev
      nlinarith
    have hrev'_poly : toPolyNat (j + 1) (rev * B + b) =
        Polynomial.C b + Polynomial.X * toPolyNat j rev := by
      rw [toPolyNat, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbB,
        mul_comm rev B, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hbB, add_zero]
    have hrev'_c : ∀ i < j + 1, (toPolyNat (j + 1) (rev * B + b)).coeff i < 2 := by
      intro i hi
      rw [hrev'_poly, Polynomial.coeff_add]
      cases i with
      | zero => simp [hb2]
      | succ i => simp [hrev_c i (by omega)]
    have hstep := ih (bits / 2) (j + 1) (fwd + b * B ^ j) (rev * B + b) hfwd'_lt hfwd'_c hrev'_lt hrev'_c
    have heq : j + 1 + k = j + (k + 1) := by omega
    rw [heq] at hstep
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstep
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [h3 i (by omega), hfwd'_split, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      simp [show ¬ j ≤ i by omega]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, pow_zero, Nat.div_one]
        rw [h3 j (by omega), hfwd'_split, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        simp [coeff_toPolyNat, b]
      | succ i =>
        have hji : j + (i + 1) = (j + 1) + i := by omega
        rw [hji, h4 i (by omega), Nat.div_div_eq_div_mul, pow_succ']
    · intro i hi
      by_cases hik : i < k
      · rw [h5 i hik, Nat.div_div_eq_div_mul, ← pow_succ']
        have : k - 1 - i + 1 = k + 1 - 1 - i := by omega
        rw [this]
      · have hik_eq : i = k := by omega
        subst i
        have h60 := h6 0 (by omega)
        simp only [Nat.add_zero] at h60
        rw [h60, hrev'_poly]
        simp [b]
    · intro i hi
      have hki : k + 1 + i = k + (i + 1) := by omega
      rw [hki, h6 (i + 1) (by omega), hrev'_poly]
      simp

private lemma mkPrimePolys_spec {len : ℕ} (hlen : len ≤ 280) :
    let res := mkPrimePolys len
    LimbsBound len 2 res.1 ∧
    LimbsBound len 2 res.2 ∧
    (∀ i < len, (toPolyNat len res.1).coeff i = if (i + 2).Prime then 1 else 0) ∧
    (∀ i < len, (toPolyNat len res.2).coeff i = if (len - 1 - i + 2).Prime then 1 else 0) := by
  have hgo := mkPrimePolysGo_full len (primeMask280 % 2 ^ len) 0 0 0
    (by simp) (fun i hi => by omega) (by simp) (fun i hi => by omega)
  simp only [pow_zero, Nat.zero_add] at hgo
  obtain ⟨h1, h2, _, h4, h5, _⟩ := hgo
  have hbit : ∀ t < len, (primeMask280 % 2 ^ len / 2 ^ t) % 2 = if (t + 2).Prime then 1 else 0 := by
    intro t ht
    have hdvd : 2 ^ (t + 1) ∣ 2 ^ len := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have h1 : 2 ^ len = 2 ^ t * (2 * m) := by rw [hm, pow_succ, mul_assoc]
    rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    exact primeMask280_bit ⟨t, by omega⟩
  refine ⟨h1, h2, fun i hi => ?_, fun i hi => ?_⟩
  · simpa [mkPrimePolys] using (h4 i hi).trans (hbit i hi)
  · simpa [mkPrimePolys] using (h5 i hi).trans (hbit (len - 1 - i) (by omega))

private noncomputable def toVecFwd (p n x : ℕ) : Fin n → ZMod p :=
  fun i => (toPolyZ p n x).coeff i.val

private noncomputable def toVecRev (p n x : ℕ) : Fin n → ZMod p :=
  fun i => (toPolyZ p n x).coeff (n - 1 - i.val)

private lemma hankel_even_step {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hn140 : n ≤ 140) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {v : ℕ} (hv : LimbsBound n p v) :
    let pRev := (mkPrimePolys (2 * n - 1)).2
    let vNext := modLimbs4 p ms (((pRev * v) / B ^ (n - 1)) % B ^ n)
    LimbsBound n p vNext ∧
      toVecRev p n vNext = (OeisA69191.primeMatrix (ZMod p) n).mulVec (toVecFwd p n v) := by
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  have h2npB : (2 * n - 1) * 2 * p ≤ B := by
    have h1 : 2 * n - 1 ≤ 2 * n := by omega
    by_cases hp2 : 2 ≤ p
    · have hle : (2 * n - 1) * 2 ≤ 2 * n * p := by nlinarith
      exact le_trans (Nat.mul_le_mul_right p hle) h2np2
    · have hp1 : p = 1 := by omega
      subst hp1
      have : (2 * n - 1) * 2 * 1 ≤ 560 := by omega
      exact le_trans this (by decide)
  obtain ⟨_, hpRev_b, _, hpRev_c⟩ := mkPrimePolys_spec (len := 2 * n - 1) (by omega)
  set pRev := (mkPrimePolys (2 * n - 1)).2
  obtain ⟨hprod_b, hprod_p⟩ := toPolyNat_mul_aux hpRev_b hv (by omega) (by omega) h2npB
  have hdeg_eq : (2 * n - 1) + n - 1 = 3 * n - 2 := by omega
  rw [hdeg_eq] at hprod_b hprod_p
  have hmod_lt : ((pRev * v) / B ^ (n - 1)) % B ^ n < B ^ n := Nat.mod_lt _ (pow_pos B_pos n)
  obtain ⟨hvN_b, hvN_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hmod_lt
  refine ⟨hvN_b, ?_⟩
  ext i
  simp only [toVecRev, hvN_z, Matrix.mulVec, dotProduct, OeisA69191.primeMatrix, toVecFwd]
  have hcoeff_slice :
      (toPolyNat n (((pRev * v) / B ^ (n - 1)) % B ^ n)).coeff (n - 1 - i.val) =
      (toPolyNat (3 * n - 2) (pRev * v)).coeff (2 * n - 2 - i.val) := by
    have hsplit1 := congrArg (fun P => P.coeff (2 * n - 2 - i.val))
      (toPolyNat_split (n - 1) (2 * n - 1) (pRev * v))
    have hsum1 : n - 1 + (2 * n - 1) = 3 * n - 2 := by omega
    rw [hsum1, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hsplit1
    have hle1 : n - 1 ≤ 2 * n - 2 - i.val := by omega
    have hnot1 : ¬ 2 * n - 2 - i.val < n - 1 := by omega
    rw [coeff_toPolyNat (n - 1)] at hsplit1
    simp only [hnot1, hle1, ↓reduceIte, zero_add] at hsplit1
    have hsub1 : 2 * n - 2 - i.val - (n - 1) = n - 1 - i.val := by omega
    rw [hsub1] at hsplit1
    have hsplit2 := congrArg (fun P => P.coeff (n - 1 - i.val))
      (toPolyNat_split n (n - 1) ((pRev * v) / B ^ (n - 1)))
    have hsum2 : n + (n - 1) = 2 * n - 1 := by omega
    rw [hsum2, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hsplit2
    have hnot2 : ¬ n ≤ n - 1 - i.val := by omega
    simp only [hnot2, ↓reduceIte, add_zero] at hsplit2
    rw [← hsplit2, ← hsplit1]
  rw [toPolyZ, Polynomial.coeff_map, hcoeff_slice, hprod_p, Polynomial.coeff_mul, map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (Nat.castRingHom (ZMod p))
      ((toPolyNat (2 * n - 1) pRev).coeff a * (toPolyNat n v).coeff b))]
  rw [← Finset.sum_range_reflect]
  have hsub : Finset.range n ⊆ Finset.range (2 * n - 2 - i.val + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun r hr hnot => by
    rw [Finset.mem_range] at hr hnot
    have hge : ¬ r < n := hnot
    have hr_eq : 2 * n - 2 - i.val - (2 * n - 2 - i.val + 1 - 1 - r) = r := by omega
    rw [hr_eq]
    simp [coeff_toPolyNat, hge])]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  have hr1 : 2 * n - 2 - i.val + 1 - 1 - r.val = 2 * n - 2 - i.val - r.val := by omega
  have hr2 : 2 * n - 2 - i.val - (2 * n - 2 - i.val - r.val) = r.val := by omega
  rw [hr1, hr2]
  have hidx : 2 * n - 2 - i.val - r.val < 2 * n - 1 := by omega
  rw [map_mul, hpRev_c _ hidx]
  have harg : 2 * n - 1 - 1 - (2 * n - 2 - i.val - r.val) + 2 = i.val + r.val + 2 := by omega
  rw [harg]
  split_ifs <;> simp [toPolyZ]

private lemma hankel_odd_step {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hn140 : n ≤ 140) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {v : ℕ} (hv : LimbsBound n p v) :
    let pFwd := (mkPrimePolys (2 * n - 1)).1
    let vNext := modLimbs4 p ms (((pFwd * v) / B ^ (n - 1)) % B ^ n)
    LimbsBound n p vNext ∧
      toVecFwd p n vNext = (OeisA69191.primeMatrix (ZMod p) n).mulVec (toVecRev p n v) := by
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  have h2npB : (2 * n - 1) * 2 * p ≤ B := by
    have h1 : 2 * n - 1 ≤ 2 * n := by omega
    by_cases hp2 : 2 ≤ p
    · have hle : (2 * n - 1) * 2 ≤ 2 * n * p := by nlinarith
      exact le_trans (Nat.mul_le_mul_right p hle) h2np2
    · have hp1 : p = 1 := by omega
      subst hp1
      have : (2 * n - 1) * 2 * 1 ≤ 560 := by omega
      exact le_trans this (by decide)
  obtain ⟨hpFwd_b, _, hpFwd_c, _⟩ := mkPrimePolys_spec (len := 2 * n - 1) (by omega)
  set pFwd := (mkPrimePolys (2 * n - 1)).1
  obtain ⟨hprod_b, hprod_p⟩ := toPolyNat_mul_aux hpFwd_b hv (by omega) (by omega) h2npB
  have hdeg_eq : (2 * n - 1) + n - 1 = 3 * n - 2 := by omega
  rw [hdeg_eq] at hprod_b hprod_p
  have hmod_lt : ((pFwd * v) / B ^ (n - 1)) % B ^ n < B ^ n := Nat.mod_lt _ (pow_pos B_pos n)
  obtain ⟨hvN_b, hvN_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hmod_lt
  refine ⟨hvN_b, ?_⟩
  ext i
  simp only [toVecFwd, hvN_z, Matrix.mulVec, dotProduct, OeisA69191.primeMatrix, toVecRev]
  have hcoeff_slice :
      (toPolyNat n (((pFwd * v) / B ^ (n - 1)) % B ^ n)).coeff i.val =
      (toPolyNat (3 * n - 2) (pFwd * v)).coeff (n - 1 + i.val) := by
    have hsplit1 := congrArg (fun P => P.coeff (n - 1 + i.val))
      (toPolyNat_split (n - 1) (2 * n - 1) (pFwd * v))
    have hsum1 : n - 1 + (2 * n - 1) = 3 * n - 2 := by omega
    rw [hsum1, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hsplit1
    have hle1 : n - 1 ≤ n - 1 + i.val := by omega
    have hnot1 : ¬ n - 1 + i.val < n - 1 := by omega
    rw [coeff_toPolyNat (n - 1)] at hsplit1
    simp only [hnot1, hle1, ↓reduceIte, zero_add, Nat.add_sub_cancel_left] at hsplit1
    have hsplit2 := congrArg (fun P => P.coeff i.val)
      (toPolyNat_split n (n - 1) ((pFwd * v) / B ^ (n - 1)))
    have hsum2 : n + (n - 1) = 2 * n - 1 := by omega
    rw [hsum2, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hsplit2
    have hnot2 : ¬ n ≤ i.val := by omega
    simp only [hnot2, ↓reduceIte, add_zero] at hsplit2
    rw [← hsplit2, ← hsplit1]
  rw [toPolyZ, Polynomial.coeff_map, hcoeff_slice, hprod_p, Polynomial.coeff_mul, map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (Nat.castRingHom (ZMod p))
      ((toPolyNat (2 * n - 1) pFwd).coeff a * (toPolyNat n v).coeff b))]
  rw [← Finset.sum_range_reflect]
  have hsub : Finset.range n ⊆ Finset.range (n - 1 + i.val + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun r hr hnot => by
    rw [Finset.mem_range] at hr hnot
    have hge : ¬ r < n := hnot
    have hr_eq : n - 1 + i.val - (n - 1 + i.val + 1 - 1 - r) = r := by omega
    rw [hr_eq]
    simp [coeff_toPolyNat, hge])]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hr1 : n - 1 + i.val + 1 - 1 - (n - (r.val + 1)) = i.val + r.val := by omega
  have hr2 : n - 1 + i.val - (i.val + r.val) = n - 1 - r.val := by omega
  rw [hr1, hr2]
  have hidx : i.val + r.val < 2 * n - 1 := by omega
  rw [map_mul, hpFwd_c _ hidx]
  split_ifs <;> simp [toPolyZ]

private lemma krylovLoop_spec {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hn140 : n ≤ 140) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hn2p2 : (n + 2) * p * p ≤ B) (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    (gFull : ℕ) (_hg : LimbsBound (n + 1) p gFull) :
    let A := OeisA69191.primeMatrix (ZMod p) n
    let e0 : Fin n → ZMod p := Pi.single ⟨0, by omega⟩ 1
    ∀ (k j : ℕ) (isEven : Bool) (v gRem accE accO ME MO : ℕ),
      j + k = n + 1 →
      isEven = decide (j % 2 = 0) →
      LimbsBound n p v →
      (if isEven then toVecFwd p n v else toVecRev p n v) = (A ^ j).mulVec e0 →
      LimbsBound k p gRem →
      (∀ t < k, (toPolyNat k gRem).coeff t = (toPolyNat (n + 1) gFull).coeff (j + t)) →
      LimbsBound n ME accE →
      LimbsBound n MO accO →
      ME + k * (p * p) ≤ B →
      MO + k * (p * p) ≤ B →
      let res := krylovLoop p ms (B ^ n) (B ^ (n - 1)) (mkPrimePolys (2 * n - 1)).1
        (mkPrimePolys (2 * n - 1)).2 k isEven v gRem accE accO
      res.1 < B ^ n ∧ res.2 < B ^ n ∧
      toVecFwd p n res.1 + toVecRev p n res.2 =
        toVecFwd p n accE + toVecRev p n accO +
        ∑ t ∈ Finset.range k,
          ((toPolyZ p (n + 1) gFull).coeff (j + t)) • ((A ^ (j + t)).mulVec e0) := by
  intro A e0 k
  induction k with
  | zero =>
    intro j isEven v gRem accE accO ME MO _ _ _ _ _ _ haccE haccO _ _
    simp only [krylovLoop, Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨haccE.1, haccO.1, trivial⟩
  | succ k ih =>
    intro j isEven v gRem accE accO ME MO hjk heven hv_b hv_eq hgRem_b hgRem_c haccE haccO hME hMO
    simp only [krylovLoop]
    have hgk_lt : gRem % B < p := by
      have := hgRem_b.2 0; rw [coeff_toPolyNat] at this; simpa using this
    have hgk_eq : ((gRem % B : ℕ) : ZMod p) = (toPolyZ p (n + 1) gFull).coeff j := by
      have h0 := hgRem_c 0 (by omega)
      rw [coeff_toPolyNat] at h0
      simp only [Nat.zero_lt_succ, ↓reduceIte, pow_zero, Nat.div_one, Nat.add_zero] at h0
      rw [toPolyZ, Polynomial.coeff_map, ← h0]; rfl
    have hgRem'_b : LimbsBound k p (gRem / B) := by
      have hsp := limbsBound_div (k₁ := 1) (k₂ := k) (by simpa [add_comm] using hgRem_b)
      simpa using hsp
    have hgRem'_c : ∀ t < k, (toPolyNat k (gRem / B)).coeff t =
        (toPolyNat (n + 1) gFull).coeff ((j + 1) + t) := by
      intro t ht
      have h := hgRem_c (t + 1) (by omega)
      rw [coeff_toPolyNat, coeff_toPolyNat] at h ⊢
      simp only [ht, show t + 1 < k + 1 by omega, ↓reduceIte] at h ⊢
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have : j + (t + 1) = j + 1 + t := by omega
      rw [← this, h]
    have hppB : p * p ≤ B := by nlinarith
    have hME_step : ME + p * p ≤ B := by nlinarith
    have hMO_step : MO + p * p ≤ B := by nlinarith
    have hME_next : (ME + p * p) + k * (p * p) ≤ B := by
      have : (k + 1) * (p * p) = p * p + k * (p * p) := by ring
      omega
    have hMO_next : (MO + p * p) + k * (p * p) ≤ B := by
      have : (k + 1) * (p * p) = p * p + k * (p * p) := by ring
      omega
    have hME_keep : ME + k * (p * p) ≤ B := by
      have : k * (p * p) ≤ (k + 1) * (p * p) := Nat.mul_le_mul_right _ (Nat.le_succ k)
      omega
    have hMO_keep : MO + k * (p * p) ≤ B := by
      have : k * (p * p) ≤ (k + 1) * (p * p) := Nat.mul_le_mul_right _ (Nat.le_succ k)
      omega
    have hsum_split : ∑ t ∈ Finset.range (k + 1),
          ((toPolyZ p (n + 1) gFull).coeff (j + t)) • ((A ^ (j + t)).mulVec e0) =
        ((toPolyZ p (n + 1) gFull).coeff j) • ((A ^ j).mulVec e0) +
        ∑ t ∈ Finset.range k,
          ((toPolyZ p (n + 1) gFull).coeff ((j + 1) + t)) • ((A ^ ((j + 1) + t)).mulVec e0) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      have : j + (t + 1) = j + 1 + t := by omega
      rw [this]
    cases isEven with
    | true =>
      simp only [↓reduceIte] at hv_eq ⊢
      have heven_next : false = decide ((j + 1) % 2 = 0) := by
        have : j % 2 = 0 := by simpa using heven.symm
        simp [show (j + 1) % 2 ≠ 0 by omega]
      obtain ⟨hvN_b, hvN_eq⟩ := hankel_even_step hn hn140 hp h2np2 hnw hvalid hv_b
      have hvN_pow : toVecRev p n (modLimbs4 p ms (((mkPrimePolys (2 * n - 1)).2 * v / B ^ (n - 1)) % B ^ n)) =
          (A ^ (j + 1)).mulVec e0 := by
        rw [hvN_eq, hv_eq, pow_succ', Matrix.mulVec_mulVec]
      set gk := gRem % B
      set accE' := if gk == 0 then accE else accE + gk * v
      have haccE' : LimbsBound n (ME + p * p) accE' ∧
          toVecFwd p n accE' = toVecFwd p n accE + ((gk : ℕ) : ZMod p) • toVecFwd p n v := by
        dsimp only [accE']
        by_cases hgk0 : gk == 0
        · simp only [hgk0, ↓reduceIte]
          have h0 : gk = 0 := by simpa using hgk0
          rw [h0]; simp [limbsBound_mono_M (Nat.le_add_right ME (p * p)) haccE]
        · simp only [hgk0, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hcb_b, hcb_p⟩ := toPolyNat_scalar_mul hgk_lt hv_b hppB
          obtain ⟨hadd_b, hadd_p⟩ := toPolyNat_add haccE hcb_b hME_step
          refine ⟨hadd_b, ?_⟩
          ext i
          simp only [toVecFwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toPolyZ,
            hadd_p, hcb_p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.coeff_add, Polynomial.coeff_C_mul]
          rfl
      have hstep := ih (j + 1) false _ (gRem / B) accE' accO (ME + p * p) MO
        (by omega) heven_next hvN_b (by simpa using hvN_pow) hgRem'_b hgRem'_c
        haccE'.1 haccO hME_next hMO_keep
      obtain ⟨h1, h2, h3⟩ := hstep
      refine ⟨h1, h2, ?_⟩
      rw [h3, haccE'.2, hv_eq, hgk_eq, hsum_split]
      abel
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv_eq ⊢
      have heven_next : true = decide ((j + 1) % 2 = 0) := by
        have : j % 2 ≠ 0 := by simpa using heven.symm
        simp [show (j + 1) % 2 = 0 by omega]
      obtain ⟨hvN_b, hvN_eq⟩ := hankel_odd_step hn hn140 hp h2np2 hnw hvalid hv_b
      have hvN_pow : toVecFwd p n (modLimbs4 p ms (((mkPrimePolys (2 * n - 1)).1 * v / B ^ (n - 1)) % B ^ n)) =
          (A ^ (j + 1)).mulVec e0 := by
        rw [hvN_eq, hv_eq, pow_succ', Matrix.mulVec_mulVec]
      set gk := gRem % B
      set accO' := if gk == 0 then accO else accO + gk * v
      have haccO' : LimbsBound n (MO + p * p) accO' ∧
          toVecRev p n accO' = toVecRev p n accO + ((gk : ℕ) : ZMod p) • toVecRev p n v := by
        dsimp only [accO']
        by_cases hgk0 : gk == 0
        · simp only [hgk0, ↓reduceIte]
          have h0 : gk = 0 := by simpa using hgk0
          rw [h0]; simp [limbsBound_mono_M (Nat.le_add_right MO (p * p)) haccO]
        · simp only [hgk0, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hcb_b, hcb_p⟩ := toPolyNat_scalar_mul hgk_lt hv_b hppB
          obtain ⟨hadd_b, hadd_p⟩ := toPolyNat_add haccO hcb_b hMO_step
          refine ⟨hadd_b, ?_⟩
          ext i
          simp only [toVecRev, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toPolyZ,
            hadd_p, hcb_p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.coeff_add, Polynomial.coeff_C_mul]
          rfl
      have hstep := ih (j + 1) true _ (gRem / B) accE accO' ME (MO + p * p)
        (by omega) heven_next hvN_b (by simpa using hvN_pow) hgRem'_b hgRem'_c
        haccE haccO'.1 hME_keep hMO_next
      obtain ⟨h1, h2, h3⟩ := hstep
      refine ⟨h1, h2, ?_⟩
      rw [h3, haccO'.2, hv_eq, hgk_eq, hsum_split]
      abel

private lemma checkAntiSumZero_spec {p : ℕ} :
    ∀ k aE aO, aO < B ^ k →
      checkAntiSumZero p k aE aO (B ^ (k - 1)) = true →
      ∀ i < k, (((aE / B ^ i) % B + (aO / B ^ (k - 1 - i)) % B : ℕ) : ZMod p) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ i hi
    omega
  | succ k ih =>
    intro aE aO haO h i hi
    simp only [checkAntiSumZero, Nat.add_sub_cancel] at h
    by_cases hne : (aE % B + aO / B ^ k) % p != 0
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have h0 : (aE % B + aO / B ^ k) % p = 0 := by
        simpa [bne_iff_ne] using hne
      have hdiv_lt : aO / B ^ k < B := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos k), ← pow_succ']
        exact haO
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_sub_cancel, Nat.mod_eq_of_lt hdiv_lt]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
      | succ i =>
        have hi' : i < k := by omega
        have hk_pos : 1 ≤ k := by omega
        have hpow_div : B ^ k / B = B ^ (k - 1) := by
          have : B ^ k = B ^ (k - 1) * B := by rw [← pow_succ]; congr 1; omega
          rw [this, Nat.mul_div_cancel _ B_pos]
        rw [hpow_div] at h
        have hrec := ih (aE / B) (aO % B ^ k) (Nat.mod_lt _ (pow_pos B_pos k)) h i hi'
        have he1 : aE / B / B ^ i = aE / B ^ (i + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        have hsub_eq : k - 1 - i = k - (i + 1) := by omega
        have hmod_div : (aO % B ^ k) / B ^ (k - 1 - i) % B = (aO / B ^ (k - 1 - i)) % B := by
          have hdvd : B ^ (k - 1 - i + 1) ∣ B ^ k := Nat.pow_dvd_pow B (by omega)
          obtain ⟨t, ht⟩ := hdvd
          have h1 : B ^ k = B ^ (k - 1 - i) * (B * t) := by rw [ht, pow_succ, mul_assoc]
          rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
        rw [he1, hmod_div, hsub_eq] at hrec
        exact hrec

private lemma checkKrylov_spec {p n w : ℕ} [Fact p.Prime] {ms : List Nat}
    (hn : 2 ≤ n) (hn140 : n ≤ 140) (h2np2 : 2 * n * p * p ≤ B)
    (hn2p2 : (n + 2) * p * p ≤ B) (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull : ℕ} (hg : LimbsBound (n + 1) p gFull)
    (hchk : checkKrylov n p ms (B ^ n) (B ^ (n - 1)) gFull = true) :
    (Polynomial.aeval (OeisA69191.primeMatrix (ZMod p) n) (toPolyZ p (n + 1) gFull)).mulVec
      (Pi.single ⟨0, by omega⟩ (1 : ZMod p)) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  set A := OeisA69191.primeMatrix (ZMod p) n
  set e0 : Fin n → ZMod p := Pi.single ⟨0, by omega⟩ 1
  simp only [checkKrylov] at hchk
  have hv0_b : LimbsBound n p 1 := limbsBound_one (by omega) hp1
  have hv0_eq : toVecFwd p n 1 = (A ^ 0).mulVec e0 := by
    rw [pow_zero, Matrix.one_mulVec]
    ext i
    simp only [toVecFwd, e0, Pi.single_apply]
    rw [toPolyZ_one (by omega), Polynomial.coeff_one]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp
    · have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp [hi0, hne]
  have h0_b : LimbsBound n 1 0 := ⟨pow_pos B_pos n, fun i => by simp [toPolyNat_zero]⟩
  have hM : 1 + (n + 1) * (p * p) ≤ B := by
    have : 1 ≤ p * p := by nlinarith
    nlinarith
  have hloop := krylovLoop_spec hn hn140 hp h2np2 hn2p2 hnw hvalid gFull hg
    (n + 1) 0 true 1 gFull 0 0 1 1 (by omega) rfl hv0_b (by rw [if_pos rfl]; exact hv0_eq)
    hg (fun t _ => by simp) h0_b h0_b hM hM
  obtain ⟨hE_lt, hO_lt, hsum⟩ := hloop
  have hzero0 : toVecFwd p n 0 + toVecRev p n 0 = 0 := by
    ext i; simp [toVecFwd, toVecRev, toPolyZ_zero]
  rw [hzero0, zero_add] at hsum
  simp only [Nat.zero_add] at hsum
  have hzero : toVecFwd p n (krylovLoop p ms (B ^ n) (B ^ (n - 1)) (mkPrimePolys (2 * n - 1)).1
      (mkPrimePolys (2 * n - 1)).2 (n + 1) true 1 gFull 0 0).1 +
      toVecRev p n (krylovLoop p ms (B ^ n) (B ^ (n - 1)) (mkPrimePolys (2 * n - 1)).1
      (mkPrimePolys (2 * n - 1)).2 (n + 1) true 1 gFull 0 0).2 = 0 := by
    have hanti := checkAntiSumZero_spec n _ _ hO_lt hchk
    ext i
    simp only [Pi.add_apply, Pi.zero_apply, toVecFwd, toVecRev, coeff_toPolyZ, i.isLt,
      show n - 1 - i.val < n by omega, ↓reduceIte]
    have hi := hanti i.val i.isLt
    rw [Nat.cast_add] at hi
    exact hi
  rw [hzero] at hsum
  have hg_deg : (toPolyZ p (n + 1) gFull).natDegree < n + 1 := by
    by_cases hg0 : toPolyZ p (n + 1) gFull = 0
    · simp [hg0]
    · apply lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => ?_)) (Nat.lt_succ_self n)
      rw [coeff_toPolyZ]; simp [show ¬ m < n + 1 by omega]
  have haeval : (Polynomial.aeval A (toPolyZ p (n + 1) gFull)).mulVec e0 =
      ∑ t ∈ Finset.range (n + 1),
        ((toPolyZ p (n + 1) gFull).coeff t) • ((A ^ t).mulVec e0) := by
    rw [Polynomial.aeval_eq_sum_range' hg_deg]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [haeval]
  exact hsum.symm

-- ============================================================================
-- Master certification theorem
-- ============================================================================

theorem irreducible_of_cert (n p gP gInvP : ℕ) (steps usP : List (ℕ × ℕ))
    (hchk : checkAll n p gP gInvP steps usP = true) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  simp only [checkAll] at hchk
  split_ifs at hchk with h1 h2 h3 h4 h5 h6
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 h5
  obtain ⟨⟨⟨⟨hn2, hn140⟩, hp_bool⟩, hn2p2⟩, h2np2⟩ := h1
  obtain ⟨hgP_lt, hgiP_lt⟩ := h2
  obtain ⟨hd1_ge, hd4_ge⟩ := h3
  have hkrylov_b := h4
  obtain ⟨⟨⟨hm1, hmn⟩, hnb⟩, _⟩ := h5
  have hcovers := h6
  have hp_prime : p.Prime := isPrime_sound hp_bool
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  set d1 := ceilLog2 n
  set d4 := ceilLog2 ((n + 3) / 4)
  set uPows := mkUnpackPows d1 B p []
  set pows4 := mkPows4 d4 (B2 * B2) []
  set gLo := unpackDC uPows gP
  set gFull := gLo + B ^ n
  set gInvNeg := unpackDC uPows gInvP
  have huValid : UnpackPowsValid p (2 ^ d1) uPows := by
    simpa [uPows] using mkUnpackPows_valid p d1 0 [] UnpackPowsValid.nil
  have hp4Valid : Pows4Valid (4 * 2 ^ d4) pows4 := by
    have hB4 : B2 * B2 = B ^ (4 * 2 ^ 0) := by simp [B2]; ring
    simpa [pows4, hB4] using mkPows4_valid d4 0 [] Pows4Valid.nil
  have hgLo_b : LimbsBound n p gLo := unpackDC_limbsBound_n hp_pos hpB hd1_ge huValid hgP_lt
  have hgi_b : LimbsBound n p gInvNeg := unpackDC_limbsBound_n hp_pos hpB hd1_ge huValid hgiP_lt
  have hgFull_b : LimbsBound (n + 1) p gFull ∧
      toPolyZ p (n + 1) gFull = toPolyZ p n gLo + Polynomial.X ^ n := by
    have hlt : gLo + B ^ n < B ^ (n + 1) := by
      rw [pow_succ]
      have : 2 ≤ B := B_gt_one
      have : gLo < B ^ n := hgLo_b.1
      nlinarith
    have hsp : toPolyNat (n + 1) gFull = toPolyNat n gLo + Polynomial.X ^ n := by
      rw [toPolyNat_split n 1 gFull]
      have hmod : gFull % B ^ n = gLo := by
        simp only [gFull]
        have : gLo + B ^ n = gLo + 1 * B ^ n := by ring
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgLo_b.1]
      have hdiv : gFull / B ^ n = 1 := by
        simp only [gFull]
        have : gLo + B ^ n = gLo + 1 * B ^ n := by ring
        rw [this, Nat.add_mul_div_right _ _ (pow_pos B_pos n), Nat.div_eq_of_lt hgLo_b.1, zero_add]
      rw [hmod, hdiv]
      simp [toPolyNat, Nat.mod_eq_of_lt B_gt_one]
    refine ⟨⟨hlt, fun i => ?_⟩, ?_⟩
    · rw [hsp, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      split_ifs with hin
      · subst i
        rw [coeff_toPolyNat n gLo n, if_neg (by omega), zero_add]
        exact hp_gt1
      · rw [add_zero]; exact hgLo_b.2 i
    · simp only [toPolyZ, hsp, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
  set g := toPolyZ p (n + 1) gFull
  have hgLo_deg : ∀ i ≥ n, (toPolyZ p n gLo).coeff i = 0 := fun i hi => by
    rw [coeff_toPolyZ]; simp [show ¬ i < n by omega]
  have hg_deg : g.natDegree = n := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [hgFull_b.2, Polynomial.coeff_add, Polynomial.coeff_X_pow, hgLo_deg i (by omega)]
      simp [show i ≠ n by omega]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgFull_b.2, Polynomial.coeff_add, Polynomial.coeff_X_pow, hgLo_deg n le_rfl]
      simp
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hgFull_b.2,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, hgLo_deg n le_rfl]
    simp
  cases hpow1 : powModAux p pows4 (B ^ n) (B ^ (n - 1)) gFull gInvNeg 16 p 1 B with
  | none => simp [hpow1] at hchk
  | some h1 =>
    simp only [hpow1] at hchk
    cases hchain : runChain p pows4 (B ^ n) (B ^ (n - 1)) gFull gInvNeg
        (Nat.sqrt n + 1) ((n + (Nat.sqrt n + 1) - 1) / (Nat.sqrt n + 1))
        (B ^ (Nat.sqrt n + 1)) steps [(1, h1)] with
    | none => simp only [hchain, Bool.false_eq_true] at hchk
    | some tbl =>
      simp only [hchain] at hchk
      cases hlookn : lookupExp tbl n with
      | none => simp [hlookn] at hchk
      | some xn =>
        simp only [hlookn] at hchk
        by_cases hxn : xn == B
        · simp only [hxn, ↓reduceIte] at hchk
          have hxn_eq : xn = B := by simpa using hxn
          subst hxn_eq
          obtain ⟨hh1_b, hh1_d⟩ := powModAux_spec hn2 hp_pos h2np2 hd4_ge hp4Valid
            hgFull_b.1 hgi_b 16 p 1 B h1 (limbsBound_one (by omega) hp_gt1)
            (limbsBound_X hn2 hp_gt1) hpow1
          rw [toPolyZ_one (by omega), one_mul, toPolyZ_X hn2] at hh1_d
          have htbl0 : ∀ ef ∈ ([(1, h1)] : List (Nat × Nat)), LimbsBound n p ef.2 ∧
              g ∣ (toPolyZ p n ef.2 - Polynomial.X ^ (p ^ ef.1)) := by
            intro ef hef
            simp only [List.mem_singleton] at hef
            subst hef
            simpa [pow_one] using ⟨hh1_b, hh1_d⟩
          have htbl := runChain_spec hn2 h2np2 hm1 hmn hnb hd4_ge hp4Valid
            hgFull_b.1 hgi_b steps [(1, h1)] tbl htbl0 hchain
          have hfrob : g ∣ Polynomial.X ^ (p ^ n) - Polynomial.X := by
            have hmem := htbl (n, B) (lookupExp_mem hlookn)
            rw [toPolyZ_X hn2] at hmem
            have hneg : (Polynomial.X : (ZMod p)[X]) ^ (p ^ n) - Polynomial.X =
                -(Polynomial.X - Polynomial.X ^ (p ^ n)) := by ring
            rw [hneg]
            exact dvd_neg.mpr hmem.2
          have hcop : ∀ q : ℕ, q.Prime → q ∣ n →
              IsCoprime (Polynomial.X ^ (p ^ (n / q)) - Polynomial.X) g := by
            intro q hqp hqdvd
            have hqmem : q ∈ usP.map Prod.fst := checkCoversPrimes_sound hcovers q hqp hqdvd
            obtain ⟨⟨q', uP⟩, hmem_us, hqq'⟩ := List.mem_map.mp hqmem
            simp only at hqq'
            subst q'
            simp only [List.all_eq_true] at hchk
            have hqchk := hchk (q, uP) hmem_us
            simp only at hqchk
            by_cases huP : uP < p ^ n
            · simp only [huP, ↓reduceIte] at hqchk
              cases hlookq : lookupExp tbl (n / q) with
              | none => simp [hlookq] at hqchk
              | some xq =>
                simp only [hlookq] at hqchk
                cases hbez : mulMod p pows4 (B ^ n) (B ^ (n - 1)) gFull gInvNeg
                    (unpackDC uPows uP) (subX p xq) with
                | none => simp [hbez] at hqchk
                | some r =>
                  simp only [hbez, beq_iff_eq] at hqchk
                  subst hqchk
                  have hxq := htbl (n / q, xq) (lookupExp_mem hlookq)
                  have hu_b : LimbsBound n p (unpackDC uPows uP) :=
                    unpackDC_limbsBound_n hp_pos hpB hd1_ge huValid huP
                  obtain ⟨hsub_b, hsub_z⟩ := subX_spec hn2 hp_pos hpB hxq.1
                  obtain ⟨_, hbez_d⟩ := mulMod_spec hn2 hp_pos h2np2 hd4_ge hp4Valid
                    hgFull_b.1 hgi_b hu_b hsub_b hbez
                  rw [toPolyZ_one (by omega), hsub_z] at hbez_d
                  obtain ⟨k₁, hk₁⟩ := hbez_d
                  obtain ⟨k₂, hk₂⟩ := hxq.2
                  refine ⟨toPolyZ p n (unpackDC uPows uP), k₁ + toPolyZ p n (unpackDC uPows uP) * k₂, ?_⟩
                  linear_combination -hk₁ - toPolyZ p n (unpackDC uPows uP) * hk₂
            · simp [huP] at hqchk
          have hg_irr : Irreducible g := irreducible_of_rabin (by omega) hg_monic hg_deg hfrob hcop
          have hann := checkKrylov_spec hn2 hn140 h2np2 hn2p2 hd4_ge hp4Valid hgFull_b.1 hkrylov_b
          have he0_ne : (Pi.single ⟨0, by omega⟩ (1 : ZMod p) : Fin n → ZMod p) ≠ 0 := by
            intro h0
            have := congrFun h0 ⟨0, by omega⟩
            simp at this
          have hcp := charpoly_eq_of_irreducible_annihilates_vec
            (OeisA69191.primeMatrix (ZMod p) n) g hg_monic hg_deg hg_irr _ he0_ne hann
          exact irreducible_primeMatrix_of_mod_prime (hcp ▸ hg_irr)
        · simp [hxn] at hchk

private theorem case_24 : Irreducible (OeisA69191.primeMatrix ℚ 24).charpoly :=
  irreducible_of_cert 24 37 0x208739ef68333503ce01dd314a6f62e4 0x20995a58fbdef8c33e1dc4de33321348
    [(1, 1), (2, 2), (4, 4), (8, 4), (12, 12)]
    [(2, 0xefbd06c806bff62517f8ec0eedbfda), (3, 0x2b497068caba7fd465982011900ac6b)]
    (by decide +kernel)

private theorem case_25 : Irreducible (OeisA69191.primeMatrix ℚ 25).charpoly :=
  irreducible_of_cert 25 109 0x249e0dd3652d3820b316b158c6576471bee1b6340da 0x24df9f9970486483307735b958799f667206fe21a8e
    [(1, 1), (2, 2), (1, 4), (5, 5), (10, 10), (5, 20)]
    [(5, 0x31385d3eb7e99db888e7ab3e3ce022220494d6c766)]
    (by decide +kernel)

private theorem case_26 : Irreducible (OeisA69191.primeMatrix ℚ 26).charpoly :=
  irreducible_of_cert 26 5 0x10f6b438061f68aa 0x148ce78f61259651
    [(1, 1), (2, 2), (4, 4), (8, 4), (12, 1), (13, 13)]
    [(2, 0x5f7d65a80fb9e3d), (13, 0x1473f4958cd82ae5)]
    (by decide +kernel)

private theorem case_27 : Irreducible (OeisA69191.primeMatrix ℚ 27).charpoly :=
  irreducible_of_cert 27 109 0x6a190684e7be75db46501012d25ade9974e99c193a81b2 0x6af49f56ef0d6762dec7f37245cc14fca79f37ed215eb2
    [(1, 1), (2, 2), (4, 4), (1, 8), (9, 9), (9, 18)]
    [(3, 0x11bb4ad09c30f053b2d6be7a5c25a1f6a9fffb2049e9ba)]
    (by decide +kernel)

private theorem case_28 : Irreducible (OeisA69191.primeMatrix ℚ 28).charpoly :=
  irreducible_of_cert 28 19 0x77e4f6084cafd181a10c3afe240a23 0x7ac661577c9cca4faee058a428b5b6
    [(1, 1), (2, 2), (2, 1), (3, 4), (7, 7), (14, 14)]
    [(2, 0x152f13ad24bebdc07ce502eeb828ba), (7, 0x79958c4c806a351d83d50ae63d1a19)]
    (by decide +kernel)

private theorem case_29 : Irreducible (OeisA69191.primeMatrix ℚ 29).charpoly :=
  irreducible_of_cert 29 83 0x1d40d5ff1591660ab7d5b6eb833794a83cb3e33a09710e8 0x1d5db1642201feeb6d1403ca7732b3e900f2edb836ffd1e
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 8), (24, 4), (28, 1)]
    [(29, 0x1cc16160665a32213bf20fdd6a78004b6acaecd23c0446f)]
    (by decide +kernel)

private theorem case_30 : Irreducible (OeisA69191.primeMatrix ℚ 30).charpoly :=
  irreducible_of_cert 30 433 0x6b5259da93c2cd00f2ad46f771d187b909ea032cea1ef5167ac46c215aab79c7e3 0x6b636e3451cd94702b172a3704b878fad066048098ce325592d50daf5a84835efa
    [(1, 1), (1, 2), (3, 3), (3, 2), (5, 5), (10, 5), (15, 15)]
    [(2, 0x448db7708b346f5bba256013d84e3900b4cea2569af561dd7b8216bb8eb853056c), (3, 0x1ceefb3907679f4ff7be21086d7ee8b5cfd9d988a97ce946d5a890165e0c832289), (5, 0x9c3ebec753be2730a94ccbb9f9d26882c0ffda4c94c74b35c54e0eb001780eaa1)]
    (by decide +kernel)

private theorem case_31 : Irreducible (OeisA69191.primeMatrix ℚ 31).charpoly :=
  irreducible_of_cert 31 11 0x9426692c04e476b29cf606a4fac 0x970c28ffd60a75701bc04a62cc3
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 8), (24, 4), (28, 2), (30, 1)]
    [(31, 0x66dfa39cf6de2f80eee6646c0f2)]
    (by decide +kernel)

private theorem case_32 : Irreducible (OeisA69191.primeMatrix ℚ 32).charpoly :=
  irreducible_of_cert 32 97 0x92391bb2782a8d4f6c5e9c05e86e35cbd0714b9301031f68e0185 0x92be6e8eb3d9d2603f59f6cbf9734e030ba3396e5bc3bdb5d9777
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16)]
    [(2, 0x6f0f82396671afb4b0c3fb0c0f392f2e7e14a9ab585580831465)]
    (by decide +kernel)

private theorem case_33 : Irreducible (OeisA69191.primeMatrix ℚ 33).charpoly :=
  irreducible_of_cert 33 821 0xb29919d9e53b13e512b72ffe374786031190ab86fdd6e6016d47012ed7a45600aefe8f4a623f4cf1 0xb2a27108dd4cdcc37035221fee955a94e5e1d450408c8cbaff51b7ca86e8549890dcbb5bf599de2d
    [(1, 1), (1, 2), (2, 2), (4, 4), (3, 8), (11, 11), (11, 22)]
    [(3, 0x9a4622b80fd44902ad3290b20b1b001085a691cf80675d4bc6a803d6115b43ab7c7323255c658104), (11, 0x1ea6e2b066f215229b3384e02b3ab2b8379d413599d9889edeb12e8eedde9b3e32f2a880fd9d1211)]
    (by decide +kernel)

private theorem case_34 : Irreducible (OeisA69191.primeMatrix ℚ 34).charpoly :=
  irreducible_of_cert 34 281 0x17b77c2f231b0f9da5f966e1ecbe92c8eaea40962e7100f4baae671a24bf9e3f9fbdae 0x17c2a790ffc27de9badafc77ec95c0f3a97b4ac8529d857712bbdbba184de81dfa59b1
    [(1, 1), (2, 2), (4, 4), (8, 1), (8, 9), (17, 17)]
    [(2, 0x15d42802385118456cc75b2b201bff56c6a2ccedb8c9afac3ed631924ecd22ab34dbc), (17, 0x2085b35061b5150184023f1a1bf60cee46935ba59a429f9c687bae852c9410af8be29)]
    (by decide +kernel)

private theorem case_35 : Irreducible (OeisA69191.primeMatrix ℚ 35).charpoly :=
  irreducible_of_cert 35 97 0x7ef6694f3cc544b065de99921540b7f5b3744b5f942febce375d153af5 0x7fb8b82dc279426cfddce8ffb8db08ba639e50f6151bae70a73163fbe8
    [(1, 1), (2, 2), (1, 4), (5, 2), (7, 7), (14, 14), (7, 28)]
    [(5, 0x20da1e495e06123283279b6260c3ca924289e74003376ee5db10bad40a), (7, 0x72a440aca27196d3465a0349f0e9ce8d6f0a9aa1ad131b36cd1c69c2a1)]
    (by decide +kernel)

private theorem case_36 : Irreducible (OeisA69191.primeMatrix ℚ 36).charpoly :=
  irreducible_of_cert 36 31 0x51080c1697232141b0fd84c6729b114cb262ffbccdc28 0x519bcde61c7e49513dc3318f8138c18ea6f4d634469d7
    [(1, 1), (1, 2), (3, 3), (6, 6), (12, 6), (18, 18)]
    [(2, 0x312e6d09855c03ac02b374d6075d8b901e4d3b730d30), (3, 0x2e1e40b36d319f7e3e1f46d12bbed272efd1ea8c0f6e2)]
    (by decide +kernel)

private theorem case_37 : Irreducible (OeisA69191.primeMatrix ℚ 37).charpoly :=
  irreducible_of_cert 37 89 0xc04888e5d666570c4f45b928e81763389c052599479076d85f824c30f505 0xc246c329d54fb714111ea9a75fa0fd24dbafd05d0273c720db87642fdf57
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 4), (36, 1)]
    [(37, 0x41ad90cda74b510aa6e383ef5e08e298e19e9d971d86f1538d7bb902bd94)]
    (by decide +kernel)

private theorem case_38 : Irreducible (OeisA69191.primeMatrix ℚ 38).charpoly :=
  irreducible_of_cert 38 127 0x2f58e9f443eb54f8d4cea8b6f2ac94e1b0c8d21e276a7a7db24a5805c02844de9fc 0x2f810bc4d01333df52a9b8c362bef36deec1e35986f8d68bb72893a6c7543c52b55
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 2), (18, 1), (19, 19)]
    [(2, 0x154f288f2cbd2fa3110f9c94b40f3e5e3328b34d21e680567260809e4522ad04b2f), (19, 0x2cd73a6a75e06ab11bc6e20dd7678198d0c8f79da0d1d15acd759a6a99d88f479b4)]
    (by decide +kernel)

private theorem case_39 : Irreducible (OeisA69191.primeMatrix ℚ 39).charpoly :=
  irreducible_of_cert 39 571 0x2327e2a0b2d5507c43b9e819f651fb2be78efd8e8488762b4ec9c049be55014d0f7b82f0f68f5c45dddc6ee93b 0x232d1d787a2ba411396eacdf99420fa39dd35f7a18e453ea3463f9127df81d9deb24b536fc6a4a9dd8853e990c
    [(1, 1), (2, 1), (3, 3), (6, 6), (12, 1), (13, 13), (26, 13)]
    [(3, 0x1fab0058c618c6ed029d9d0db48d5f2c11f046e32b4741e2caf451329c103c24d4a6d5b7a643a5e5386a04edd), (13, 0xdcb97a5ae43d60d76cc08b779bb4f55a5f244f5f5e6c1866e990a364ffa587546aaa762f29f48cc5eafc0a809)]
    (by decide +kernel)

private theorem case_40 : Irreducible (OeisA69191.primeMatrix ℚ 40).charpoly :=
  irreducible_of_cert 40 353 0x5cf7d4c0e04940ab4b0869cd9353cdd31ccb166f9a0209db7e91fdd695e01fdf4a41d9ca6fd5fc0b356bc 0x5d1de16dc2acb35b53e8d5f87872b28d2dc186b225c66c307e30344372dcf20cfd29de3631ce16166ad55
    [(1, 1), (2, 2), (4, 4), (8, 2), (10, 10), (20, 20)]
    [(2, 0x5791b4e4c6bca373d31544fdc66399ee6ce1b30180ff1b5821b5efbe6973437c1db9fcf66b0d6fd58197c), (5, 0x4450d3241434c8dd12a3ee038b53dea4ef0596a2dc3bb35b3e128686d4fed839a8b42eb895f833069e9f8)]
    (by decide +kernel)

private theorem case_41 : Irreducible (OeisA69191.primeMatrix ℚ 41).charpoly :=
  irreducible_of_cert 41 107 0x14ed7f3142b1745ff412da6edf61ad837c551b2d8623a7f27827a05c007c59b315624c 0x151ccd7b5286acb94f2cb574fe4a5cdeec51eb35f158428915ce8c708d8f5434ed2450
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 1)]
    [(41, 0x5fc45bbc0c26dabf157cc997ea46a138b14610a03e71b748cd448887cfaecb7a59994)]
    (by decide +kernel)

private theorem case_42 : Irreducible (OeisA69191.primeMatrix ℚ 42).charpoly :=
  irreducible_of_cert 42 173 0x130e582e4d875ec0f66106002ad6c1ae0640bf0df8579b67f4163336ae20dc71ca3737ae29a4675 0x1315c73638b723f79a996f6ec0ddffd127756ecd62e1a50fca995d9a44af1f157a8986549b01547
    [(1, 1), (1, 2), (3, 3), (6, 1), (7, 7), (14, 7), (21, 21)]
    [(2, 0xf71ca2d2093d9c1b902ebf6513c693d8029b6a6edfd320a9b70b878edd44111281865dfc752334), (3, 0xd776601b4d795aa909c5e1802821f1e22f74c88e0dfe17c2ceebfa02a36d20fb556a79ff66bf91), (7, 0x1309f8d7cfb47332e2d52981d8e34c22baa5af81c0c8b33e5abd3a772ba16b6981e9b7725bab37e)]
    (by decide +kernel)

private theorem case_43 : Irreducible (OeisA69191.primeMatrix ℚ 43).charpoly :=
  irreducible_of_cert 43 131 0x562ac9e986f4f095e34e7ccb3020a694df535000a0e193a526d9aff86fa6cef3c4d40a0b1292 0x56a6603a770d259aec83225b526ff98eb621755c344cd58dc0789c3c6248ad84c2ff97a8dc70
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 2), (42, 1)]
    [(43, 0x2eba0c9bf565e63366aabcd0a7a73ca48bd3d63ad1bcde243bbcd4481575871a69203d019472)]
    (by decide +kernel)

private theorem case_44 : Irreducible (OeisA69191.primeMatrix ℚ 44).charpoly :=
  irreducible_of_cert 44 73 0x145b443765e3cca8369e2ce348b5bda63203e56dab6d2ae732233824d0ee3a0d8283f 0x146c9c971e05655839a8db43e698b149af776e970fdd35ae5d73bb89d92a88baa0420
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 4), (20, 2), (22, 22)]
    [(2, 0x121eb9002e1f66667f79f2e7b1ac648b790ea73449e8c322d74f069cda78f5d0b9ce2), (11, 0x1445d4ee1d0c37c906311df2c8264138abf640ff8d359d793bc919caae41695b0db83)]
    (by decide +kernel)

private theorem case_45 : Irreducible (OeisA69191.primeMatrix ℚ 45).charpoly :=
  irreducible_of_cert 45 223 0x839493dba17bd2c3f0b5b4c25ddfc826a4150f694cb057ed83ac23c4f352021570c027a88713c3b5f62b82e0 0x83a4bba93ef450f01298f909f17ef139d10bcc76db69ac450539d701cf4f06917bc1cf1234cc45f75227638d
    [(1, 1), (1, 2), (3, 3), (3, 6), (9, 6), (15, 15), (15, 30)]
    [(3, 0x51f2abb24254fac3517c1a8c1b29e1eb0f11bec5d91f5802e556507fefce62e8ccfcacf2730ab64834ac2190), (5, 0x672ceec84489136ff8759dcd1a443dcdde964ddc1df380bd72430331123de1beddf1630c8a95688f69ff9154)]
    (by decide +kernel)

private theorem case_46 : Irreducible (OeisA69191.primeMatrix ℚ 46).charpoly :=
  irreducible_of_cert 46 193 0x2611b82cc1f3d38ef975d0b46552d094dbd3526d3ce006ea600672d6071e4fca96c9f55f791387a483a25a44 0x2622562f6f88a2c111a756405e5e2840d26ded44d6a562380a7c9c9a4ebfd6d45f409fe72c55606fb37d83f2
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 4), (20, 2), (22, 1), (23, 23)]
    [(2, 0x41e8a9310cc6947977432f57e32f96bae8044f456dfc8803d47a4da544166eca6338b770aafe2e599cb9b32), (23, 0x255e929a87b6ca4ff6ebd8a5ba9a817dc9c2802d5bd7da79f33c9239fed6190285060ef9de343ede7ab2f24b)]
    (by decide +kernel)

private theorem case_47 : Irreducible (OeisA69191.primeMatrix ℚ 47).charpoly :=
  irreducible_of_cert 47 1193 0x147fdab4d51e3a61ed4187ab0433d7f0212a7104121200ca5a290750b50bb85962463a92791792ee93bc6084ecf90f53b765a09466c2443fdb339349d 0x1480d56dc8b4a98f90e980819adc87b4d90f683db536fcf1706d8a517c7200e80b5d818b3ca1eefddd3f656b02196cc856c0ca9f575a9db5fbdaf9985
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 4), (44, 2), (46, 1)]
    [(47, 0x36c4f0c1d84bde303c3bffe6743f92e38e99b147fcabeba3f8f3391b1aea87684edf461f13b92d834144e97dccab0187d1d9b1fd35604d171fc933c3)]
    (by decide +kernel)

private theorem case_48 : Irreducible (OeisA69191.primeMatrix ℚ 48).charpoly :=
  irreducible_of_cert 48 251 0x6349a10477cbb9cc524688ec52b4d114feaf3de311ce9c4350301f7dc56ab0d42244cf129c8f3ba9e87b92cb61c0308f 0x6353428dd12c7efddd20d1a57d1a55dd48c4a80de3db591f7d8dd20821bdbff49303923dec10a2483f5dfd680c3c30bf
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 8), (24, 24)]
    [(2, 0x4f7619f3807901afb92b0a11c76aac2cb2e60a872e937591a8ba7055737dc7e45c1be7cac7faebf056bb1aead078aed7), (3, 0x4c4ab657586083826a8d419376b86e3bcbd37050c5e1434067d8b5ce66d309fcb917b132c40d9ecfc26be334572ec407)]
    (by decide +kernel)

private theorem case_49 : Irreducible (OeisA69191.primeMatrix ℚ 49).charpoly :=
  irreducible_of_cert 49 191 0x9c880220f8dddd20f9d5f1849da96dfbdf1eca115f8f05ebd468bc7f56ad50b066a8c0bef3ee92ce069f8801dfa03 0x9cee83e3c7d916b024d76a58deeb9ee68a06e908b0b27e77c8ebc85faa8994e3d678cd19f6dfce2e26335bb39d3c3
    [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (7, 14), (14, 14), (21, 28)]
    [(7, 0xe7b53ce2b48c8f4d40b6e709868d0ae1189c2c561c06ad26c18b4f511d1c72547a2bc6828a8d34eae63bfde7c851)]
    (by decide +kernel)

private theorem case_50 : Irreducible (OeisA69191.primeMatrix ℚ 50).charpoly :=
  irreducible_of_cert 50 73 0x2cf663c56ebe66149b800585bf82eaf273218d5c4b263d11a3eb414536d2b7bc0cdd13db077cbd 0x2cfae9cb4af87ee86138479eb6e279fbe0540f7d1de0ab19f85cefc8600e94c5f40c2e4806b7ed
    [(1, 1), (2, 2), (1, 4), (5, 5), (10, 10), (5, 20), (25, 25)]
    [(2, 0x23f0e79a107a676f2aec21dc50d55fcd16aa83cfe87bf81be923d845041a2512a16a82370b96fd), (5, 0xddedeec0507d8df3db967012ae86da8a09c8e23deec7e8261e224280d333850f01b6d4ddca099)]
    (by decide +kernel)

private theorem case_51 : Irreducible (OeisA69191.primeMatrix ℚ 51).charpoly :=
  irreducible_of_cert 51 127 0x1561a62a33f026738ef7273934b9d8f39f69c2a9845f04c36764600d5dd69b1a8f9ba6c5d467d91aabd7ee7bc4 0x15731c187240b4640fa3289a0725b407a6a55e6d83905a7bf09c4a727cd445bac53439e0cc8b5d42155494def8
    [(1, 1), (1, 2), (2, 2), (4, 4), (8, 8), (1, 16), (17, 17), (17, 34)]
    [(3, 0x731438fe510f08eedb13dd5266f3b83967d8d2588d04c3c9385ca980c53617950961a9d329b6a3fa3080dfd74), (17, 0x3c5d0007f7ba3893a6af547b447f5b7086bcc5728d722a280b3a2129ebe5a1cf8067acfc46e3bb74aab00c09f)]
    (by decide +kernel)

private theorem case_52 : Irreducible (OeisA69191.primeMatrix ℚ 52).charpoly :=
  irreducible_of_cert 52 683 0x31191036fb8ec97e127cc7a988312d0fd78ceda80e0b1ebd3718497d78b268b5b18539be5352add46a8fa9b9c538b7cc411b65f3bef9e8de161f2f2c8f1 0x31219ce121e4da7dd80dd401095358b660fa40fb29477acefb2eabf0a326d6c6930d7b45df701225e21fe9a14dab3963e7b4daf66f2f664d14d7e25526f
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 8), (24, 2), (26, 26)]
    [(2, 0x333d80f6e1bfdd73b8c4be58aa4a98fc303b0f9af20147816910e78971e6e603bf4c5f095bc86203e588dacd435086676d88e90d2e25db412fe0b105c2), (13, 0x76c3c40610df4b27fa24bbaac8f34c34d5d2b7e9da1cbcace2f9e2c3d76562c25b7fd7c3e45a6236f5cbe9c3c6b106c04e01531dc185779508eb4d229f)]
    (by decide +kernel)

private theorem case_53 : Irreducible (OeisA69191.primeMatrix ℚ 53).charpoly :=
  irreducible_of_cert 53 337 0x205aab035c1c16e50e84b972e919c669fdcffe0cfab1a96bce7dfc8b29d832905fbd98173a5e160b233065e705a936cfd16508c129c39a5a 0x207297953f44de478b4cc0d3163605f021b2896dca58bac12a1623f52e6a250fcc2057c197f0586f118abb511acc9aee862c926fd4df7274
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 4), (52, 1)]
    [(53, 0x106dcb60287564d1bc09c2625c11352f81944ccf1dabe33bef7cbd7af6b5d79132f757983389c0b19deea351a99ba297f78ed92e00233160)]
    (by decide +kernel)

private theorem case_54 : Irreducible (OeisA69191.primeMatrix ℚ 54).charpoly :=
  irreducible_of_cert 54 277 0x469095962e0d215ba8d656202cdbd7fb41b8c75436e5210433f1e1094b636ed00e33f98189def22931c4c200550137269bf40cb9488da2 0x469f9176e673c379eb54f5e349c01a3c600c48acdd7b4af7f0831d8eec4d8b71d71a2b71febb7c13d6e2e70aa47a9a4a5198a552d493cc
    [(1, 1), (2, 2), (4, 1), (4, 5), (9, 9), (18, 9), (27, 27)]
    [(2, 0x6b397fe51205702b8233fbaa87217f961656c5b0e0dbd62332e654caa7a7e8813c51a0a9ffa0b9a8e9f886d40d52afecf9b1a3ae7cc85), (3, 0x2a3cd39ad39ec07a8d5033e51bcbd1a04a9790ec82698c75b9521ff768587e3040d6db0333ef276ab089fc9fb1ce6463e001a0b029531b)]
    (by decide +kernel)

private theorem case_55 : Irreducible (OeisA69191.primeMatrix ℚ 55).charpoly :=
  irreducible_of_cert 55 113 0x89f6c6a14efd80aae1c3648f41707d61b8eda09a44afae933f71e776bd5072943c8f5193d468847c0802bb470409b0 0x8a1fed3959be478bb89407dd225bfd696bab24d527e2f29d2e952841d1c848391cea7c6295868e5cc57e332a2f8bef
    [(1, 1), (2, 2), (4, 1), (5, 5), (10, 1), (11, 11), (22, 22), (44, 11)]
    [(5, 0x51bd2a8462df2613f86d68ebfcf6d814b533b29e6f94597a6eae3e987175d7aceccc85125874676bf525c8a63e7974), (11, 0x43dd3158690bb50883d0afd513537b801a439b90509ffbd17f5a1c6c52900376c6bcb1f76e69d9386236bca4ce62ea)]
    (by decide +kernel)

private theorem case_56 : Irreducible (OeisA69191.primeMatrix ℚ 56).charpoly :=
  irreducible_of_cert 56 163 0xb861e762bd71f38d70a650f90e54fbced7b29c0c3fec2ca2d5fe050141a6c4ac828f5a069098c85f0bc4b8f22cac6c38cb8bbcc 0xb8aa1db8ca93fa8a5eaf5152b8e3fa4ca3f4f9c22a0fdf8972805f5840da297b78480f854fe7e9645dd0c576eb4e0f71d47b846
    [(1, 1), (2, 2), (4, 4), (4, 8), (8, 8), (12, 16), (28, 28)]
    [(2, 0x9f9848b4aa3e57c9e1cd8d5e511414d556ddfa5a0a94967c074b5329448c87dc085a6e230d337d17b789f9768b653d7b80ee452), (7, 0xaa8888379ff5d5fe2e2946b81ae592c3ec9fd3871a066051f185f6bfe41a30469a28e7d5d3106bbde8a66ee5cf95da22e622cca)]
    (by decide +kernel)

private theorem case_57 : Irreducible (OeisA69191.primeMatrix ℚ 57).charpoly :=
  irreducible_of_cert 57 13 0x76cf36e65c2e55e7ea7ed758214ae690c17f09fe01d77466cbb71 0x79452b7f59db86ed1b59dca5cb9f34c3f7f2d8f4f923c8d6aa3b3
    [(1, 1), (1, 2), (2, 2), (4, 4), (8, 8), (3, 16), (19, 19), (19, 38)]
    [(3, 0x1e3efd633e21287416772bc51433c7fb6e965a3707a1b143edc6f), (19, 0x72f5a50dc2b6c5dca0958b7fd418368dfa15ec0becb9d0ec12ea7)]
    (by decide +kernel)

private theorem case_58 : Irreducible (OeisA69191.primeMatrix ℚ 58).charpoly :=
  irreducible_of_cert 58 1109 0x65f98ba8f5fb3a99e65265b44bb1ba6e5409371d5bccb0ca1a8dc9c8543094e76f42f627759778d7d35003e8f9624588647d7432572f1ce141cc8b3bb8eddf3a1840e14c45f57a27455 0x6601eaedfa8be2cd6b2e947e7f5733544c5fc6afc3d5571073c293a39d0a3df505d3c032211f3c9b32c100e6abb1a4559fa20b92d4da5f7f9c0c8b4a75341857b8318a5dc29b2977b2f
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 8), (24, 4), (28, 1), (29, 29)]
    [(2, 0x2614824ec450179badf18b6eb02ad6efa5169f4d46d4dc074d4947580afb5c4386999b7cd63f6da2aa0d3a4c5789c4ce10de1564b097eda919345fcc978d1d79bc57e9642276b2fce81), (29, 0x5096f6498a3b730c2f9db85b714a992ab798c79cdbbd2758f04d9340d5a4914a3b95cd76446829b2a8f02c85a34d4adae95c5fdec35a243c4ba81c9661b8a32f2d302b0dc3a5f23d97d)]
    (by decide +kernel)

private theorem case_59 : Irreducible (OeisA69191.primeMatrix ℚ 59).charpoly :=
  irreducible_of_cert 59 151 0x855c78055384afcd701e4a546dc76c646bdbec292a073fac5251f32f9e80dbc4c7aa2fb14171057dade2515965175ddaaafd9de0108 0x85f9f4048acefd915359cdfd635557372cbadf722f5cf0079172bc6c85d0e1959ea741976ac24f1a6f5426aff8ad205407c5b47d888
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 8), (56, 2), (58, 1)]
    [(59, 0x3cec109f4b2f35f1ec7382e0697c383015f8ebb3d0e84b082257751248770a2a48f4bc9c9ff58b82e4dc973db512f1a3bc5ce83d610)]
    (by decide +kernel)

private theorem case_60 : Irreducible (OeisA69191.primeMatrix ℚ 60).charpoly :=
  irreducible_of_cert 60 149 0x2350391cdf0010f61bfd40929a3d43973108735baa8245046d99002f0090e3df10ce5c33f53dd09535c2cf0065eff56ee048b21fde0d4 0x2381f40d78183bd88594d259806f1c30e5d4b0fd268645677e86cfc9acbb7426d86e70c5abeee1c087595e454d80d814b4ba768350b49
    [(1, 1), (1, 2), (3, 3), (6, 6), (3, 2), (5, 5), (10, 10), (20, 10), (30, 30)]
    [(2, 0x2cd368c4b8671b4462e26d52b83205493b8fd4f093ef330295a199b07f1015e2acdda375146fcd383b4ab61bb4da6b96ad6df23d9f65), (3, 0x1379b9736ba573796987c96ae6ca8ebf47287fa2330dbabe4b4ceb7ce84914537c12793dc202f57d5c283e0580afd0eec3ac43df85ddd), (5, 0x2ad07e60b44046d38883e2cbe4bad60d3de0671d932e6c39331ff3f42a040f06f97052c7ba7783ff349b4fce7056c7c7ae0048a3169b)]
    (by decide +kernel)

private theorem case_61 : Irreducible (OeisA69191.primeMatrix ℚ 61).charpoly :=
  irreducible_of_cert 61 11 0x7eed58b4c81ad95d662d6bde3dd3b46e6c4e0ee2682dfc76664ed 0x81c9090ba268f4bf03d2b1ed07c01b8d8e1fe15ef602f4775327b
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 8), (56, 4), (60, 1)]
    [(61, 0x2dfd21810bb2feeaa082687569eb6b478b2d16ab74fc38c0331fc)]
    (by decide +kernel)

private theorem case_62 : Irreducible (OeisA69191.primeMatrix ℚ 62).charpoly :=
  irreducible_of_cert 62 293 0x10d2ba12bc748e272765fd1e6bebd91a1ff07a8c22bd6121102903bd6b890a62b926ddda4ff0fb8924de7e3b7b6cb655942d3ac3f2ae9e000ef928537449e361 0x10da50f6b8336e30fd11bb9150e199eb1628e438fbf20f7fffe241b99d9d530699ecfe47eaef02150ffc3501143f9652721d284707bed6c8415ac4a86d599843
    [(1, 1), (2, 1), (3, 1), (3, 4), (7, 1), (7, 8), (15, 1), (15, 16), (31, 31)]
    [(2, 0xe783b3d4697257ad04b21c1e22db4b2b7f38698b886340a7b4d9999bf3f6d886193fe3f7b8c0bded9a3b42206eb2b36c7bd5b4651b48a508e0b4bd30184b96e), (31, 0x25cb3fa605dc4884fe9d598f73e8caf36ab322f1e007a4b3eab4702e1f880d7d0eb40681fd82b98540fd4e3197aa8c835cbd5a918e97a48f6e64a8aa34dfe3)]
    (by decide +kernel)

private theorem case_63 : Irreducible (OeisA69191.primeMatrix ℚ 63).charpoly :=
  irreducible_of_cert 63 317 0xaba739be7a5e4295b1d52412c928c7832909827e0ba8316364bcaf698941dea3eefe4e85a856bf2c185714b84343664ffe9c576db00466743c12f8345497fde7377 0xabe42ad2a7db054b77e1f40f5f2112335739a0c1adbf06b1f4677273201abf9b95e81ea4757a5c1658bc42271cddd687a9819d560d2a97c3d223d6bce1938621f08
    [(1, 1), (1, 2), (3, 3), (3, 6), (6, 6), (9, 12), (21, 21), (21, 42)]
    [(3, 0x201e86d0e30c86b84bc47f83fab6fbdfa7955b0b8c67858ddfeb24bb55786a66a4235a5467d433d32a92d98f9a923459ce7450766204f5eab6b1a9f9cd606b51f3b), (7, 0x7fefd69a37cc5108bb5259e8cd92281a51aaf16ad9bf341c21a94b0b0826dd0b9cf4e68c2173ecac88189d308af32cab08b1ba9d1a218fe6d2b0e2dc5b7ce665b1)]
    (by decide +kernel)

private theorem case_64 : Irreducible (OeisA69191.primeMatrix ℚ 64).charpoly :=
  irreducible_of_cert 64 41 0x74b9ee6d32063ce2ba8448937fad17bb2544df2d150c673b8de1a7a3acb903dc0a8b98402ce14904cc4ff1 0x7605a1529a44407c84656f03e115021515b126c1d8e80e2ea4b3bf0f0f20fcb082c8b204fa83faad50bf3c
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32)]
    [(2, 0x4232267deeacc01a72f0c5e493076f5650fb299088c69ead8ba6cd32eea4e4fd67cca62f4a7a982eac661a)]
    (by decide +kernel)

private theorem case_65 : Irreducible (OeisA69191.primeMatrix ℚ 65).charpoly :=
  irreducible_of_cert 65 971 0x2058c363adf0832f204c9a0ae9555742a51889bdc110d093b327008ea57252fc4a576f8436db4c3329e93521bae05a3ecb630f021271445ff15215cdc4b3ce5349c5c790a07fc7dc566263f4da17496e86 0x205cffb7cf6c01bfcdeb92d17171142e3aad2de7110561b206a30131b11834acb6a0a285add284fc5946f48b2dc61376fcaed5845c5f8baad94bd8491552052962bce1d7959c9e53397ec0a0dca871b22e
    [(1, 1), (2, 2), (1, 4), (4, 4), (5, 8), (13, 13), (26, 26), (13, 52)]
    [(5, 0x6f637506bcf59501a83914dc236be333683ab2fd2ea3c815846c7d1273bb0e5065d3ff82f597b0a183cd06212c4b709a02d50f2b2d00d64a606e493e2a5dfec8aac766a4dc84b6b05583ea716a286e8e4), (13, 0x12d301d14ac57778803237956e4fc1b41a51a2147fe4b5493fc2c421c91e1370b004020af586ed0f1dee56b563e96a8973b463e0e40286a61bcec70918c3fbaf0016b9a467d3ed19ea36b6670b80239e07)]
    (by decide +kernel)

private theorem case_66 : Irreducible (OeisA69191.primeMatrix ℚ 66).charpoly :=
  irreducible_of_cert 66 239 0x2beaec54873982a4956d09be03f58a1d42e9dbcee2c42690b50e7a51388f055a327f7911b5233be6e03274e75a9f4dfa67aaca5d03b1f623114ca730de468ae29f0 0x2beea593b8a0ae38d9fa3a091d3b15f61dcd7a8946c09742eff3f92f4d6e48021e16d8a50ee395346882ffa713410a028d5b0cda85fc1327bd3ffca2e68beef3591
    [(1, 1), (1, 2), (3, 3), (3, 2), (5, 6), (11, 11), (22, 11), (33, 33)]
    [(2, 0x6e6a77142b75f7c41031d6e996d3622548567782a788161087e2f18f937374c8dedbaf62c8fa33719c108176380674b9d283a3253f70477290231a6ad35bf75335), (3, 0x106a863631a4e95d13bb86da9beefcecc088faf5eabe10d356bc563865aea885b9cee497fd4df9d60c761e582fdaaf4f1eb3118a16818691b23bd2c62064937538c), (11, 0x112c46d3251619e718920252076b26dc2f850193b0939cb109115f08c214ef6079fbd4865ca9091a8c0d2ce62de9d078709c44907298c3cd8983f31b599a171fac2)]
    (by decide +kernel)

private theorem case_67 : Irreducible (OeisA69191.primeMatrix ℚ 67).charpoly :=
  irreducible_of_cert 67 479 0x17962448db7faf3beb936008a07dcd464e662fd65603b5b49384110b38322101e97b0e4a7d845604be39dd29856f9db9db988867bc6fca7a6ec365dfc1c85d41ea95fffda117c63166c642 0x1796f48841c49cda47b5236db718f5471eb49e955a7752be3fa497368f952ffb659ee925bec9a04132f6c4ed29c487e80e81c2006a205c80c34b810c590dfee85c5f8a4b0812d4b5c999f3
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 2), (66, 1)]
    [(67, 0x72e142d3e2a35f68e866614d84c6113663abb5b294d844ebb7c9d21ecab902447bfd466b53e1eb31fc0925eb68948e67868fe80f5ea02329fc47968bcb823c127f14789c6ecc0fec1cdf2)]
    (by decide +kernel)

private theorem case_68 : Irreducible (OeisA69191.primeMatrix ℚ 68).charpoly :=
  irreducible_of_cert 68 389 0x210566b192c8fd5ef94945b6853af098639e078494505cca3b9859fe7963f2e9ee38876e694a2b5020bd55707aec8e53cdbc367f3fd3bf904d4f8f018c5fe00daf6973e414ad24284e6 0x210cdb82d08918f7c3dc44a780f927c115ee431363c38f4584a6d7f001e85635be0906ec23966f3cd58ba515e1d0c13c177b777f118999a3abf8d65de742be75af3abcaa7258d3ac433
    [(1, 1), (2, 2), (4, 4), (8, 1), (8, 9), (17, 17), (34, 34)]
    [(2, 0x8d8940f4fa249042f667ceadb64b4c77a6619140fc0b54392e5d6b693cfe1fcd0d256438a2842f3c386d36622831dfd1de099de79b43f6b65889a3c269648223f7e84ec12144712ee2), (17, 0xcee1a26dbd3d643636a21542edb88ccb5974c0603011cb4f53fdf14bc13caf5b361c1daa5e1bdae0da9c7ec440de8ab6eaec866330edb2e43c4d44e8ca086c12d75e4a26f3984a0958)]
    (by decide +kernel)

private theorem case_69 : Irreducible (OeisA69191.primeMatrix ℚ 69).charpoly :=
  irreducible_of_cert 69 11 0x6073da93a61e5d6b07532c2c0523cb32d8af529635f7f612839d469cf59c 0x674873a06e1e9c6561f01a739b0372ddc615388f4a570c8274def7eacccf
    [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (8, 8), (7, 16), (23, 23), (23, 46)]
    [(3, 0x60b5ed310f7a615a91d11e20be807c8e68e213bca1a62ce6d6d5a21432a0), (23, 0x2ffa0738fd60324d544eb47cebf5c5d83598099b1337ff36d980e9073552)]
    (by decide +kernel)

private theorem case_70 : Irreducible (OeisA69191.primeMatrix ℚ 70).charpoly :=
  irreducible_of_cert 70 631 0x8972851e887439539b7ad3ed63b3a11b9152da1bc5776e3397c819d56a02426b2ffb350f8c337e9010e0e8393be25deeff7f7083a9905b207327ede64fa0b3515d479abd1e998ec200bc96c54f17b7b1670 0x89a337859855533523f619cf115469493b80b3697ffb5e48a72acaf634415ecac48da3db0944c7fca26292a5ee84a7ab7b28ec78618e065a6ca4e858a8346c24fdd7ddbbcf9e7b6363da673c03da98c846b
    [(1, 1), (2, 2), (4, 1), (5, 5), (10, 4), (14, 1), (15, 15), (30, 5), (35, 35)]
    [(2, 0x2ac268a078b20361223eeadaebef554ce717dde8bc6b77ddade6863872d7f9f482535fa50e2815f9848660a08878a3183d57ae6cd413e83cf8e287386ffa50227a0e935753cc3f7f883d168fe88c323f8f8), (5, 0x39aa4508a9dfbdad295412c239d64e772f9bbf21f25205b349c998f19ff5336a0f657b0505ffaf4c36b8b425669a04543a23d013673824b92022e65f0e01ba02f761f5a49f85606d25f7f5bf00f6c5a1a9a), (7, 0x278e2434bf319e512072b2b74ed86bee3970527b09e95c5d720dc9692a6c28330cc276f90790e5987cccb51469d2038f8aa44fe9794ada7e6f65762d9c8cbd10bd59bdb58f13fcc53c69dfab436ad6a84ac)]
    (by decide +kernel)

private theorem case_71 : Irreducible (OeisA69191.primeMatrix ℚ 71).charpoly :=
  irreducible_of_cert 71 1543 0xff9997131233b38b65e471058ae427e6f13d501669169435d3eda374ea5a07d08a1c7eac92eabbea57041581225e10b58aeec60b759d75ad91d60e4209cc1b0a7059e17a32563ff7d9f738c2f3c7ecfce442e5d49fbc2304df87665ce540 0xffa92128ee6d832124eaa682c98d842ddf3c25d24fe472c6607da63a794bc846139ca43d19c49e0580913badd196c2f9de0755dd021caee18b8fd3508fbafcbfc857cd7450bc06cee1302f70e877914065da2e6a2fb432e78486b0fa1b83
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 4), (68, 2), (70, 1)]
    [(71, 0x6b22bdba0dbd2f8120d513128846e8d9a4b5ff04606b255fd28e01dda7e0cf1d021a9bf977ed8e26ba67b75b3c9f8ea9709881a7c9ee228179c74d832f22f884dc924782ab78ad14415f8a46352c637d6a6d15a0f516bd05416dbd3fd98c)]
    (by decide +kernel)

private theorem case_72 : Irreducible (OeisA69191.primeMatrix ℚ 72).charpoly :=
  irreducible_of_cert 72 307 0x74b31d258e06bd83f97c47aa58be7e40bc2805318550542711d96cfe904883d98748ee697de61d29f4b0fd2bfcf15279294891b617a7f013d543fd4aa4f33662ec399f08502f5394481fa 0x75095aa5dd829439307ed01380d3bc4cb14afbf0f3f3168da06057edee08046af6d5b7ef4de39c04f02c3b2059968b8c3ac634f2c3dd8e3bf40627a24b9f1988a1df1d1eea157bd57a826
    [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (24, 12), (36, 36)]
    [(2, 0x35096e6e734593c18d3660e59fdb04804d0a393a7359716bf3c7c7ea9851d60006b0022a630f2002f848ce1aaacc1411a8ce3c64a51c13fa62a7dd1a6ae14cbb8bc543cf29d19c39e3564), (3, 0x65360c683aab013bd7c46c72e2052ccb31c582265b439ce21154ae988b8f5aca09d0a4a794a42d51e6780baafb0320859ac717212355c6e8f7ec62cd74c0938c369e8f87bafe3bdb72ab)]
    (by decide +kernel)

private theorem case_73 : Irreducible (OeisA69191.primeMatrix ℚ 73).charpoly :=
  irreducible_of_cert 73 53 0x4634091f1192c16a1005452004c4bbb93debd5936a7c70e230187eaa375c52180465cfc95427f1c630d55312741d7a3cef6dc7143 0x466dbc5d000e71feaabaa0850ec8c80dabd1735128d65d0c56a88f0fd67bae9292260b9cd6634682c196ea919901f1058f9339430
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 8), (72, 1)]
    [(73, 0xdb28b58159c192c600b1c8ccf33a7b490ed950c3f90533866e4f413710b647622a4329d8838e184fbd7ee09d567f7ba9c65ba49f)]
    (by decide +kernel)

private theorem case_74 : Irreducible (OeisA69191.primeMatrix ℚ 74).charpoly :=
  irreducible_of_cert 74 1693 0x3327a21c5a5aa7242a1a75160a0928f825faddbb8b822a3f1cbca51189d92233c35affb42208602072a2fc9da407168c6e1a303eb288a07216ca942ca2c0edef867e95d688ad5bb4c68b16c273bc7d2bb63979cd6dec1868def66c6be10f0a956f86a9f 0x332a663d088cd06cc8a448f19113cc778d8607b2ccea231668a9f4818b77cdc955abcf56b82007ec2c8801d80625ff384fe92571894270ca32656f40170333f17e8f93e687b0f13c23dcaf07debfe2bab2b4cab08842cad4f3d8a7125d00eec5cef607f
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 4), (36, 1), (37, 37)]
    [(2, 0x15fb625770aa115221e0fd3a1bcf2f03c5b52da4e0c776ed79ba5e6188e6a415918e8ad382724a0ba01cddbb84200066e5676f155acf331269d66f4d88cccc0cc7744520ef41c67820ed25676c50eefb94b48803fbf9b9dd480d2a6e881110d11731c38), (37, 0x2efc443d60322135db6c1e5d0c5c5c6c21c84ba20b4cd3f2ff3359520b8284356be82ec2b3b4ad340362b42d40367da3dde6ff9fc21f8f79f4d220723791a2563ba3f9a7df50f5d8d07edb30e83e7bc0da8c5d20faeea3124da79aaf90ff202768fff64)]
    (by decide +kernel)

private theorem case_75 : Irreducible (OeisA69191.primeMatrix ℚ 75).charpoly :=
  irreducible_of_cert 75 691 0xad7f58bead85a21a140a063ff265dc935864712f8369fbddd8f75197f42de0c81a93a4a365db06e3a859c995e01d0624d9c4f185165419526c6898ab9e231568751ddcdd41fa05275769b34d3345a71cbf6a5451d05368528 0xadb8ede7e38635184fe4658a04084a58dc62644be04c5e544b6795e1e7afaeac2f4af7516e37003fd34148cf996b76f7e13b717bc3cd42ec82c27987d30ebf698dfe0c0f280b7d002eeec093b233a8561199b6a6f5215b9d8
    [(1, 1), (2, 2), (1, 4), (5, 5), (5, 10), (15, 10), (25, 25), (25, 50)]
    [(3, 0x4c540df157a125590e0356ec9ba823e58ab3567d2894fcbb1475539404986217aa6e472092c12f1036cd60e22ac35ceb1bc343a89b427d18c6589cee678543cb23d41361a00116ce883e2642f962bea893163161c8a47fa2a), (5, 0x2bc1923f65b18eb98cd4ef143669fe6aedd153fe8d851b43c33dc598cc78c0827e1b46d15d5c994cc3345cb9775882e43547f43e4b1f4033bcb4a6d99533e9dbd6be8cc576f99f92d654256d1de9c989913e72d9aed8f4f29)]
    (by decide +kernel)

private theorem case_76 : Irreducible (OeisA69191.primeMatrix ℚ 76).charpoly :=
  irreducible_of_cert 76 281 0x4a49e3528ef2a5b20bb1321671c99962031afdd360ac002ecd78200804f8c965d8c75ea81b722e9da8084a546d2e16b69855ded14bd74c20d34b7a3796fd153cc1c93b3aa4b68f2eb34b5c1e762 0x4a5b60aab9d2b14d630bc2d41eeeaba669ec415b430178827e2b05c69e1dfcfdd9f4f85776ca813fc69eaee2221a2227f3773cc0cbbaa189ba83d4891584043a03b299673ddc3deecc5d62811e2
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 4), (36, 2), (38, 38)]
    [(2, 0x2745038016ac9afeb9a1db033d935b5142641876b23ac2a74cb07ff1f73fb61ee460960322ef24b2a02fc3f24b8137ad8d7263ed7c5a1f6efadcd476864cabd4e0e0fcdf80398b937e68ab31017), (19, 0x43a96c0b2ab9f717b255d57f6abbbce26f3fd068d6d20d5eaa622609d8c4a1ca8c72185b6d120c147946f7c496f826270b461e99864441c095c90c4ec3e70b889840a123691db03d314c98c3602)]
    (by decide +kernel)

private theorem case_77 : Irreducible (OeisA69191.primeMatrix ℚ 77).charpoly :=
  irreducible_of_cert 77 7 0xfc514b61b4499af9dff16257ee1d94d0822b94de6fd0f95eebff75 0x119936f4386f0d6ba22423e3454033aa6c5a26f6b05dd34c69ddce8
    [(1, 1), (1, 2), (2, 2), (3, 4), (7, 4), (11, 11), (11, 22), (22, 22), (33, 44)]
    [(7, 0x4b45f99f8af91e0d47b13e76393399e8ba5998c1dd5c1728e9b717), (11, 0x782470d32864916ffcc8760eb339934ebf517b4f68c13eed37d841)]
    (by decide +kernel)

private theorem case_78 : Irreducible (OeisA69191.primeMatrix ℚ 78).charpoly :=
  irreducible_of_cert 78 743 0xef1250770c253b1d865f5d87549222f11de851f563adb5765d3e3f5ae50dc538856e38a91230d5098acfb5167347ef27d5ef17622c78f0bc65bdc1f10ca124b6de1ffccda8980ae1852a3eb049e34cf7de6a6b25a997808cc977cf1d51 0xef5bee91363519ae1f69fdb44cd1f45a45456b87ca2bf09069ee0e96232f1e6d752fb2201854661eb7fd9c5e45d1ccb58df4c374dfb8993b670c348d0951edbd12fb7d87cba6303fdf98a5d06fdbdf1a5da4efe618afa2fb53b9d0bddb
    [(1, 1), (1, 2), (3, 3), (6, 1), (6, 7), (13, 13), (26, 13), (39, 39)]
    [(2, 0xb33ae6ed6646c08082513cb5a8fa2d2c4a1958310b54f75a03f7891f9f518f8152d4d9c0517fe3ca0cddf6df95acc11832abe79879585b7dfa872e1649a974c4fa813025a157382afc33a72ffaa278c8be54ef9c5d6f693574ffabf4f1), (3, 0x5235c4d3880f645af8033b48596073dc1900e91425b2ae9425a5632dd0146bb6581243b9c1cf8516eaf360444d82d404ac6d68342a9db7dd4e7357360ed33e52e5fabd8e82e4c88720ac70fa7e7e9593fd14338a88eb6acbcaa5c7809e), (13, 0x2800842c44c1eecef5880c169a4137ad4b340f125be85b15a9d0e565c3615a26c57c77fdc740ae3b22441961e783b8740ae7d47c7e7c330543ed4bbb78b43e07b3a0f81a81ff052b7be82f73e21eb9fa7f66b7862f5d3d7eae02f1571a)]
    (by decide +kernel)

private theorem case_79 : Irreducible (OeisA69191.primeMatrix ℚ 79).charpoly :=
  irreducible_of_cert 79 211 0x3e7acf0987e649a7fcda0fc7ebce03d06d0e409866a8719dc0b3ef5f2baf34a455607159d7d9006f7e35f1847fb0cbe3bd1f851260c88a506675e070138fa48e3b6da9cb4ef2e78e3ea3bd711 0x3e8b9622627443cb7971855f82e3d7236ccd0581a86e1b9a6abfc63a10c95615b2849e3c53145c8753c8624ea23d6224cfe7a9b5b2604d9b3f080bcd5747177fdf15956a03fcb287dede6c1cd
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 8), (72, 4), (76, 2), (78, 1)]
    [(79, 0x223d322fb8710801d2d6346e9f04e198c85cadedc82b4a899ac8b199894c375ab75667c823c0f46ff6076d4962a749a36ccfbf01005b6de14f2ba991fda900de5c8271536854e8a0d1e9fd84b)]
    (by decide +kernel)

private theorem case_80 : Irreducible (OeisA69191.primeMatrix ℚ 80).charpoly :=
  irreducible_of_cert 80 179 0x67d60f0f707cc0e216acce61f5db10e159320dc51e28b63e7cd14e5abfc64dfd968b6d45c84f8c6bf35f46036a7d8973c6e34d32db81e34463f8fd5c3fec38cf8b614711c0ae7665fd5781 0x6858688d134c665a2abc8387a4c584991d7bb69943a6506c626f41aed0545f9447b58b1add264b2ce45b1d14a869413f5a3f85e6935efaa966f306b9d694c57f93ab67eb322b884450383d
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 4), (20, 20), (40, 40)]
    [(2, 0x65fa2d8c2c6b59ef505c46d2ee8844a09ece825cad159c5c4d1515f0b09d40ffba4768d080e695684f1c535065f712ca116974f07f969311f8d8de6f6f57a8227ba142fce3a1a2d10c66fa), (5, 0x4fbe38603240e8423fe1b0bad39f14ce48f1bfb1b8a9ca8d8dc007303b8e34624379afa63887a40236313eda0a722bbd4ea39aba2069acfd0e1fb9cef6b9f21e97db99a73f7a291c326be7)]
    (by decide +kernel)

private theorem case_81 : Irreducible (OeisA69191.primeMatrix ℚ 81).charpoly :=
  irreducible_of_cert 81 419 0x2f99f79646bb0e78d063af56975dd14dedd0fedd07157e5b3e44a194b3a203891c7c76e250dd4eabaa14d0e0afa148b5ba108894b76b6135a76818eb209515eea4a3ced18b6400a6f03098fe3e3602950c8d620104b69f3b7 0x2fae1b250f05070d5be6ef27483c489ca8448bf22236246367c0ed62e9acb7ad1b278423eeb2c2e3f9126c3057060f472884a58d70bb995d0754535bd264e60ea7edc0aacc86074e19e2728b6890925308b5eded49887544a
    [(1, 1), (1, 2), (2, 2), (4, 4), (3, 8), (8, 8), (11, 16), (27, 27), (27, 54)]
    [(3, 0x298a50226d9d3d9439cef20c31ff6fe4deef1039c5074c055de633317436773a321d43153849755182e4d1e5a30d19f33439aed2d11f13c64a5ef3d36e39632f523b6fc53c92bf14ba595c2a829a9c3d811810467ac26518e)]
    (by decide +kernel)

private theorem case_82 : Irreducible (OeisA69191.primeMatrix ℚ 82).charpoly :=
  irreducible_of_cert 82 1039 0x34aff7a450d3d17899d4a12d87dc84d75a36bad4439f1ec4b0187aa17c6da45f9166ec2fdf43bbb30704583d4bb11551a25219eb454d684c780e132dc1a11dab5dca0eda689553897ef0e034034a2aeb61f79cd7b14a016c9ac492f5b1a93757b16815b55678de 0x34b906f3efa1723bb4717b0117f9038935ed554901e8069d2c4a6d8cb2422d10c53d6cf6226c55fdcd9bacf3731a7d1604dd891f023c6cd2bca4873e37d32e24de0557f7f58160252c67e68dacd65aacfd96d22243319b417507e07397ea28779d2db2e2287339
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 1), (41, 41)]
    [(2, 0xb7549060f79be2d30678480bcadc375afdffd4e09b74368c7fd5a245f0eafdef121bab959062afd4f1eb76cf0c146d48fc563784c09203df1d81084d95afd68dea849bc5ed82ed24458a9ce836405e43f955d839aa9b6ffad6c455106075b82ecb70c93990918), (41, 0x23c03962e6126c1c4e807f2d0eee16b89799d782b31d8ca34e73c4c57a21eaac2bcb7d1990e145ae69631ecb32803426dd6b1502a69dfc5452b8694a9f1629a8e5648e822e292ca5f78f12e39f839dd516f2b7fc5b9a85dd750b287a21abd3367780af4d8de633)]
    (by decide +kernel)

private theorem case_83 : Irreducible (OeisA69191.primeMatrix ℚ 83).charpoly :=
  irreducible_of_cert 83 409 0x112ac6d7f4b0286221c1b5ee1c98ee6cbfd61b24f3821070dab243952e654d7201d4145f0295cd961b77adff569a916ebdffc99cd670751979bd51a3c961aa993159502e7dd8572350c9270eb232766642ee7ac7a8688537151e8 0x11337990a4e0baac7428bd67ec8897d19920df1329ff9bf1056332fbf1ac0466cadf4785853d7248bce37faf7c1b8c00faafad66f1c6c092c5f8d27e7745ea3862d460f3b04e9781e7f084211b3528d683a2e3d1f014fd90012a4
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 16), (80, 2), (82, 1)]
    [(83, 0xc582d066904395d562542a914fbfa38d9e146fb239da4b08b753b59b3024664ae556d9567ef3579fbfdd34de7e1730a233000785f84842503ec093e8b969141d67490ebc6fb676b992f01e54186e8aed03d12e6fb9b2fb63833d)]
    (by decide +kernel)

private theorem case_84 : Irreducible (OeisA69191.primeMatrix ℚ 84).charpoly :=
  irreducible_of_cert 84 37 0x2fbc538dfcbfbde2603d060c1267b8fdabce81827cd6c893f08ffa5282021ba4dc9e1eee2d2466fc062a9d9cc2dc4e64e1ca325ffc8d1c 0x3049c1e22ad2e89716b7a4067c9c2f735962f4bf67c9e8abdf11636c3a2c7f0880f5d6bc437c6e088246ca097efb07ce8beaf82d649f60
    [(1, 1), (1, 2), (3, 3), (6, 6), (12, 2), (14, 14), (28, 14), (42, 42)]
    [(2, 0x60503247ad71f77f68bdfcb5daf544044b86f69581531f3909dfc41f8a411e2e5c5c81228f3399b5190e1f4ad03c994ceeb4808a68aa6), (3, 0x2044cdbff3d4abc58f1583fb92594c91ccae5989fce444be6aaed85514cf83a4e3884fc0d60ef52af87496656ea7d63bbf56bfd9df3641), (7, 0x99d5b299cc495fb7fc4cfb42be519c4d3b16e797c2c421ce533df2f3875280eecacd9c73b80831c22a626d3b2d6488597dea5bc2d30f5)]
    (by decide +kernel)

private theorem case_85 : Irreducible (OeisA69191.primeMatrix ℚ 85).charpoly :=
  irreducible_of_cert 85 1579 0x89dec444fa196988785bbc10084924ac9b7741395552352458c0559703d805efda25498d0d58067842d2453492bd1dd4bccefad5f1e4ccc318c004a6e144845e200ca4ef80bb4ead54d13532f54277193f6504c896cc534f3af2cbe1584d5bd6e1da80d512ee8621403f5e945e9b18e9dc 0x89e9b2f975c6a31f2d5e309efa021126edbb61f52a0ad5e8510c8d1630c6daea18aa9e0f213eddc15142640d33b938cfce3fa8d8f8cac73fd0a097b986e09e9f4d591eb22e98cbacbd5e28fdd51da10dae46bea1365e5703ee336edece18cdd67f517afef338125d59d959e7eb7e035979
    [(1, 1), (2, 2), (1, 4), (4, 4), (8, 8), (1, 16), (17, 17), (34, 34), (17, 68)]
    [(5, 0x2f12c0e47672a67b7060d65524aa5000febea45ebefeada0197dc1964f1f2dd4700bec54679637405cbe2f53962f83461fbca7448d48f750a8587f0bb345769dbb599f7fbe52436f0aa8ff6411ebda7928e7fe3dd88127115e2d0d6b1cfe9ab9e33f66adf49908412c9929be720f0acb53), (17, 0x99bc149f4b6e68b2011b4f202ecd5e9a524ad14d9b233e0d070a70d153e45c47455c5c5e5012276ac31b709fd82512e3edeb6af5b02570943eef23beda103f1015c1b3738928c961ed74c99eed3ffedc586a5d894ad4b0a2c3a43453099e4ee6fa162168cc73e1a196154be2bea1cb46b)]
    (by decide +kernel)

private theorem case_86 : Irreducible (OeisA69191.primeMatrix ℚ 86).charpoly :=
  irreducible_of_cert 86 461 0x1f8b92e2cef944dd611113817b03b381844c2c181450a7299aed1d3a31e819ad3ea309d02effc0ba70890403bde346830985489694a75f09abf1f7ac805b3466f53193c13c2c5b8aa6b9c9504940a466287823aa6ce0513b8e2c3b4829fc9ec 0x1f980114f56c98bde5482dd8e029affd3380684858b0bcd1531df1b416e39baf9e316f5842b02fdeabe000ad905962f6af0a219603f897c3c64f53352235345350671589dc9503987de532d3d56d555b4b8ca72479bab7d2f7d8db7be3e3b0a
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 2), (42, 1), (43, 43)]
    [(2, 0x2fe25c9ce0a699c90eea03929b069dd9f9f58513779b44324713918dcd2ad339154d4ca7ab4cb3fe1cf0c7baade13ecee7cd818b98885139d3184eaabc56ee5a43670abc8a72da73fa52a0ede6b314bbd42c6747faaec60a3f53a22d09161a), (43, 0x919e69cb92220a3957da777bba309a9479df9c07b1f76713c27c3bc824b7ba4e8c8408e8f9c04d3e5e161e385a4288bc875ae39b47c58718dd24ca8420fdf83ad01e090d39d72033914328eeb1e9015eb1629c43107c3a268351ae533e2a1f)]
    (by decide +kernel)

private theorem case_87 : Irreducible (OeisA69191.primeMatrix ℚ 87).charpoly :=
  irreducible_of_cert 87 281 0xce9781e24cea37c231ae637c75799c0d9484a8d3c7bdabe96d8b2494a091e33fd033517be32acfd35a0b70a40bcc9c69a60d29fa3856050a69c64a32eeb9415089e5dfde85327c4baf6474ef5d2b1586c6551d7a7cf11754e 0xcf3a52dac05393d271bfb6ac823ab23a2d0a5305bddee1e1c42ff06a51e260831052f7ef44eef81b8d1a575139caf11eb1c1b5d0ff3927981d3ee56a07615e189a23115281a0fcd5bcc914f33bf70ff3f8a7d0eb17b5539e0
    [(1, 1), (2, 1), (3, 3), (6, 1), (7, 7), (14, 14), (28, 1), (29, 29), (58, 29)]
    [(3, 0xa9049d1d3ad4f4acb09a2ceadf4f184d80aab251ac85e70743b5d601172564ace394efe8a46e5afcc70882a0c2ab053dcebb062ee637e79c146f721312c9886216aafa0e30eeab25f25f490774ed02e3d1eed9e428663c860), (29, 0x24752c5faa57df086317cb2a394ea623aff76509d3edd7785363247764d2b2c23ab8b056d54e47a707ac195034b1b413f2c6a6af203fd1cbf9fad65119810a00d1bf0e4cb9d54355a2428bdfb0407cf645625f01e4fb95422)]
    (by decide +kernel)

private theorem case_88 : Irreducible (OeisA69191.primeMatrix ℚ 88).charpoly :=
  irreducible_of_cert 88 251 0x2d1305540e282883b27dac35088133c9fceed781fc6cc430a90482ca42d44e644d4953ff6cce8cb511f19a0bfa044385eb89bc17d826e18696072a282bf4c8ec1a1f3486223965eb6668b3815727b40c933e405080dbaf65 0x2d1fc52b9fc0c38c8bcb657f0152ba8fce3156dd238eb1c9c6b5f5a3b82271ca781620bf55142d2c3d482a6eeaeb38bfad65df7e3dcbd75ad7671abe62a20bc7d16728e0382ca44f6e8e64e2c2a3a8081336ee7bc0c19233
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 4), (44, 44)]
    [(2, 0x2a576213499e47d1505fcecd56b717c9d887395fed6f9cc109b1e56ca9c9ea36dbd4bbd10f168483f9a91fe7a6627917060ab927dc0ada8ed2c0c0ab7d6addd415a5241758485498dbc3f951aefb0d547e590c3216b882d7), (11, 0x226bda654106654c257e9c6bf9f4c6d10838cdfadfcef4a4cd3e317bd5dff565c913ea55eda495cf13eb2747bdd94de83a28d8b9195179f4b0735d33943214c31e5a7bada8123bd3cd2b52a00173e8ac8cbcf849b52b202d)]
    (by decide +kernel)

private theorem case_89 : Irreducible (OeisA69191.primeMatrix ℚ 89).charpoly :=
  irreducible_of_cert 89 313 0x380bd7fa6bef22ac9ad85d4c70c8c1bb67fcdf3aa2000c608bc7f39c47de62d401710f7a699d2c50d7ca3fb33380e9be883372865480de96e766211051188e6aa951bb857a9190562c75a2e91ac47fd6876147f225e214a1136b312a6 0x382aea8df7f8691417a1f2e23243f9e76bb08277083b94325b0ecf014c94eff18ff02603554ec05aec4799d43be8ba81859e7e791bbf64d6e68c45400528d862854d96bc244607c1d61397e5d13e3037cee4720db4d35af8027d6fe1d
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 16), (80, 8), (88, 1)]
    [(89, 0x331eea791333c85d9636b5fbb7b5c275f0f628f92ec7e457ea32a26eb5ef78972f9992f8dd0fdb99569354cc013bc3339721a9065df45fea6cced8613dbe792fc799d85729bc99ea4431a39a7a4154d66e4cb1048f4efd0f669128459)]
    (by decide +kernel)

private theorem case_90 : Irreducible (OeisA69191.primeMatrix ℚ 90).charpoly :=
  irreducible_of_cert 90 499 0x650681887f612f42f64d7faf6b9f1c71546419753b305af9f86eabf4848860d373eacb5a13e215bc80ce1d19cb5fe92806c55afbff3f1147c9fc9e53f1e0e08ea98ef7d3bb0eb6dd29a2122640859ed432bace15d63511f1eff4c9893e408aba3023bfdf9b 0x652b7e9f83959f30aaf4d4f9f12fdd0ba855329c3231048f373b39867afab8e36fd411ca01f08c9db8ca6ac8c0f772c077f7f4c6acd4e93c5337cba3df70a7198e79d579d019293103063b0bb7a1b77ab881096f5e9b38c66373d22f415718b8a92d7541bd
    [(1, 1), (2, 2), (4, 1), (4, 5), (9, 9), (5, 2), (7, 1), (7, 8), (15, 15), (30, 15), (45, 45)]
    [(2, 0x2e5fa0ffbab24e4f55a30dd4e70560a5b8f8ab3ab8a19b5e2d6477591d1839f0a1cf92fd0d6d0757a5297f93032a563e95b75b7210305b7f131c3a3e3d1b7945766ff3b5286edad632a665fc582217541debe4f626ec5414596c2bdedd4abd093c1f625dd6), (3, 0x46ead16c3bb89c122f863be6ca249f1cecefecfc44f9e662ad0ea96352668ab4b6cac4c8a7b1192961c2ec6637bcc3a0d2f06bdbc2d1831f1d716b2b3bc5ad02e4a59ee71ac3ba2e3b0af0b337238110cb62fc5e3e4037a8d13f985892b19c6ba8db749ec5), (5, 0x4d7710a2a336fb65a58cc1a174bf0c0f69f1e37bb148ed8d2c00cd5e8cb25235fcacba7ec18fe2e23fdfa66b0b3a2ce49ecba51fc8aec31f46e6d62f3198f20b083ade95ba9e1decde1148db72ec7d3de59e919778e15806e11496746a563860ebefb25325)]
    (by decide +kernel)

private theorem case_91 : Irreducible (OeisA69191.primeMatrix ℚ 91).charpoly :=
  irreducible_of_cert 91 23 0xbf59131cbaf129cf532693f29bd2c235736d750e6bb47e2fdfe92790f5f44a38388e956f69e2899d9e4c1cf40a03739f9cd84e0 0xc809e0c18bf08fcfda22f465f60a9f4db4a011551bc36988b559aeb13a6217f3c896ac499dde514322880053385552f58b5c422
    [(1, 1), (2, 1), (3, 3), (6, 1), (7, 6), (13, 13), (26, 13), (39, 39), (78, 13)]
    [(7, 0xe833b6a34904dbd0b4c1a1c106bce50f48fee7f9fa5634903e0b2d5d28176f88b119bb75ae37ebcbe5c82208cc4285455c54b2), (13, 0x17dd03a2c0aa07160e6b2c169f535b157e371225cbade3fe7e0d1c6115596a4d0310aee051c25bee4d93effa7a0bc115d4c310e)]
    (by decide +kernel)

private theorem case_92 : Irreducible (OeisA69191.primeMatrix ℚ 92).charpoly :=
  irreducible_of_cert 92 269 0x5f3277a335f0fde6d9e78ef0ea69cab9f17e73273ee87202c9ade37f96cbab9af26da5366c09d819e9473bafa1407e2c201adf5493122145fdd71523e5c44bf6770571c555b8cbd175d94e3d22d4a04009e83221356d9c14d12decbfc0 0x5f4ef164a5cd7e60deaa28eea4a32c09da576249d473d0388e9bf5f65703e8f9f77a7217a9afb1068fd844dcdb726ebb55da3696d32d2c61dbb08508db28a46e01c2122b89817cd3597acfd52d83f51ecdd529c170c360d971da228d0a
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 4), (44, 2), (46, 46)]
    [(2, 0x958f1f5284c92613d3ed0ea8df1c1315db7218c7fc4c8e9d0c8e73b5aecc5fa529ec99d35436c03afbb684929bb0442888a0e92972beae5d666e1a7281ea29ad4a071b65f3c8d91715637a8825b5d4e924f5f7261fbca06ce6d082f43), (23, 0x34087b548b17a53fd967906e9df2d4d34da46c725db84c4b223b25a2742ac305cffde5209f4258f4a020f29bf90ac0ba4f2181bb1f9e30b7159b097fb47d5226f19dfc7e2374d76164c49d19075114143aaa404cb252dea7b4cd499ee3)]
    (by decide +kernel)

private theorem case_93 : Irreducible (OeisA69191.primeMatrix ℚ 93).charpoly :=
  irreducible_of_cert 93 443 0x2fc49ae51b061a17c5d0f070cb49d20a5507ec437fe8358ee376ec8cfc3e527095bc9535ef7c583cf34b3cf6a2efbbf13e56cce2cc550a3ee5b13c74e48ae8f766e7d55e854320aeb8533304a214e7f2869a5fee06243d91315b378b54ca3f7f7f2938e0ca8d0 0x2fc618da64b814f92323eda6391e6493cc608dad57d89a7fd71c3d893ee74a1965e4fe1f518868b676f9789ebd617290af28aa54c12941eabb89adb9ff0d164b523ef64b3c1d2e3f81b341ee204eac95a5462b655126b170b0239b19d45f5bef59a8624646ee5
    [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (8, 8), (15, 16), (31, 31), (31, 62)]
    [(3, 0x2a34b0595b1545279d240333ec00c9f267eb13a29f67efdc55b7918e73aebb5285a9c554b5af093ba31e8861582ea6e2ce8e065eaa9dfbadc27e52413c944146c4a182eff9fc9329d54a190a75165ad761b3303221182c91e6e1128c1fe40540e4ee90eb1b54d), (31, 0x16dbb5bf73ccdfab380fd99d9143477965d9abda21491ce66071f4f4fe47aafd39e68235b81ca8291bc262a18189b73f3da84c2cada2050a67a06600d5d7d829e58f4e5833e1c7ad848c19b6d99f16051e3c3340b049cc21245e93a94092de47d67fb78d9bbc9)]
    (by decide +kernel)

private theorem case_94 : Irreducible (OeisA69191.primeMatrix ℚ 94).charpoly :=
  irreducible_of_cert 94 2203 0xedcbbaa2fd34fe28a3eaf3090a62bd2f4bb9775b316d28a09538cb2609227ff1f35d98f6769963201ffd769ee01e731205f5fa89c38d464984827c1043cd2dc24c7bb438cc255baef953c7e8ee14eeb2d2483915c24b87f8916bd920c49440e102d4e94cf5c86e48f8389c18869aea5d421f699d9649ea810422985634cdd219c1e58 0xedd75c717644aa950351db28c32d573fb650cc2384094889b689ca1bd1fff282ce3437ef1567369490918abbd3856abc1bfe05b113c7263bfa7999bcc323c86b881208d5e71562006c5396a968ff71ff3f403d2403eff5ece1cd2e7094ca484eed37aaddbc5955cbbdaae30e9bfb8077196e49f1449852487ade225540befe83dbe9a
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 8), (40, 4), (44, 2), (46, 1), (47, 47)]
    [(2, 0x8d101c1afb2f5ea9f54f1466c674e725a557a06621e915bf5024377d6810a3c2bb326d095a96aa182dbe2efd9e88538ded84905811af352dd737ea7c7a8a1e25ecd2852229077cbc01d36255bbef385ba36c289f3ebfbbd42c53bff950743ad3e451727d5fe174699de823faa08ae06601a5193940db02ae015f246fb6735796340d6), (47, 0x886aa7499210a0eb9c7c113f13f8debb1e6f3e0745c87a3c7bfc50b721dbe8928492502f690bbfee494a087ace8b66d722dbf10a7a0cfbb5909ca26ac75e754f40f4e4478480651084beac61bf1e0ce948e025b26a155e55a95577fde4f848a3e9ffa90c54aa14c1552065e842fd4038e78b2250d4dec51f20d3dafd7f266ac869de4)]
    (by decide +kernel)

private theorem case_95 : Irreducible (OeisA69191.primeMatrix ℚ 95).charpoly :=
  irreducible_of_cert 95 631 0xc79aade2491bc2428de15b126ebfd4c3e6d52c313ec1cc5d1409a1b55ac6fd5df564011e6d3581c1d0db7a436f0e06c4ca0774740a03291f4bad818aab2d48332ec8772eacc50e24790cf80cf2c74db6127fdbd1cd9c762fc0085cecc52ebc75566587161309292b3790007becf40 0xc7c303780bca99a13405db9fa20e0441f35b9b08ef3226f178401cff901c95dfa25e83954ffd1ec69dfa06b73074f4f57dcb0187c1c934b6e6eb77a365a84e4d9d1af7aa81ac86ebb55019eeba40d3b314c3a290cee63cba769d7e0edbd4804ffeab8c8f33b8ce8b0416debcb51ee
    [(1, 1), (2, 2), (4, 1), (5, 4), (9, 9), (18, 1), (19, 19), (38, 38), (76, 19)]
    [(5, 0x509e5a1bc573bc31937c72a30a9e6c31903519cd1a84a037609243e1af663001e855c2e52410772b1655e74b1a6bdd7f34a95ba92e6700959462a54e3e4e18584b0a65933c5cf24b8fa7ab0e215d5cdd0f0946459e95e8f48f7acb0caa227eec949458665dd646cb4d2bb8cfb32de), (19, 0xaa32281b8b69bb491f1f269f39696138add5e805dd357782444686556a12459b743d0961c962fbdc5d6cbbd2073bc23d30f2374910df1e3b3eabbdd6249c01f2e1c67bfc2e7a517b494db4df634b325156b9c15dee66c6395e8ec5c8fd2c8e57da50475046d3886b1f90afa3d65c9)]
    (by decide +kernel)

private theorem case_96 : Irreducible (OeisA69191.primeMatrix ℚ 96).charpoly :=
  irreducible_of_cert 96 433 0x1ba3c0c36d533af650528353efcebb062c26f2fcb9d4cef39e21c3bf4f89321cbd206655f4ab1e0e4cef8007137f3b31c60fe3745b224e91d7f3f07cbf6dfc0387625b8679e1119f2bfa6877408d74c732acd17a282bf37fb85d5c87abb1e68cbf21758a80cdb131f9e 0x1ba779d604ffd41ce297a878673b9ed317e66a809244774164fd7833e73fe587a6abe3b553628fd537a1828a0af285472be6ee7e929164a9c92724d27e8f6ec14aa5004e151b4e73693debfcc9ca2f7e0dd6206da8e4c72925999c1acf0b2172cfbe4cacfda550a4da8
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 48)]
    [(2, 0x59edac74cc44b4004de61fbbe12549dd67d5665949df438fae72ffe1c7df051044b0aa2f97b5523b6233eec901c0c21e50c748c00b7b0d6f3b4cdc8c31e16b08b1691fc79acc9c589d88ce17ad1960d322aa57143fdefc38191e33eec1acd61aea45cc4a80bdefde81), (3, 0x4e3b2782dea03ca23da50ad057ecb796d85b0236a4574792dbc26b42ec98733479d90090fe56a06fbead114e1160c64ef506ca150aee31871430f6033ebdb573b2f437555ade01a038bb9ef1aa67eb216c9a3aec610bdd86ea3c840f0310e8f0aad67e648e58550849)]
    (by decide +kernel)

private theorem case_97 : Irreducible (OeisA69191.primeMatrix ℚ 97).charpoly :=
  irreducible_of_cert 97 251 0x25a581b735117d8a1eca508325a9881486a728bdbe99272e4bc35b1c5c1746e13d0589c921046fb302cfd9ec4b33497a0ef676dbaa0c9c6f52a4eb07d2239e84f57019ec909957dbecbf37f3a106a7b34b5400954a2f0bdea12a418855826abde3 0x25c8b46e78ccec6557b10b2d29fcc7add494a1764a119e554153900f88e11037e8b4eb1807e0d8b5ff2134c2825fcd3fa89c4d2574bead41145873d445764abe2740b57aee35d2c542c99b34fe032f6b2149c21107cf53db86f14fef168eda4a08
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 32), (96, 1)]
    [(97, 0x1453da7c929b8509fe16efd6fcce1ff0b1938ec3c6b2e84712c9a2d8c3fb0030c6b61546c0f010c6d5be08d67ec3e0c2fff58bc5633bc1356077be3f31b196d9849a9cf447497b6a44505d9fd6a4eeb7ede007eea8bdc8aee18905e9f222b2cb96)]
    (by decide +kernel)

private theorem case_98 : Irreducible (OeisA69191.primeMatrix ℚ 98).charpoly :=
  irreducible_of_cert 98 5651 0x2d449eaafb17d1130bc0b7cd686665868db7d420033fad735f063bd44b1f10d9d702d727fa0746299793a8ae46c916c5a931a844be381391edd05215b2c8feaaab06787971d78bc47acff5dea843f5c2bda0154b8b8cd3cd30301f0e69a95f465e390aac6d795f9b05e45a2a12f92e63df88603c0be5aff4666bd0d329fcbc5c08d8b3e00bdd8014bbec900fc2f80b1cd91758a55aee335ed9 0x2d44fbd16d62ae9aeb605c6c724371db865470f49ceee9155c1e33af3f4781c14586588007b3cec6934881d9103f50ea46e9ddd7c57c0c7d895603ec45f29760e039ab430aab9517c7cce392f23d511e445b6217668cc1be3892e387cd1e6ca9873726738354b8369b7f56ff3ad8b7f95852cc5b46eb49e9a7877eb968548b73df6e4656b83732e385074b668023ba9e1a61ad921de96ea5a7
    [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (7, 14), (14, 14), (21, 28), (49, 49)]
    [(2, 0x1281ee80af0a41c7c9864188cd537a446f717e37a59bb2942d3f5330f2a1c528b79018947faa33ddd49685b95d28721549e6d588b0b27117ee9850f06a64ff8818cfb86ab03572e2f908d4b9d93e288641d8ec4f5368a7afeaea85a0a182e89890860d3614524effaa3ca1afe58e476537d3b7bbe4e06c9d186877897c68f78f5798ae0b7011d7c7156b26a36c15c54d051d7ddcf7685b530e), (7, 0x90e2b18f1afaa9c49b721bd8ede77ecbc3af75fcba0273fb9a670b2f19e84aa0b478e1ae5915f12424f6feb75943749c3e3aa32b9562ccefcedeea9f6fabe2770fff0f291a7770c2103f46b2fed7bdf48682bfdfcf483d75ec45bdf7be11fd42a54fd42d2524111c53162e17273eaf51871510bbac1092a409c9d1e6c62ab73f7b04230582e0c00eaeb77b14ba28abaf3b6bdb71351d80a89)]
    (by decide +kernel)

private theorem case_99 : Irreducible (OeisA69191.primeMatrix ℚ 99).charpoly :=
  irreducible_of_cert 99 1913 0x994978c9cde9cb760b34811162dcebacb7b21f315877c971fa9ebe7485728f909bd99e40b20259a9c5e253c42d3b9f442ea66d2086b53a83372a4bac0cbbe76992f2c63535ba1ee8db60b49f6c312a5a44e0dc6e7edf6437c8c62bd182212c890b609478040464621a4147f13a0a7a3bafc38431a9698f97b8d2cff67b9cad32817be769f7a5f5 0x99546ee37fe48057b3bfc559793075cdae31ee4338116a9d93e9fa632f7c52f022a76ca340c508ff0ddf8113232911b9529364a802c2375507d1121a9cdd627561cb065d3acd819be495307ee325b4542b153541cbbc70cf237f73b56af2ae7f2bcebda98fbb064e6e802b4409b7df6137b6854c91cdd5e9cadb84afa078b8fe82dae723899d51
    [(1, 1), (1, 2), (3, 3), (3, 6), (6, 6), (12, 12), (9, 24), (33, 33), (33, 66)]
    [(3, 0xe9dc23080045411245fc62ecea883a9b21d84fe7c640e08009d1d742fa42c5bbce7c3de520a5619326ed2e50842351ccc7279301d05feae43f4d77af93e4456a1782a85b29ff7111d3bcaafce0720e0428c56c939bd5d32bcf85d8c5c16a95f5c609929d17a33a61dcc147613faa24c6cd7141cbc6f0b422acd7c59216904e2e9ab804024f5d3), (11, 0x934cc2178d1c18d717f519828f44f61963939dda4eed32d3320b47fbc6294a2aed3b137fc888e726e21dd92c16e96f1585a6265b14d61aace10238dc928f24a555e923a6a2cc0e7eee432f6b26be3d53d01e37097d36109dd120401785fea1bc669682c7a43ee90ac7df8ddd2bec571fb5f3120f41478104214474c00d892bee494335bde120de)]
    (by decide +kernel)

private theorem case_100 : Irreducible (OeisA69191.primeMatrix ℚ 100).charpoly :=
  irreducible_of_cert 100 7 0x1a68bde6cac336313017264f8f45d59e54825dacac0233e6e456a635fa480f15c9d483d 0x1a805de1b5ad27d3e89bb2783d15e3da5a25bfb876d8c4f4aa6051387a8a7e1525d8fcd
    [(1, 1), (2, 1), (2, 3), (5, 5), (10, 10), (20, 5), (25, 25), (50, 50)]
    [(2, 0x19e58a4641de60679cd88264f5c443a61c7f6705c0ddfb258151fbbd91b2eecc4cfd455), (5, 0xd714d245935a09c84140a10ceab8142efd2d2a433588d9115e07fd334cf22263ce54e2)]
    (by decide +kernel)

private theorem case_101 : Irreducible (OeisA69191.primeMatrix ℚ 101).charpoly :=
  irreducible_of_cert 101 269 0x945246beb19bf4d6bb8819b10e63e0c4a3c5699bc253c10870153f48bbc2cdf08cfdfb4c00e842d55150f4ae216f17eb20c400b999d64815aa08e31962b86c4d6b3e280b718a8d452afb4e246b0c4e7ebd12505a11e1069d8dc569f042784e391a4ca20c8b16 0x94d8a73acc2fe6bfb0eec055a2bc72bb005b0504ffb6466d027eabdd6131563221ea97962e0d35c2c84aac99d20bbe7eea1fcc6e99e278fcfa1aabf9117ab3a5b1ca2116a7237765367f21e80f47d86feaed0f0cfe5270bc683fd41c0ee5474a7ec869028716
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 32), (96, 4), (100, 1)]
    [(101, 0x60ef980e051e788ebb5063b8df22a963bb7a2247d6ecae8a30bb70533edea38a16fabc8d7e2e5b7bd7464a9f441258645a843f93c729ed74e50b6c0dd5c04d4469479b4a6e8b5b63f8c0ce36391b0a4c5b870fecc69cc83c81cc57de9bf73cc88048d9701ade)]
    (by decide +kernel)

private theorem case_102 : Irreducible (OeisA69191.primeMatrix ℚ 102).charpoly :=
  irreducible_of_cert 102 199 0x7a25ae4a2955a99e96f6004e5fa24623fe533277c7e4e36fc720f7419c76d782a64b759cec4e180f808e0ea211f0fa1732363cffd4415d1da65ad67a57a2440e1157958806b2dddf4c2d8be4acbabdb2f0bc848abeeb2dd76dc22efce57ae82d28c 0x7a6b81f76ab5ef6ec070f7b0f681a3966e4816e819ec19acff6ea03a722c0084a6cb48ba3e0612106a9ea8a6d98ad074efecb7b6aa763df72b36a8c6c7015a6f7db990429a5ea6796602267cd03fe23a71325ee3c4388caeab1f1ce8a8a29a28f8f
    [(1, 1), (1, 2), (3, 3), (6, 2), (8, 1), (8, 9), (17, 17), (34, 17), (51, 51)]
    [(2, 0x77629f541914efb061e959e0cc2c02b72b0709c1f6a4b873bafe626ca31a61f2f26649fd922f5425fd722b96b0ff345aca3facf160fad4bbcb3df512ab09624a64c24f4415d5161484dfaca80f7405fccfb8f308fe72cf3705feb65e2bf8ababbaf), (3, 0x4640305c43f5afc913620152bf39ec598c497bc13d38d7968c7f77a3e244654789df7a627751c97546910b6a5a4923d8cfccff08205780fe57e5de200c2c2a256af93c80fadc2392d4657dd680efac0db81910dd56ad33cc54fa8532dc17a498122), (17, 0x371c340d1e217b49c02f0f2fab0e10482bfc31f16ae00440d08b12097cb8ba5028edc42cacb9b1637cc54591363106c866e77eeebb7ce463d68aa073ee985172eb77a313109be3ff707ffadf5885895e48500cc41708b34d200d09e03da53b49eaa)]
    (by decide +kernel)

private theorem case_103 : Irreducible (OeisA69191.primeMatrix ℚ 103).charpoly :=
  irreducible_of_cert 103 1301 0x2fb23659e4d7f694b60a0486b8730e1d6a739229ea0aaaa8cf22947b56c9bea1dd36d83a6d0cdf7d3a5d43effc5c35cd27370467e4cbfc4c429737187013a414dc150848777eac7f268fd681ae8964a16cd36f5c09cc76925dc6f0b5f5b4008ee61f379a900d91be1456f3a8e47ae55dedeb47466130c27eeeb88d0ce20c73c3be02597db25 0x2fba298c3407fb9c94912e3b83572d717481fd3b46b6556deea2e0b95ed7f78cac3e0afe7ee132422bad96e1e023bc39e5becf560db3b32fb2643fafd9367ca6a194d5efe9cefc26b7b0cf70d92723042b044142386fcc7950dc59a9b5de9e3afdf319eae98a00e5b13bdad1da29619f353477653d7be1df969e7b8800f4d792f0163fad383
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 32), (96, 4), (100, 2), (102, 1)]
    [(103, 0x1ba828dd52bee51ebe1fe96c8190ef57c71fb775869ebbc8b4c51305c799848f128068a85e2ba30dca83c327af121c4092354ffca128d34503055d7b6ef4d6b83a832194ca0587d2f64234742cba7ca188d3febc46ad29472ba9da3051f3b2c376d5788e6a0a2aa8044c84712037762e9be938419fb9b945e08ad8198d35be980226a88962a)]
    (by decide +kernel)

private theorem case_104 : Irreducible (OeisA69191.primeMatrix ℚ 104).charpoly :=
  irreducible_of_cert 104 139 0x14aa8272542d20140d84516f8af9f5c7eab9976d581ff287e6a91170f0d2c75d0e99393b0414ff72812e638305f623c40fe4a642d2b929337f5c10aeb51999f22c47d9167c760ea565f061f849e6b78894922b41d1d8c12ca67ca32d1a 0x14acfc58c5ceaac4013bc707e399a4eec2ffe486abe0eb151be49e1e5e27c7e6cec4132845e8fd14e10b2e470ceddfeb916c78c24106aeb414b0865cb7bbcc53e07a6e64829bd81df43acf089dd22dc9c92e24e4beb3f0a03597ac70d8
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 4), (52, 52)]
    [(2, 0xf965acebb8b6dca70368aa0f6d1f3d651ab5065d8b223b0ac377265b224f115b1a3f965a2b19632221a0a8465894d6c41a743707fbc3aedf89172f6c82d1f515de1b3cf6515b58bdc482434c393fcd6cb2966ed8e3bfdab89ae37a75e), (13, 0x50aaf61ccd5b08b82904b2478ab202d8b6840bd91ae54d27ace09aef1bc21aca8f021fe3151992c08d46e79c377e9df38ff9ef1a845bca620141db972a32486ce9e896d0981f575acb466c00b9a0377f7be4a4e2a88e1fc2c7eb55f3b)]
    (by decide +kernel)

private theorem case_105 : Irreducible (OeisA69191.primeMatrix ℚ 105).charpoly :=
  irreducible_of_cert 105 199 0x394aec10e4cfb3c3d256f756a149c72768828d69894b2f685fe8d73ec05bca8808207a05e11462d88a6928173d7404a5bcff5d8d4c7e6d57e5b1e38b963d562f2638dc172df4199a93468c833251e8aa6a9985f681f2e5827ea1cd397f84364aada62a16d 0x3980b2310f7b1e6e3e4e722474137efe6e62ce70cfc159bea325c52ab225bed8499c67f966a4ce14c4865e1a88e2823ec154cceaec77697c994933fcd5582dcf741187e7e09ae2b83db140d5486edc09bce0c16e22c719040b6e989734c61c7c0391de64d
    [(1, 1), (2, 1), (3, 3), (6, 1), (7, 7), (14, 1), (15, 6), (21, 14), (35, 35), (70, 35)]
    [(3, 0x1b5b3e83732c76d1b45390a2eb7bc2fe4a8243374eae661d6dbbdddbae6b7f746a1ea18b874da23855a3d57ac62e76deb8fac2f58b7cef1e6b7ef55e84fab5aeb477deedac0dafcba9441fba4cf5911f0090168087c4dcd0e8c04e470bcfcf36254de0a69), (5, 0xf2c26b15188329813d79147e9df7ced60c109ad813be2432d9c9e83809435d8e059d95d4dc513c6cf01edb8324adf6c009b3fe772865bae683ec986fa49dd04b7b9ebd7001b5206d1788f2753d207fc87a507bbd3607c7b4bf47f51faa50a377d81ef7f9), (7, 0x317fa3e18b9a8ef7184ebf4cc48799e597a1bbb816d7fb914a40f5f8c5239d0cc899f64261e8c8c6c569b243b4629374d60faca60332192a762c8613a76aa2fd037f1ebcb50dde42dfe6aee3b8b627a3c7a6cf31eaf9e024b85e6a4747ca26b6f3ee75904)]
    (by decide +kernel)

private theorem case_106 : Irreducible (OeisA69191.primeMatrix ℚ 106).charpoly :=
  irreducible_of_cert 106 3 0xb09f395a88a5906d0635c83a8b697c0d6766057bec 0xfe9d63692ce0dfee1d6403791d9a3346b4a5f754a8
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 4), (52, 1), (53, 53)]
    [(2, 0x9a5c399f243e628f21eec6b8043b6274c2e21947f5), (53, 0x37633e11f4b1b75b806d462694852a856b407fc126)]
    (by decide +kernel)

private theorem case_107 : Irreducible (OeisA69191.primeMatrix ℚ 107).charpoly :=
  irreducible_of_cert 107 199 0x2295f74f2a7d22c4b26cfac8210991be212d839cad196b969d687c525448a6b7addd8c01d74280816cc24dba167b99766667fbd9e8cfde7594670f657e772917de3fa90332497fd044085a3260ac43370e311955919f76957fe356c629dbe08f110003f8a9df8 0x22bf2222fe3170ccc983dcdde0c16eaf3eaea5004ac2795f07ed652f0969a4dd0eac7cd2ba0a640d4a7dada2b6f504dc17ebeeeae90f0e943ec725237c0c7490bd941b0826009166e5c943a6886dccca6bd134ee64e2ed0846af6cb87224c6ae79c8a23fd1670
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 32), (96, 8), (104, 2), (106, 1)]
    [(107, 0xf0e6da06a391fe8e7e6b3f15769541161ecb7df8833a2226ffc347b7d40e27891ed665d56f06c690dd24f910503cfde9c26dcc805c1715e8fca63429edc8d888e34af492397a3a83d24a414580858ac5bc0f7ecee4ee747c47ee951655b7d9b3739bf5f4fd7)]
    (by decide +kernel)

private theorem case_108 : Irreducible (OeisA69191.primeMatrix ℚ 108).charpoly :=
  irreducible_of_cert 108 5 0x5d22688c5686f1455d4480ea5410fa808d66739880743c6a5c5d2441204e55b 0x691739f88a2fc6b0163acab3d1a7d368a792199f59f308757d8a64d2c6ea150
    [(1, 1), (2, 2), (4, 1), (4, 5), (9, 9), (18, 18), (36, 18), (54, 54)]
    [(2, 0x12fb3b14b94cd37edfd0f28b7856eac47a823eece90c838a781024a59bd5984), (3, 0x33df5b5b4f5b3d218638ccea5e6d8b85b1bb7e7b7217b53ef4105463ec5f62f)]
    (by decide +kernel)

private theorem case_109 : Irreducible (OeisA69191.primeMatrix ℚ 109).charpoly :=
  irreducible_of_cert 109 89 0x3971380b40ab796102b937100467cb32ec160e3e85c03824467de5c959a5a508ce6016c00f1df72077a77a95d7038ba75b92958b594d9c03dae8b0b27e8fce62602f4ec0b77b89f1f06f1bc0b0e97e34caead25f6fbc6de7a 0x39df7e8dd95a9659d2e22ff299c83d8b546ccd9939dde3caa8c39828fd74afc29787ad957a57f743e54453fafcf9a18c7e49c2209cee865731e0933dd20205f3745bcd7e40c27edcdcb07c5facfd92c2a32f7aac911387a11
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 32), (96, 8), (104, 4), (108, 1)]
    [(109, 0x6bbe7a38555c370c01d7730ac0862b8ebabfeadd1a124a13962bdcfde58fa878ee330bf5e0e4d2de63fc33be09f375431a5249eeb7ab85a07e1231eba987b27d92119c7c6691114dbf9e080e64369897179d587b57ab5b39)]
    (by decide +kernel)

private theorem case_110 : Irreducible (OeisA69191.primeMatrix ℚ 110).charpoly :=
  irreducible_of_cert 110 401 0x9519b0c9c1f126c99fa1bd4c3f58c655766eb50313bf1e2618a0d1e5d49b9b8ac02bd4a07c66cd33c1b16c424b33bc4f2b0180a7ecc295db24d4cf729ae777d75d20614246a45c2dc948a307841148997d8dd5ffb229be1ade5dc25d3f83b6dce402d75e62c58c7925ea1deb2627b45aab21f713f112bf 0x9521443cbd13e3978f78828f499d938cd0b73f24e4d3557a59ea17122e47fd649a95cab4b0e971916c50a9987ff01cab2b97dd07cc0e5101789cbb442f76cef0bdcc13721b7bb20c86e96e5813da96222767747691262289f7715ac9887142c52a508fa38a30a6ca44bf9be38baca3cd892a529e9262a0
    [(1, 1), (2, 1), (2, 3), (5, 5), (10, 1), (11, 11), (22, 5), (27, 1), (27, 28), (55, 55)]
    [(2, 0x676d848b3d53433f24d00e4905aa512f3e2a9c03ef48ca757acbc32f06c809308a56fcb2e5e0a5ac348494dd67bdb4b22e2b2223cb108a1f7766779dc3f2beeda9ebddf3ffc666ce65d78deaa820c1fc8a6cae4e378fe2f8a6380321b572adf04fe97a4e353ed16e1519367dc7eddf0f69973ce6748a32), (5, 0x2a03dfe2f6d1882f93f2be83a1b646441bf1be1c9d1649f2740abbf3940f2ff4adf14c3f721deea637c6cdfecb7afa9eee460faea49e56fbed48ba348c8bc00326b19ca53d0b6a07c08c088de116426bb47ba8ea57c3240cad1b115aa93fe08aef6b8853caeb83697d494169146f53558924d24260c7c8), (11, 0x2e4d6cbb8895af223b7a015f80ba8f7020998713eff634217ad2041e015d976f1596b7fe5a59c74d08ac493af3f3647aaa2a16e9e5ae0a69c089efa8732f93188313afb04fe75e2dedc7d1c2d4550590d19d862f0bb6397210235e2bd43de038a1ffa03a76176bbd822d685d781162e2ea20d24f68f189)]
    (by decide +kernel)

private theorem case_111 : Irreducible (OeisA69191.primeMatrix ℚ 111).charpoly :=
  irreducible_of_cert 111 157 0x33c3df50c08ae2c338dbf782dcf1785363ccbead5944636cd850fe1c8596b7aaedf79efca7e5d51ffd809de5a73dc29819ba48dff213abef5bbfd710c150371f33430117d75ff12314b967300434548f8b92edefed0a7eaaff0c5ad5b8ae5c982589849ea7e 0x341637f0c64ca72b60c855b394b6696b0bc7495418e3294bb6b4a76334ade7c7d70fd4f5846c1cb4612bfcc3e61ac1cbd0c5bf24f6b6c72694458d6aabc7fa9831b0a9f5251cf25837615f68fa63d2aa9c401861fd5f419f30de997034d4f8e7dfccf822309
    [(1, 1), (1, 2), (2, 2), (1, 4), (4, 4), (8, 8), (16, 16), (5, 32), (37, 37), (37, 74)]
    [(3, 0x8e952e43f6dce119625f1e8d4ea930346c77d7ba072c016c2fa9eeae0725572ac081c706240d368b7cc73af2b6af8da2409d960edfadd5f1d327e077e330b2c0ab88580abaf39ce3ecff3c081227711890b6ee9eac1d99142aaf27e66e0570e0b3f1420689), (37, 0x13140f98f8e988be7bb7e8a2f6bde537086b707f58d9bf23d4eea5b1479a2d1c281d1102bd46435b1f622efcd285581d845247132dba47677f088d280080823610ab198bea8bcf0c90f5dc15b399806536c1cfd0936b8b29b4a0de591f96e1c5896ed365c0d)]
    (by decide +kernel)

private theorem case_112 : Irreducible (OeisA69191.primeMatrix ℚ 112).charpoly :=
  irreducible_of_cert 112 5 0xfd1330c90c8bfa85d88c409d870e9a699939981dea562cd64481d19b05f8909ad 0x1057005d74e1495d7b5ceb17ba1c3faafc5b8436ccda9d0fd3ed7417a328c97075
    [(1, 1), (2, 2), (4, 4), (8, 8), (8, 16), (16, 16), (24, 32), (56, 56)]
    [(2, 0x9a19538371f4cbf2e000bf8367257615b1757b103e43ea9e4d4285e7f677117c), (7, 0x121b14b81eda7e15a33d19c95edceea4a68b5c893a79cde97f885196dc8d1075)]
    (by decide +kernel)

private theorem case_113 : Irreducible (OeisA69191.primeMatrix ℚ 113).charpoly :=
  irreducible_of_cert 113 67 0x2c1ae7421aa181fcd4267bd010289e922c31330adbb29c02ad404fdcbafbd80b6f45dfd012c15e48793dbedb01bf1ced842a0d161765a6bdd42d8256259ce3b45444e6f6640bd6d918641d5d01e05f433b0642547c22 0x2c430c3211284aa033cf2c5089ae5fdfdd5125e06733d265b5469fce41633abe812ce62b2d7c182e7b751baef57489ece346e69f9db1ae3711b22a1fb73e4e60f2724c3b030179717bb9bd18e24e474504ce588d4fa3
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 32), (96, 16), (112, 1)]
    [(113, 0x22f7d38cf5534e47e168e723b7ded21cc7333f6999a7d0a114198cc7a5cd68f9dd8edf5ce018ddab4a35a2b214de88087498007eecf06419cecbc691fe226769de3ce75d87c006af43f3c33a2da1f0eca5c65adc48be)]
    (by decide +kernel)

private theorem case_114 : Irreducible (OeisA69191.primeMatrix ℚ 114).charpoly :=
  irreducible_of_cert 114 1531 0x46f2738325221c1792f44be03473639961b698fa8547d21aa8f225670aca00a4e450815f1c1547760f774430403b8922d764b955f430e7f3e0eef16d403c62a2afd90973d18c18a9198c0b372a6c360b57eabba6f2b82b91e8357fff826344b7677f62f6eaa135705f4b1eb1c09d93f8814b746cf3c5f9333914ab92058388b0332efac5cdcc29d7019d1ecee606fff0d67dd80573e930 0x46fc96323b6ee5261da959620ea0f58078eb65b75baee4ccb35a8e64fb8f917b8b2259d2e712c4b7c8c8ec1729dbe68abbfccb871cba24eb7699bee4ff632ff3df57244425c7571040c3e6d1d2ce30fa3b059918df3a20d7d1d1e0158212c20ef58a2528588f8f1865db63dc2810d98c792d34726cb97ce6b5869d878aad49e733a8ea55da8887d6828ae3c3891e37d8e2e89d620b0dce
    [(1, 1), (1, 2), (3, 3), (6, 3), (9, 1), (9, 10), (19, 19), (38, 19), (57, 57)]
    [(2, 0x438ceab88be653df0aadd72ebc17c8f17ad395fc039fc8469b610781b6a5d9984f90a3e8768c2eb42f85a3479804841bef7c3d48cbe324c0dbf04c5b9d8e9eb6a7a98421329327389ef13eef6cc22b6a19b3c2067aa5fd5597ac72a6bd88bf7f595e239f860ba72828fa582c93a39a472df143476173e7c3d3b19a8a47f690ec0de4df01adc032de12e429066c1ec3a75d122b79714ee9), (3, 0x3e163497acaaf1fe83ba776f33b7ef387c664b4ef9004eca7ccefd41206c558ab2c54476a0d602e193a77e5df5549ca05d95b0a4c89e31c4101908dceb0341e661f5abca4f1cdd6af4007cfc953dcc94d0656c3c3b3843062547d0a8c452e867edd3731ad61702232fa70a36d41c4e5a6b324f701b20cd1d51c942624c6edbd27caf247cd9f9b45175432afa56e5a8c0e6e670bb64be21), (19, 0x1aede245f15c62083412c8b8188c1e13e2b5e063031746d05f01a56d248131afc911b2fdb6d100258e2567bb324d4a2a1373ede45b1342d8d039e60040b59250b06acff5b9e772a5fbcca6c94789a178089f1a1b43013df1dc7778893adcfa51cea019586e61f91bb694ed030436b16b11cf668da8dec936a2db7c23383b3fc6ecbeb71de2c5e40e0aee077de64130b8addbb45e7d6ce2)]
    (by decide +kernel)

private theorem case_115 : Irreducible (OeisA69191.primeMatrix ℚ 115).charpoly :=
  irreducible_of_cert 115 1303 0x3ef691edc81ee787048266dd84224fab9eaa91f91b1493dfa70f775bb04467f5b9eb4416c50302a14f7e18886527bd8521f3f4171d05718ff6b2d84dd95536560d85b3598efdbef4156c2ba7dc283c7661965eb229ca3084b8f48cb41fb82bde327a3b0f9749e2844f835ff17ee67e13397f46ccf0715cd0eefe82361e45d9f510ba05e5ad99232ff69727c13cb7fd4166d0d2af93 0x3ef6cea58224b6ef57b9e6a52d3abc779d6ea325905269f1e6c73131ac1a7017cbbab2a4a6e11f10b61e87aacb6512b8909ab005543c8d32954c4d891182cfbc3610c105d626599e05c9fb1cf9eb9bf605f5a7007f5f0de1e77befc345670dc8cd7263b48854798d69ff9334428866728b347f1698e7c76bb87cdbf6b2bdebc908e1f1dad32bce886ad690b90e2729bacb695a33a9
    [(1, 1), (2, 2), (4, 1), (5, 5), (10, 1), (11, 11), (22, 1), (23, 23), (46, 46), (92, 23)]
    [(5, 0x13fb7f3493a4b4cd4693e3cfe74084c42f6e09dc02b67c9c8897f3120c10c146125b03bf9ef4410009901ac24f8013b47390e054571e80f4b0257b141c4c81c929fd40c3038fc6f7127a5c98c802ebcc053aa9d7d2a46f9d4d96de4beb0bed186273eb32bc5a7ef782fb47eeba96f11a0ac2a45b702b915d197d68df83c966e6d4a3b55c3a5a21bda83434813a1930519f6a2b9c2), (23, 0x37ea297fd8bc7dcf2be818d963eeac7ce1be45736a8b08a5c0fe1554bdb00b70c909b84333cc78e95750a276d8a0123121f6399ab0d969b117355ec8d51d9a92ae25c95d61b9aca2ae10a30310dc890f2b567c7b4cad98cda39e69e527ef9a1b24482323e168514d3a3498e7340ba6576800a97fe318c4216a0daebb9f6c4c635f8e1f70fbb654c78d416e5f329ca39863853ccc50)]
    (by decide +kernel)

private theorem case_116 : Irreducible (OeisA69191.primeMatrix ℚ 116).charpoly :=
  irreducible_of_cert 116 251 0x19efb544fff34437bffbd5b7938ce8299e6e8fc71f3353277be9b62f4eacaea91da51f2fddf653580a93017039f93c45d48417d54a1ec86abe670df6bb6471d8c31fcd75f5412f3f47feb3a5a3aa02866b0de8e6e257675a51832dd1c128d487c779c67a2e1360e8d8ff08f3da93ead2af674c9d 0x19f98feabba039e5d8bf8a4762ef3fd41bf20207094561606f008bb771d182b5a84e27c51931f73da0a388cb4d56e657cbf30e76f54625902a204f28a38d923e0a739ab62f72be978fc6eee179d5689f594612e90a19031c501a6d3352a0728ecb30a81dbca85ca1d1b9f5f6408e2aadef08f395
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 8), (56, 2), (58, 58)]
    [(2, 0x537df841f66bbbaa70c6eeef0bc7377c2f44a3fb35b40e34255a142756507488ce2a3c50cda0a5ce11c1f8dbf96fea674bbe2751fe4c84a88cb758cf52d28274e4264096d17b8feb8e0b4e3d738e748760cd3901ccbe2ca7a837abdf760a83671c9a6a604b93f074a1fe78a3ddc8a9a1be7a080), (29, 0x15a2d57bdfffdc3e1c744fa200cb9bf3dfd87cc69490ca49de6365c937e9ae8082db8b414b76967661489b0134c31bfca0b164372736ecbf75f340a9e455bf76aab40be8da95d5e457f633ec04748acfa96a52fcfce8a25f8aff3cfe95b25e8d2f920d8079580a6baff9656f1f6b7f9954e401b0)]
    (by decide +kernel)

private theorem case_117 : Irreducible (OeisA69191.primeMatrix ℚ 117).charpoly :=
  irreducible_of_cert 117 7 0x141496d2fcf01368cfed216426c762fede63452dc82172e8e6384dae3a62df363fc88dd151e024c0fed 0x15a20126d5c994b352da203d1e11bd74c6471fc5a38411e86a566fe2906d7426648484cd37f4ed57b6d
    [(1, 1), (1, 2), (3, 3), (3, 6), (6, 6), (3, 12), (12, 12), (15, 24), (39, 39), (39, 78)]
    [(3, 0x6e6a0959271822d42e128370b5d5a067e452c69a777f6afb6b40158f4272f53a2fe64f52b49b6556de), (13, 0x975a62fa0839c1b9bb4136b87c3297c633530f9a224f0614dbd7d3719b2f62c000aad8db6629c20bf1)]
    (by decide +kernel)

private theorem case_118 : Irreducible (OeisA69191.primeMatrix ℚ 118).charpoly :=
  irreducible_of_cert 118 17 0x4c19480b363b9f157cdcd8e318028f9b1df8f0e20b44fa2c5dea2f8b3e4c47cc067b7bb9733016da8b2327074a51033c3faa06c940dc947c9ec3f0125 0x4fb0d2bb1a36a6c233e179eed7cc3627c9e6ccce6ce766d8d3ec6c970e7be083718b3164898a9e8301b7fa670167c80b846c224556fd870a75162d248
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 8), (56, 2), (58, 1), (59, 59)]
    [(2, 0x2cacd731aa6283250385ac108e32944f8068b16b4da38c3800e3c1816ecccf74bcd609bf561e32f8781c47af7b2c1501143fccea55f390013704f2cbd), (59, 0x46266682608033669621aa7d8e925f1a746584ae66d57ef579d1d8497c0cfb946ec47a02b06cbfbf1940fabd9bf2b39f68612d7bf894c4828983dd714)]
    (by decide +kernel)

private theorem case_119 : Irreducible (OeisA69191.primeMatrix ℚ 119).charpoly :=
  irreducible_of_cert 119 293 0x90360e6a92ac465f3e9e936a59bd0b8cb2ff4f7af48e1d75939e11357911b47886c42fb0db10a4eb6a69f518f015a5651a4f0c241553ec0b202e4116ba70988043faba7ffff761d12981121772d2fb877604b6fcfd8d427d4b104cc37e52fc0923fef33ec2c6d2de8f145bc4d33ab59c0b7890f3e0977e8622ac 0x909ce32ee293c9bd2fe4e3f8a0ad97f9aadd8bab133da0ecbb9c4c65b0782458029262af8d2dc3b5ffc425669788ef7d9007b5c9f9c62c6bcf03a20b18ec6ce06d1dcf7f62f52f6e342c6c67495f346a48857e1cf685dbeecb2a89fb8756bfbf9b7b2f087dd35d3876d085875bed6d8adf00096670c1718963a3
    [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (8, 8), (1, 16), (17, 17), (17, 34), (34, 34), (51, 68)]
    [(7, 0x17b3ecfeeec4490690ec2221f33eda1e84ad1087a76ad0f8d76ec80384c46172e146e243e42dc146f4d43d7b7848ae4977dcf2991f50b8fdafdacafb7e6833258cb5d634627b2a7acdeb4891792eb174dbba03834f045fd71d1903f4e45dfc166f5eab558b8d6d46cb8b01f5f33300e516326814acc40e3812dd), (17, 0x4b07a9a3ec285dc1d7ad8923bee095f7087b6cd6be8bbfeb8c64891508028146a129de6c33b28117f29d92f3076f0fab8b3f49ad84f72083acff76a54c9593ff3098fdc1d99676cbda0713b1496bd56591d41c3eba4c6bfcb7d0136b32f00308fa0556dca20bf01b695d191ac9fe6c01fb5fc295028dc334c8de)]
    (by decide +kernel)

private theorem case_120 : Irreducible (OeisA69191.primeMatrix ℚ 120).charpoly :=
  irreducible_of_cert 120 173 0x11ca327e3cd751cc1ab4e9e00d9d8a915f509d14daeb5da1779f0234a3033a6c36e18114b42b1952be5cdb2005688b43f8763383d560ca2c6b05c712010e8c15e0d70536257151c50404172c8b92e72afe6d0fb9da3dc1343e5a0c6e97e41711740d528a9453f41f832821d04b025df8 0x11d1c148f37355abdbecb152e62b1ef0745c9af217a862a2458ed57eb859fb9f529a8312ed6c7b41698c768fdf68ec25ab8016dfa4ee63063a0eca4f7f21b0267fb8b8a5893a4ae4eb906a1e51476bd82f9d806e4bcaa1317cce75bbe5f61d9708df8924c941cd144cf1ac22ad116e5c
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (16, 8), (32, 8), (40, 16), (56, 4), (64, 56)]
    [(2, 0xcc0d7d617771c89bbb6b2519c31e969d27cb0f525be5a2e39c7bb8d9375b431803519aa66537a6617f35e546c4e5876d3e68df82336f2d83befbc655fdef7134ad061581db64ad4e1bc23aa72f44c8e807b7a31cd54b267bdb34bb9335735241088650bcf3b683dfd7eca2782683d7b), (3, 0x64d1c95b796bc26e6b2642a666b886edb67fb9e826cd71866e87fda04b183b13e37e17351cff114fa719be9cf1ee435837a805ce448819b2378f779050587d02b27f5d26ab9eefdd53f5d7487c23946ad9f4f9a15dc455ac2662ab1b6b41a90e05fa7b27e944fac1e99dc472c8d8480), (5, 0xdb396ec0c3d3038b37be0c91700cff2f413af373891cf3332859b2aa36e192f485524f026796878f6771c033a6dfb35146b625d91baae2a47f4875cdc9c15ad920d4504f67e86610524a5528e46ce6694159b35e876f15adca153996dd28f7cf1089636105822611bd7a6e5dff270b7)]
    (by decide +kernel)

private theorem case_121 : Irreducible (OeisA69191.primeMatrix ℚ 121).charpoly :=
  irreducible_of_cert 121 53 0x217c332151fc64e8960d6a5ee1ba170d30585443f48cfd5f912fe85192d5fe272622cb1c5444dda3cf198f45ac65746de1d4e896c3c6a7e247b405bd3ab204b7b0dba5055a91346730aaf674358dde9e6b91c6ead3a789 0x21c7d4bfecb447e33df18361093a7a12bc26322c87f769a0574c73a8485dcf15b47a27991bdd45b0c37a8df1979871b2ec96b58246f68c9321719d9f6641cd7408e09ce30c8bc8ceaf179c09028a93d5bc42ccdad706be
    [(1, 1), (1, 2), (2, 2), (4, 4), (3, 8), (11, 11), (11, 22), (22, 22), (44, 44), (33, 88)]
    [(11, 0xf87d73faa9e7b8f487c73a85b02734b0ead30249f91cce48f0855a71b4b2a35ab279da09c249a20a5f00f750fa91b52931172a8e26092f828e99c4e1cc613a82cdc1d16f2988269f591f85ea8a6e3940f6d6201fb3942)]
    (by decide +kernel)

private theorem case_122 : Irreducible (OeisA69191.primeMatrix ℚ 122).charpoly :=
  irreducible_of_cert 122 827 0x53f1543fc9d70fad99308dd94a8aeb65081212639e47ecb230bdd9e6441488a131c92955f89fe8a6b43ab41ff1e959207e3c1cd14d28d70895d3ec642ea9cb5757c54e36f65aaeb2313e47069eeeab0d3810f54b5d3f79bab675da370c7c58777636fa6323d8df4de25061c44fd0f610a43cedaf8ec792b78c07fd0f65dcd445f9e5f98181bc368281d3970ff3cfea4d28a2963e 0x5405d14ee1554afefc065f713e1fe64ceb00d76edf42594a613e3ecfafc5bba66018cbc9e92a7645296b4bf063266d057b142f7cf61c1b89c227b7d4659542a9daeb0e02b7bf362b53f99dca39018f74f906a551ee6ea6b0d0c41f9eba7342715728c18f712daef72666ca3617e8e89dbe4dc668c48b1ad5692f0ae5ac5bd8e67122c953f13f8b94ee0f2655e925e5b2a30a06f6
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 16), (48, 8), (56, 4), (60, 1), (61, 61)]
    [(2, 0xda653535399a069566060da019a4a6b5a4ebfb46e27d8e2f4e727eca5fb89b3cd704674ac9b6b14f937d89486fe0e4516d8fe4bb4039d6337a7a1eb45a23876e549073ed4bfdab5e66b4e241768b40826a91bdc1de9a4269fada6dca6347938c707f13b39e7e8a965f1829bc215c7083215ec408d60a7e07a151701567fd8b10b156866f5b152544f103d302dbb68a00de81e86), (61, 0x52b7f5dd58d9ca4e1fd7658ec28083a48b9e58ef1bc64c6776930666d5469c5ee0bd9d4b8afc91e18b9491dfb43e9cd922ad392d29056ad2bc8f41a3d1cb64c1be4d4ff21c9268aaa26438aa6142e15c04b4d5e151c4b1810437bdc98b83f6cfbc9467f6a315ef40b521730c44840e631e9633fa562d1aad5742e115cdd05daf65c3a516c722beb85ab80b723ba40d6bfba1892c)]
    (by decide +kernel)

private theorem case_123 : Irreducible (OeisA69191.primeMatrix ℚ 123).charpoly :=
  irreducible_of_cert 123 19 0x59d9fa72e519b022c374069e6b6f7ff3bf434e56a27478570a5bbfee1f60c8cda19e7846385e6cdeba0d420f352174b1756c1ce1faad3b5c073e26cee1c6450b3f2 0x5a2ac8b6c6d5722c83019a89c91670b03133fd0c8431210f405cf26b62e727c836e15a2ca7c8948deea7232d719df519f26525fd68d84135ff92f0769ab49a9359c
    [(1, 1), (2, 1), (3, 2), (5, 5), (10, 10), (20, 20), (40, 1), (41, 41), (82, 41)]
    [(3, 0x34f3e9e3cd4215f353cbabc47cbff606faad97c8e553edca4e4e0bbe6adb4ac8e8548fd8613962788827cc95904cf5b1aa4a3631a1c4f12233f293ca0d8fa9515b), (41, 0x1a28ff00fb5ea1019ec3e40f6dc0eb5f4012b1a66ccea1c6d80895423b3633bae99f7e742b65c570cf7be113d5e71168b7925ba2bef17e4301217cebf9d36d51707)]
    (by decide +kernel)

private theorem case_124 : Irreducible (OeisA69191.primeMatrix ℚ 124).charpoly :=
  irreducible_of_cert 124 1447 0x39f873269126f2243b24f565ce973ee2b5c72dd5d4393dccc19175ea6db9f3b54a74d3f5b991518c47e7826d8948d6559437879009dbbf4c9433a1bd176c0c2529fe297a76a8128ebcd54c2b515b8d82d120aff9e181befa568366dd135cfbfffa61c30db3da2c56d3c7f937c2a9f4e94672933420d5a89304f2f30dd0bb9e885f8eb94e935ee5f382bee571a4d6967ea7aa61986c34a95abe354656e00140aa4c076b 0x39f9025641fd8b7b73cfcd3e6ca823d5fe8e98e425b5bacb9c3f01189a96d06c148d18a76d68dc5b5c6e0f8ea07046b676af383f45012a3a795a4df9b02738eb5b55fc4f10a0e6444563c6903fc2e72def7c90b7b1d392be6f5aa7f12275e3230e473723ed2334917fcbf5158b8390a3cdedbceb7cf0cd3351248b4df5731b00312f2b173c38ba699e7ec947fae2eeb257d707cf4fb771299deead524b495a685d9650
    [(1, 1), (2, 2), (2, 1), (3, 4), (7, 1), (7, 8), (15, 1), (15, 16), (31, 31), (62, 62)]
    [(2, 0x6c22abcc16e9cf656bb6c55d5f39228e363206c28566a3b589ec5700e3beb8206314bc1640adfd8de0c9837177909d2454e3df7828b474731ebc25f585466212cb8f46e067eeaa24fd1336c8c6c6afd96593332deec97c2dbd3013472ba06d27ada591d606c3f693aad5e9cb34614c264b8d1bc707de40ecba53b0ba526ee196c7e66d8de624ade347c08ad070115a3eec84d0c338682a8632ee05487c0e12f2663e9), (31, 0x26ad147df18ea069aef8b44393e9df30a68b55b6c4d4e96ad2ef6065c0bcc2169ad364c8c1c9a46ba880f85f404266827ab6692f3868f1ecbc808f454dbbf3e820ff3eff72bbd38dce6b430bb37d90edaf8e9bb47556d156d41aa93938757edbbd6639e78b6545530c4abde1066b31827d34e4cefc56c290967bb697d06a8b1778947073ffcd8d390ec28eb1ee15ed3779bfa491886e2ecf9efdac9e7f6c8d26054601)]
    (by decide +kernel)

private theorem case_125 : Irreducible (OeisA69191.primeMatrix ℚ 125).charpoly :=
  irreducible_of_cert 125 829 0xef312d7e3981a6a44949d849a67007c5cefe8a5c203d7ccf7d281c0d8677bbc2512200059dd0c7461da1cc5a29c3460e923b254fe1b95698ad1b1810275e4318b65eea94adee2f869277ec5249d5ef2911471007930cc4bb078c53f77d46e09cca22546fa17262253f528e997b7d0f8cb70d3e36e4d712516ab8b9bc5271c438295be98a0dd81413bad481d5f9d800256e630958bb9835e 0xef713eb3af7eaf6967dd6fa2dc7fec7a24adf8adf80c8e3c0b760d5f74447733694bb13d863c89bdf031f899590837abc48e9026ac0b1ba78b0108553ddb98dfeacc35fbdd10187506c847b01873c70c680dc99a9e503f7f7fb5e3c4acb340714d9c0ab7ecac6ee0fb5722b4d0311fe24fbbd69ebe8f42beb6e36adf2b0289f5a65a8f270efce19a5c6d860351f84ee797686ece2016360
    [(1, 1), (2, 2), (4, 4), (1, 8), (8, 8), (9, 16), (25, 25), (50, 50), (25, 100)]
    [(5, 0x3128621c4591cf97c3265c9bee52357a756fd50aacc6dc484502da920a47b3efe1b0cbbd6f47a8000d43cf0127a3e2d5e12247906589163cb2f01e0c7375012c24b423653d5b3fa37c3c7a12b14b4679f6110ea5dbc88cac4195dab610761a5805d30209eecc667405ed1f98c8dc2f4815824700456300f2a4e5886fb40caff09de9403e4e73435ccab7be325aecf9875a166a0a53b7cd7)]
    (by decide +kernel)

private theorem case_126 : Irreducible (OeisA69191.primeMatrix ℚ 126).charpoly :=
  irreducible_of_cert 126 389 0x10a4617202ec2e1d427bfd567a65db7ae459e581471ac1f01ea11282503515d868a7f342a7b9f97a4f625dda4f6c3a4775894857b1ba92f4b7addf2424682db5c9a799f22e1a8578e49a97a48979cfc3aa5fc8032e9abae2e6f2799479a0f849fe9a9252e1b58f4634c32419da0a6dec6303c0ee25c028d7a9467a6cd97411cd578521f4af94133e 0x10a4d4af9c738f44a5641abc77fd68c3ef7e142856db1cf1c17fcfc1d66d005755fcbd273d3313851c089e42d1aaaa3b71cd94d6fac13c37565313a2f8135d2877d1cdf4411084333bd9db9770891e8a86365fc0dde01c7d0731e1a04481618ec785fbde0b0ad0a83deb2ee64e74c642ce215c652fc96c734b1ef16e86c8907f8cf2d0b52c76cdf1
    [(1, 1), (2, 2), (4, 1), (4, 5), (9, 9), (9, 1), (10, 1), (10, 11), (21, 21), (42, 21), (63, 63)]
    [(2, 0xedf30b71d435e8dc8e8ec27b658086239e52c271c29f75505b8dedbb6286e04601ac236e7703dec6e05e7ba7ffbee5a612614f473dfdc52e55ff4e320060d73d9ae3016f4b73192b6acdbccf00508ddf0a61356884b98a02f5ae8d068278162e4ae2bb4f67155077d48f10fd3ebade1a402a92c62f6656c637318be4cfe3665506d6237d386fb9c), (3, 0x56828d479696e1924e687bf69170c06289f132765839733a7446f3579ae3ee76cb476b6381b1105b6635f46faa64c13872ae664ec1df74bbd2f0613aca316ea360f4605a772dc401b845fea5fb3c0f90eb4751728b7f6aedc45a45b9fede94790df6f38474150256bb558d1b8a2c4ac51d1b60fadf92a1d3c6cdfa3bc5a3c59c614918aeaf9f725), (7, 0x76521b886a67098ecbdafd747e0d26e4914825c39063651df2622ea27e5ab23544e5edc49323fc55f6635b7b44f51f558e13f4c092adce46ed4025dc61e15e19d7c7fce0292b25b2f8940acdf2c2b030d054fd2d6a355c635df00973b906b90892d1a417fa9bbb95d38d7ffe5e206e5b0beaf3ce37ec56ca88c2289cbe7cfe37983a6043e172f6e)]
    (by decide +kernel)

private theorem case_127 : Irreducible (OeisA69191.primeMatrix ℚ 127).charpoly :=
  irreducible_of_cert 127 1487 0x51914a7b38c31e059f46264497d9dc4ba364e00c42013777d690767af6124a988bd473f3de1635d495e7bce4d4da76df2d9d4aa1bad9914e6c7d7a90513ffac06519f3466b3e32ab6cba7d73f6da9cf90edbb4fb94aa6d9aa7ff0590d74fb915ba411c2f507a817dceac9886a5794ae11a2e58aa3a3a8076e0cb3aadd719d92d5df35a219c9076f51c641cdd1279103b41f8cc68f6eb42b273372ca116f3d0e7b4e1a033fa25578 0x519251b359fcedd4113047cae1e42688cddbd79b9f9e3d8935563df1c901408600759ff7a87c911cb048d6ab62f7418d7fe80d4175c3b9e235d205c7aef841a1d875a4cf1026e093de9974c4071212127c56db47094f1d8d916c0b365a688a8e1d8ddfb8cedad773fd6f1b02cf8b6b895f776357b7f9acaf11d371f9b9677f10cec4ba0c077d53da3fd758bfe30f161b45aaa3450d6dd9d47ff397d7d8f4726400a81c3ae3c9b84
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 32), (96, 16), (112, 8), (120, 4), (124, 2), (126, 1)]
    [(127, 0x1fa79ac198d5b06e0ccea24ebdde38ebf1dd7e4ff632a615d4dd1b85faabbe1ae6397839a34bcb1b3e7f8f78b2ecbe3e1cbed31ce4b7f07428bf8928f0f437587209c6b47698d5dff6dd42919c2ebb9e2ef5fae17eee98862570ba5a1872cddb7f311058ce98b0fc0d909eca05e1b4445714d280c4f0074b279e31bff81d2fec1796a824e74a797bb4c937848cc123748daa36d5a88bc4767db406ad450d7ae072e5bb17c62976f)]
    (by decide +kernel)

private theorem case_128 : Irreducible (OeisA69191.primeMatrix ℚ 128).charpoly :=
  irreducible_of_cert 128 1933 0x28279368f3a44a694d7ca6f6a8f74d8af73c94d5c35e03eb4dad428455216abc4dd762e1bba4d9873640a0d843db4fa388c9eb0792c1e3161bd03d94bf5ed07325dc665ffd14e8e4337130a5c6d921e8cbef0e7a1ec534dc2044ad70f44feece6fa713f27178f6f39d2cfb3710b426aca4e61bdc2b6b5d278ec773346827ecd76b11b353e22e9a919e494f012cf568c16f8e11052be6f713171486ad6c7469fb4668bd36cfd29f6acf5b836053aa36 0x282c06fabb15a633a1ab8d02371f81bdf51256a18d84e6c0a10cb79d2b9d009bfd5312722301cff7b4a07f1869821a5d48267cd8ff2374f86b9721fb0fca8bd1bd7d0881905c9832a6cdd1d1c32d6f5a4a6231f7d4a05a73066c957a87f91230cc8bc25e6293f7d033f00bb467c2d0ad0c61eda95b1ab8426e3d3223bd7f8f2770137fd391aedb95ad031f334d048f1cb73566bd8058565a0f72629f35762a76de8a6798c8769c843a963464826846
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 64)]
    [(2, 0x6eb235dde6ce37336519317740cff35496e3cbaec11800d9e8a8adc51e1f1775002a60701ec00d25c21129e6d55dcf400561ab35d745903674925813931a389b9865813f2644e63ebc5c5920ade70271d0c09647ced1d27b66101f7cc69ff657784a8fecc76a1cdcf3d9a0b49263039fc3c04f436365bc633a904edac4c18dcb98db763c728a868c6d9e655e2e990cc96c1ec0a729d1a7a5573ed953743a6894f07e7851f6dcf2beebd372ff3d2c3)]
    (by decide +kernel)

private theorem case_129 : Irreducible (OeisA69191.primeMatrix ℚ 129).charpoly :=
  irreducible_of_cert 129 619 0x13f276ba30b2af01fb8a6f3aa453ecb6ffa86c83b0e24b9dbec95ab602407423bdfb3660cac03d4af62ddc01262ece7dca019ca390cacadd6be39d2f39e2403cd845348388a4983a2d5107998b1f4b81e190a7f681598410bcf7c2f079d2de429cf94b605bedc1888cb1e468c8f46209cc789f396c987e90719f0168751f3cdfd3650571f5be9e26c5c2cb0ad68f3f1caa6066b78ce2 0x13f7d9a39bcbc2b4acf8836aaaa628062de9fc33b47c2d28edb479b97b0b04646437fc466b8dd45b3e04df3ed0e18a9ac96d475478c78cf23d51283078b3e4c277fce3d93eedec94c167ce80049f6a917e4006ccfe70192d8269ed991209f42726eadbd53b69f040eb891d91dd6365fa1391f4e277c585653d6ea0cc4241580b57475ac267c4fe1407ef13db88e63fdc1d0186bff1af
    [(1, 1), (1, 2), (2, 2), (4, 4), (3, 8), (8, 8), (16, 16), (11, 32), (43, 43), (43, 86)]
    [(3, 0x20b6f4aec5da00a53b3f2c2c65f3682e58c7723a33fc7b9895f72c56e0475250f67529250f57c874af30cb5264d52c02448bb21f7421deb0e124d1ce8bbb949747db5a2ef2aa355c755ddca484df07cb801f358d765451997eb06ec76a19c8cf688ebb08a118c7281e90cd4ac57ee4fca5cd0e630c2d404bb03aa0799083908d93632907a504c3f83664d89cb281974091d7dc52957), (43, 0x259856d0407268a5502fc5bb2ee580f59a3e28f3915c4cb994d108890e663d9d56a9aa8269ff176001c895f1ab596c097a48878de79a095b2124cd77e80e0f8b81287d4378fde3bfae78dec7d5bd536f6be9103efa632cf26f191bc005cd2ecd5d382b888dffaa0eeadea55dba55989bcaf558de28cc624ba4e06cea89ede3eaa8752f71ecf65eaf55d1114a690fa586cc94f0f10db)]
    (by decide +kernel)

private theorem case_130 : Irreducible (OeisA69191.primeMatrix ℚ 130).charpoly :=
  irreducible_of_cert 130 911 0x431e36a9d415ce9512a8c4e26bc96e415d7dd5ec11c22a85f08f8a138909891c63d82f9db80c28878d611b1a77cf74900299d80e5a3b7001488b4d53cf40aad234af5386b47b88e725dc6fe0d6d926218df94aa61bd9bd738d47e3708e56f080bee1ac7ef6c8f28d212c4301d7b6208600680b446c9cd1dd5ac342829c5bc5476f1d942202f3542b6a45cb1be3d93783ae13bfa73c515af096b725236f5b0100 0x432dd88b10d8ae3a6923b20d9f7bfa5fa517f0f79a43946f27f571803c72b6328b770ec2cee52c914c5f3a2fba2a79244e583ea032c119d7456bbbbce7d831bd1f03c19a519a62c6b74407c87db84288faa47c08c38449a833ef64663d87d1dc38d05cbfe480d1694809cb72f4a8c67df3e6ae10282ca1053602e6193c729db4c43bb0dd94b4d4e032c75706bdb52684cd7521cb290707f64c2a84182b1d70cc
    [(1, 1), (2, 2), (4, 4), (2, 8), (8, 8), (10, 16), (16, 16), (32, 32), (1, 64), (65, 65)]
    [(2, 0x378fe29c22e23391dba84bda248f0b41ca1b1f397ffbad93b9a116fedf9c2842323424ac5eb63c27f3b737c793770bfd7dfbc0512a591a56a746c4acebd0c63b509f99a66696835a3f9a7ed5831aac9801fa95e8c48ac2d0619e3420df277493f88834a0936ef00155812bbb945b62c0897748e118f5a59246e66bce2bd62528a87471942d5f153b673867c9a47a0131d595c752379a51301a6c1ffcf15fe843), (5, 0x3b3d0e5cd1fe7f486e2d278a3aad9f7a4491e3cce4f7d3e9379fd50b475172841461e99afea2765e7bbf11dc4fe2f02aeadb4c2e5a9fc39136fe0370428e929769cc03fc8eb56515846733c582076a20ec5f8d8eb1f49e52c52061a4939e2d06c8a084c91e51645a4da232c3df55239305b59de78389f273e51287358ba40256412fc9da651beacb91e7840e879f06d8681f9416e42f2a249c19d29dd8186f02), (13, 0x26bd63231626b5171e3beb96d44cb4e43c87ce2e362990a6e196b5e3ef31f940e3238e02738a9b19593ac2b9f7d062aa9f95a4ea50ab3c0a68b3ed40bf83cc359cc995ef8b67308eca39d594ebf4104c3cc0e64e654aa7e75d41de230d39298ddbf9a4999f65bdc1c8102a289c26002c6f4dbe04797e6c3e02d4f3a4918dc783ef0326d682909c0f069f67fe34fc39c705bb623beb7470aeb05e19a20738cd9b)]
    (by decide +kernel)

private theorem case_131 : Irreducible (OeisA69191.primeMatrix ℚ 131).charpoly :=
  irreducible_of_cert 131 3511 0x754d5685a2f2a502514b6043861c45aa08ab8ee5b33d74d95d4c864ce6c3329ee9e9477b5367d7be18713288c5f5e6b1d0a02423a2b5a4c30315f1857188441afb945ad56281e4b53870f129385c0191a4ab0eaf841d143e56e117785b43f75b0f1806078e8461cbf7968d4217f49b65c6270ed605d5d20b0a4400053a75f5fac420be79a5dc2da055e657247988e12bc18f8fb2842e778d4d54ead58de9cd86e4fa4dc8216c58c44ce63429d47e2224ac3532517fc2b392690115e1dd2d51cda8 0x755173ffbc0e2f359e96e4fa60663d102de1d5c17901533c235b1320bbbbcf9e5f988b976032374c542bbe27fbfe78880090145c19d61757539f0739b181ab9821bd193d823876ec9e561d6675ad133df32f1c844e556d692c3136cb9dc8c7e0facd1626d326db061ef4a6e1db72d28e9606b160781bd642d13cdda9a921337dbe71b74bfe8ca7e989ef5bf2b1092080586002de6529f24dfae3ca1c03cf7e42e8dead2cf4f1da3dfd681ea293103d631ae98aa84f9dce5fa03da66359080addba
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 64), (128, 2), (130, 1)]
    [(131, 0x2237c58fff1d06b1f65ada8f90baae92b89d52f1720f1c0e47a94d0aaf876e01799ad1e1250afa3cc03db27cd86f6b40a19f0087940dc680c023cb762cf8acba8bf573760525756de532aa578cb6cf9799515fcab7a6f687607fb4acb51c4b99e570cd5c2c9461eef4cb62e66696980a9ecc04650d6af6bc877e60f6edb33581c2ca6c9299c8775243e141d276e0a75ae1b6998e35d7710d81adddbf3d26091dfb152d506be4fd26b08e7c6880f6c0a330fcb52f5f5ed5b19a800d19940be14a40)]
    (by decide +kernel)

private theorem case_132 : Irreducible (OeisA69191.primeMatrix ℚ 132).charpoly :=
  irreducible_of_cert 132 2833 0x375cfe9106061e05d5d1fa18c0eada4056539f763c11e3cadb9fe00e428eb29a0ac6c23b3320aaf41f75ba408035da449222b2f473836509114e65f62ab9f7561619e7b54eb8312a9195a342a0a4b95872af9d4c53d8a6cfc4379784021251562e4fc4f32c23624bfc10d956fcdc367b65e81e45be34f47fc64dfe0e5d070862e68d72306b84a2aa4c0c381c3979c1d9ab57d486def53c4e6f8a9d79dc517e1ff0091851529365585da770fcc0075efb30076168dfd25fe2054509e7f57 0x3760050adbc48537a0c02ab8167a4393b7bc266ae591b288e3a45da0e190d98341efc19a2b245f8b6ab4f3bdace6ea4ee442c6b1b38a89ef936c506b871d929d11dc56b5e0533b22ea021f4e7979b884d0e583f184b7f99a9c9d8734211b2f6de455fbcd872de0e96f989d4068f0bfe7ff0af23a3715019a76568b4f2a162dea11a33edaa2f77719e0476c0e95dad326bc76305681681d9f37adca972caeb3b882883ccbb1a68dc7157920cb6504616c80d99b2e36a0ea498f4ac8be278
    [(1, 1), (1, 2), (3, 3), (6, 6), (3, 2), (5, 6), (11, 11), (22, 22), (44, 22), (66, 66)]
    [(2, 0x2087cf5547357365e68bd7c84899d4804ed66dccc75666b35ac3f70b07d8f1646dba8e1baf473f88d5cfc33f590de27ef1d596bf40ccc82ce5f2d6d8a493afd071d0fe3bc448a637770da2ed73e1eb8262d9bf77b8c2eeed0ce3b56a61f02bd3d1c2c1a46b208a0c08e51ed9a42744f184b1208ff563dd72a40bc52017e2e154499c9816a0ff2989ca96d3aca81c5885197782812f971ea68c3def07a5b579c9be096c2f1b96c06f382ae4ac52d7f6492fd9fcb9f2f634aaef17175dedb), (3, 0x1a5e7429931a5587ba607d583fef368b06d0f917ba515ad1c55b95443799540f6576651eeec2f416059058046e9162b3729608d9893025ab91ff61a3728ed831203146d3fde035ed9ce559baddd8e58e8768c1536694495b6c106dc0ea22bb937aae27ab8e7830af6aae6606045af6b8b6db0609bf281ccd74c225ef56342f2cdb494beca989af0a646d2e4cfd9bf61539cf7028cf477eacb36468fe9c9c4d59e214d1778377db711cea7adc1a92a33feaba52c23f58b97540a2a1e8df3), (11, 0x2ec4589f72460a6f3e8fcad03f0a56a69df147726c1fb2a224ddb4762e2375474cc4886061871dc7e11748cba9711294e94a50c33c8de9f85076219524e029b4de286d26c9d790ba783821da422ba58a9ad5fe34d961d8d046c0e2caf2d5e60f4ad1eb0b7fcc61ba34783b1770e904e2d5f03919496f92419f53b95be55cb7a41e67cbedce6e295127450c33ab5e64c7e57cad3f3c64d416ff4b4be8b5c10ad88d3937b01c8e2c55896c11de57b36dcf1af9653e5c3954dab6f78835851)]
    (by decide +kernel)

private theorem case_133 : Irreducible (OeisA69191.primeMatrix ℚ 133).charpoly :=
  irreducible_of_cert 133 317 0x202743a74d787e02c2d32837b6fafa152719f938a74e28e6b50461c3e975800dbb9b53e11f545da336efb3a95411108aaf4ff0cdfc9d55305698ce859a75d801e3c54a0f9d075341d5cc23fb4deb749c5e09ed40129b33936f6e5ec057a5ffff23cd7e931d67b522c59b26fedf0a71a3b2cfc557674c76136b362bf45a343145ababdd207f6815ed527d8 0x2033be8eb1dca14acc70e21405726afa252402cf75ccc57cff1dfed4e5c59fc0412f280df898cc1c2d3f676fc181bb3163bba8074a5c6ba758414e1318b368f6994cd16bdd1d1fcaf1b226cd83de8ab54ae9b90b0116b37ef6fd46e3269a5fe4b71ac6c4fedd1ff3e7061647fde8f56edba73ecc41148e9e0c1c9a502a4fd23ce4f1540b9695882a66d5d
    [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (8, 8), (3, 16), (19, 19), (19, 38), (38, 38), (57, 76)]
    [(7, 0xd7f72dc9387173bb3ec5d2cc1c0cd17ba494868fa14781bec87642ee90332b3eb54d287215b8f63276d80541231d44faed3380bc1505c7787d5986708cd8bff211c52ef7198da200a9dda30609fbaca935ec41c8a7f9cc36b1a0ac54c1be74185e1cbb4071da2d02c700d2cdd681e08df68eb3dba03d68a59bbdc1e01d5eda00040a4b4f7f74bd1bd4a2), (19, 0x6ed6b0da68100b4dd33e7f6669d74aeb61db08876f09ec93c307cf49302506528f1a82e3a053d0243c69c40c96632921deb224c462d36e7d26c4c14bf7e02c0189f371e4616586fbfa609cd49fdfa7255a1c9f790366e17bffedfb975da314b382e29079675beb728351083ad16104def4c8e1d3c2cbdea4fef3fa76e007586d0adcf0710f1b580ab215)]
    (by decide +kernel)

private theorem case_134 : Irreducible (OeisA69191.primeMatrix ℚ 134).charpoly :=
  irreducible_of_cert 134 103 0xfe2d0d747472b2b5db74f6f6b94729b67ce38398e8b1ff249959d59cf50530f00383e93fb2b5abf69dc7ad8a98b1228c61413d37a6cd8b0cd2890309a4b776c1f287d3019378b830af98bd768fd00e0b94a00e11ef6fa6e73cd5574065318d94a609966b01c12a8307f3d9eb347ac724 0xfe6af24deadb875fc06aeb8a567abc54ba531060b32f766867255fe512191d1aeca293ca3d231a0ecc6a6272138b6fb27ac4d4f289b10ca740f2fb406fdbdc1dbb82f49e265d0f0b1c8a20b1c71f996fbed4fffa496ee5c7d121a01524eadc3c288b7840cbd202fff607ae2af165b7dc
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 2), (66, 1), (67, 67)]
    [(2, 0x7945382cfc8cb61d4d39be472994bc878fc2e42fbf4a9f0a540749e4d9b14c8713cfe78b0bcd78f2b54a11d103d26b70c4fefb229f1a87de435244d2b2473f8cd892d97e3ef895ae4ea08d996296adb6f668b42c6ec095c9fe50282d13f2b9d4882a79acb8df936a227d8a6cfbdf57ce), (67, 0xaed31a54b31fb3f1d18d63021b97114e4bb7f0c5939ea1c6d2e5e108b512c0e9df0d1463338b8868b250f67a231db165126d7c0ef691c8a316049fed2ffecae7512953863bec5f388f804cdff18a1100015ddc59fbbce8789206c90d4c86fac9ee01373d5902a51ff1e8c2a08648ef72)]
    (by decide +kernel)

private theorem case_135 : Irreducible (OeisA69191.primeMatrix ℚ 135).charpoly :=
  irreducible_of_cert 135 241 0x12dd3e4f9ff48fb1d21fba7827a24a5c828e1ec252901aad0dbdce850a6c325e11c4a2d7da494a02ad15abda834e8aac225f54da1f2fdb82e1c363e166f7b8637426aea1a9699058f69521c4b68e538d800bfc54ab25831cfec603e299b233631fadb00497c816661b8870e9dd12ca93b99c4637507eb88eb70031660b3f587bef6bde81995a 0x12e58380fd6688e7db7fbd8df7179f452efd39dc90f7aa8fbad2590ce7f8843722ffd81cd941b775b437dda09036bbcb34e4b2494e5f4d87709dadb041a1041d30b31bb5fc46243631cec3935647667a4c021a0f9861450453813cc2d9c32c77d70e8fa97e8ab2c436b191012efca36ac31925f821dd05162ddb7b73bdc6544fd82268f80d96
    [(1, 1), (2, 2), (4, 4), (1, 8), (9, 9), (9, 18), (27, 18), (45, 45), (45, 90)]
    [(3, 0x6063d518379497c3d945a64bb2ab5ea05081944e8e030b508001983367d281de794bf5724c58336614bd5d793c24a3bafe757f4a8cda499d80c8fec806197de23030225de6d61d547b1600f7428d9ecef89a0d1af3b2dca641acfe23db9d6e6cd97a30d52f4e01a1af4e8d7b51e37d250fac436ae94537ad145c98a61806eddc584894a9001), (5, 0x4a98122732dfc836236b4e4b4bc2bf4a4bca01424f503a0ade73d3dcb493a9fa6f041c2640a3482e398a924fa6cbff4b5b8ec2606c9cc154f1db514c6b5dec603c1c8edba63f936efdfb289f385a8f68a29b6ab81354421c853130b5ac7c04fd5be0719f8ab076b84f791f837cd1043cc6420bba00c95724abb681e464e052b339c2b13470f)]
    (by decide +kernel)

private theorem case_136 : Irreducible (OeisA69191.primeMatrix ℚ 136).charpoly :=
  irreducible_of_cert 136 173 0x89b4b853d6244d0e8586a433e1aaa3969d8417da66b774f08b260dd8f74454266490ed5cc874d4d6eb87c90e90cbf4894c95cbe53442e730677e1835d6366667695611fe24f8a8b0bce994c3a0814e85d5e253427719c91e1db307310952122fe75fccc82f6b89bf46c4cf04e44f7cd7b278e944b2d63a5201c003c13054b 0x8a15d468701a86533de37fba67f5ab7cfce11cb69de89dea94ba0c4c9b7a91cad6b6f0f627af4d7ce92a0df93a846f50393fffb2a1ec10dc0b4e54a6db73719aff9445389251a0a1b6fdbe0071335dea21b6d86e3b1bf938c7abfc4598d7eb790553b659e8a2ba446e458ab2983d44defbd8ebd7cad9f5958f37aa9200f58
    [(1, 1), (2, 2), (4, 4), (8, 1), (8, 9), (17, 17), (34, 34), (68, 68)]
    [(2, 0x3f0437bfa29956c2a21b60f633d3f8eeeb816982c2f5c3a6b3a9597430a95d945efb1a2306bbc4b5cccc832411cdca4fd36a5377e4caf3bdb17f8105a771af5aa703d2cd2107d1917f86d9a50c5bad277a007e94534731a5dc3bd284d8d68aca2c2b3bea76735b404212ce44407ac612f008049cd3164289ac41d46979e3b), (17, 0x5cda7fa214775661e4f24c66140fb3a2c8a32215768fa788a0c459bbd856b2f3d5916e6b1b41e399d7d84e631b7413905d906f7119fc8c884ae94fb61b742c1702538a7985046a018c2f2e48cee41f2cd361a752f2f3cd268c2214992fa0f5687d0064585c43c210a7ad8a7c36b5f6fc92c4a529f763f3c687cf1cbbddd6a)]
    (by decide +kernel)

private theorem case_137 : Irreducible (OeisA69191.primeMatrix ℚ 137).charpoly :=
  irreducible_of_cert 137 257 0x1b4763cd62fed9d9c302697fa5698538f030cf8c2376808608118cd5e6f2c2ab35c5db3bebbdbce99171fdfdd3494ffcd5743169742b1df258b3eb8dfb19f5720f8b66695d94334b6bf3a83b18392232b8ff25bf9b97c5f95fdfef7c1ea9f05fdd62e12d365624450edd1c93cbb055ae42f6d7051a27ff6438f086fcf24af612ebe028b733bb40a27f9 0x1b4b7f0e59099600ad14d67ca68e7f87bac2358c460a7e1be58bd5ec045d4d87513ddd49ef55d7b88478a067326e8eca5966be0fe570829d3acb03bbd06c2bcaaad0531d5915a4853e76289d3bcc475265b12825593f86d1beced75afbf255d5e00db50e4297c458401044d265ce57bf31fd3d884a92b912e4caa429f46b910812ecd75dd551287dc30
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 64), (128, 8), (136, 1)]
    [(137, 0x16f428e009635d560e7112b19c3a8e56e8f9f7108bed2dac29334f4fe8e13337d80fd442b375adabffa23500e61e9c24f11771b158ed81887f2e5b09f5ddcbdfbac2b5725e66443b572ad785f152e382575b68173d9732c71a624cb6ecfa253ecdd26239e2225cde73a31bdb74a821fca2cf9ed5f2ef2432776eac8a8966393acbd96ea609f751009f3)]
    (by decide +kernel)

private theorem case_138 : Irreducible (OeisA69191.primeMatrix ℚ 138).charpoly :=
  irreducible_of_cert 138 13 0x6345b052b416f56f945f68e8fdba2a15fa48a840852f7865e3f39e87daceda38335b4aee8f94799bc960fe52d59e7e0b8ffc1ef01b925e7d9c1d84135a810d02 0x64f2478b93a83863410c7d17aefa103de9dd062be31d306f53bcbffc67f20fc0efc9699a7004d81e8fbef0955c88c66ca9dc6965b1600141ebf9bfed44d04d20
    [(1, 1), (1, 2), (3, 3), (3, 2), (5, 6), (11, 1), (11, 12), (23, 23), (46, 23), (69, 69)]
    [(2, 0x38cd111d450982236e42675c5277f7e1bbb42ebd0a286b0224d16e5058cc95ff20840ce240e9424de69882f673b4fd02acdd7cb9913ee6cbcb0e5bbc043b18dc), (3, 0xc424a0d53cf43fcae51925950225380e28e462b947bb1ef9c3429bd77d88dda0d6d05750a05662ce969016cb4cb6c35d5462a74419445474e4f2ea2df6cf8dc), (23, 0x1cf4ed74e30deddb09937ac4f58d35165c6deac2d289b78a0fdd3bd544d3c729f9875f0567da034a856f28214f5006746e794de0f7dcd4d251a8fc59cf814eb7)]
    (by decide +kernel)

private theorem case_139 : Irreducible (OeisA69191.primeMatrix ℚ 139).charpoly :=
  irreducible_of_cert 139 1381 0x3f05a1e8acfab97623043b53b1bf1243847c30e7c4260f20479f4647e6399acd5efef579e301b39fafba62f0c83e4bfb2a28f25d65353736702f11579368bc097a1828a7ed50f39d17e8cddfdd4ef66a766dbc1898410eaf4d59dbf2677f128d4ef43b762ab90e0a8d34e6f753baa40edb484212eab584959ab60d261028edb4d44b6a565fbe2b78789de2350420f74585229135f879a524f55885fb99b917a2d94a9f98914e86c385bf141f7220aada81cc3a78527 0x3f09eaa2cd429430d017a29615b65c23144a80c289e860b6580169db05be18c24c35b6655fa9e976e85feef3df75da00b61b189e6f907f9d758fe4f7f7dc56cbaa3dc2f07b7f4f60d43edb070111204324858577930e9923bf2d355eb68ce08915e233aba05154604212ca5189a13789250e270615e5c112aa7e7160bf4f28e0eea431a2f8515d122f818c560d94c01ee9949a4ce265444ced3879dd3b89c9ef4dabaf1032f94d9d4eb13c7770dd0a8c6d7471e55c6
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (64, 64), (128, 8), (136, 2), (138, 1)]
    [(139, 0x132f8f913c77abcb1bd329b013d9b957aee6e4bf18b261b6bc7abd299cd85877c4cdf8f3d242c3bf0d8042171652a69609490feaa60e09c247bdb5c198443a2c6e06e697d96385b75f0f8becc3ab9cdf6bbacf65cfeee3dc11475fb5061cd60b8a34bb16d3a465521b709d8b70102d0efc19d3dffe0fe46d62e0d37b41c79775522df008a0df2a2f304f1c0cb3fd893b0e88bc9553e1c06963f3efd357f5def5ef63f5fe595165e2fc641fbc98735ced6493876345b)]
    (by decide +kernel)

private theorem case_140 : Irreducible (OeisA69191.primeMatrix ℚ 140).charpoly :=
  irreducible_of_cert 140 701 0xafa119e9eaa6426f8d8a95a9745f2f932c8313c6ec59de2a1adfff9ed7220b32635acf357dbaa5bfa255e3a4d0a460b3a6ed6321d45cd9e68664e509144c0554c6c5f5fc0db3926687e5068a9918d226ef0ed6c1feb5636bf5e0dbb5a6c5691ded9356d9cb93935218d4557ee7c7811dc1ba5349b07dd134961790558ea2b10c82e44983076e38ae6c2b1076f781d38971fb09408f30f9cc2d6ed97edb1c8f5341a65badd3a 0xafcfc658119026acf88567c5b03ef76c5bc8a25ef4a06322a0e24dc07972c4818ebb5a9c5ec88861dfe39b0f42bfae5881173bc5ebbdbc03c420991d73feb7ed0de90c8155f540906785397bdbfdfbfbc62140d58c8f8b7e3a72f7b00e9d7b16a48004d5cacbd9b146a1a2215826a4d4399a3044a344e3a41b9cc5c7f75c350c193b1898150c84fb93bec07e46592f6b1c923be539b74b675f5f85adcc656106504d89d3a25
    [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32), (16, 4), (20, 8), (64, 4), (68, 2), (70, 70)]
    [(2, 0x78a86b9c3dbd5ecd1394b83606e9562ea8abab32bb1680c328a799873d8d0243a25b7f8c8c9d5208a064937dc3c52a9f1111581a8c3ab8fa16bcf311bbd43cde24c25f8f22fbc5203f727c04e08a29d7e03a2f652cb25235bbb42974d2f2592d32ef827de31b145b4138197c8f644f5e98e76b2dbc28e7bb4dbc9f5538d9540fbeb5cb7c9b51c3172d8f8aed56194bfaa9aeda5801873cb997b0295e6eca27dcf34347ace26), (5, 0x6ebe8636208905403013116009ec1410d7d4eefc78f2d145044f1d99463a289068c653e467ee82c35ee8e3fbb5ec5476470ae37308267f95c437cee7fb94cf35a59f17b983a28afec7bcbae38e964a3b2362065dbb1497dac0696c9b34d811f13e063ed06a1e7d1814dc20f565b39f10467ee38f4c66d62dc5bac4a1be4ace2058ca34ff4ea73e170d705e0baae64563d7b17c65dbbb0806062dda57426886506f6e463a3e7), (7, 0x7d7f4c834ec57b75cc1a0236b2939c4d728762f753d4201886147422750fda0e1b931aa54978027e487686899932a4ff5cef77a39d7ac297e8c10c842805048595d5fca0727f1419eb28f4a92485b7de87334970f35e2e6268a8547cd161fa4c0d775a28a2125dae1c07ee69411416c2946762648b1acf11ba93debc51569330c0ca282fdc4e685ef12380d4dd0428b4b04305c84db7ece523c38219f54a6c310df487fc64c)]
    (by decide +kernel)

private theorem batch_0 (n : ℕ) (h1 : 24 ≤ n) (h2 : n ≤ 33) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33

private theorem batch_1 (n : ℕ) (h1 : 34 ≤ n) (h2 : n ≤ 43) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43

private theorem batch_2 (n : ℕ) (h1 : 44 ≤ n) (h2 : n ≤ 53) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53

private theorem batch_3 (n : ℕ) (h1 : 54 ≤ n) (h2 : n ≤ 63) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63

private theorem batch_4 (n : ℕ) (h1 : 64 ≤ n) (h2 : n ≤ 73) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73

private theorem batch_5 (n : ℕ) (h1 : 74 ≤ n) (h2 : n ≤ 83) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83

private theorem batch_6 (n : ℕ) (h1 : 84 ≤ n) (h2 : n ≤ 93) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93

private theorem batch_7 (n : ℕ) (h1 : 94 ≤ n) (h2 : n ≤ 103) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100
  · exact case_101
  · exact case_102
  · exact case_103

private theorem batch_8 (n : ℕ) (h1 : 104 ≤ n) (h2 : n ≤ 113) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_104
  · exact case_105
  · exact case_106
  · exact case_107
  · exact case_108
  · exact case_109
  · exact case_110
  · exact case_111
  · exact case_112
  · exact case_113

private theorem batch_9 (n : ℕ) (h1 : 114 ≤ n) (h2 : n ≤ 123) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_114
  · exact case_115
  · exact case_116
  · exact case_117
  · exact case_118
  · exact case_119
  · exact case_120
  · exact case_121
  · exact case_122
  · exact case_123

private theorem batch_10 (n : ℕ) (h1 : 124 ≤ n) (h2 : n ≤ 133) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_124
  · exact case_125
  · exact case_126
  · exact case_127
  · exact case_128
  · exact case_129
  · exact case_130
  · exact case_131
  · exact case_132
  · exact case_133

private theorem batch_11 (n : ℕ) (h1 : 134 ≤ n) (h2 : n ≤ 140) :
    Irreducible (OeisA69191.primeMatrix ℚ n).charpoly := by
  interval_cases n
  · exact case_134
  · exact case_135
  · exact case_136
  · exact case_137
  · exact case_138
  · exact case_139
  · exact case_140

end PrimeMatrixIrred

theorem OMA.solution : OMA.R_OeisA69191_conjecture_1_R1.H1 := by
  intro n hlo hhi
  if h0 : n ≤ 33 then exact PrimeMatrixIrred.batch_0 n (by omega) h0
  else
  if h1 : n ≤ 43 then exact PrimeMatrixIrred.batch_1 n (by omega) h1
  else
  if h2 : n ≤ 53 then exact PrimeMatrixIrred.batch_2 n (by omega) h2
  else
  if h3 : n ≤ 63 then exact PrimeMatrixIrred.batch_3 n (by omega) h3
  else
  if h4 : n ≤ 73 then exact PrimeMatrixIrred.batch_4 n (by omega) h4
  else
  if h5 : n ≤ 83 then exact PrimeMatrixIrred.batch_5 n (by omega) h5
  else
  if h6 : n ≤ 93 then exact PrimeMatrixIrred.batch_6 n (by omega) h6
  else
  if h7 : n ≤ 103 then exact PrimeMatrixIrred.batch_7 n (by omega) h7
  else
  if h8 : n ≤ 113 then exact PrimeMatrixIrred.batch_8 n (by omega) h8
  else
  if h9 : n ≤ 123 then exact PrimeMatrixIrred.batch_9 n (by omega) h9
  else
  if h10 : n ≤ 133 then exact PrimeMatrixIrred.batch_10 n (by omega) h10
  else
  exact PrimeMatrixIrred.batch_11 n (by omega) hhi

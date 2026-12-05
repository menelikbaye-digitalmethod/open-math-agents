import OMAStatements.S_mo_273868
import Mathlib

-- Problem mo-273868: a finite ring of order n = ∏ pᵢ^kᵢ has at most ∏ (pᵢ^kᵢ - 1) units, with
-- equality exactly for the product of the finite fields of orders pᵢ^kᵢ (up to isomorphism).
-- Upstream: statements/mo-273868.lean (declaration OMA.S_mo_273868.main)
--
-- Proof (the "Sylow subring" decomposition suggested by Qiaochu Yuan and Yves Cornulier in the
-- comments): let qₚ = p^vₚ(n). Since n • 1 = 0 and the qₚ are pairwise coprime, the map
-- R → ∏ₚ R/qₚR is injective. Each R/qₚR is killed by qₚ, so its order is a power of p dividing
-- n, hence at most qₚ; comparing orders, it is exactly qₚ and the map is a bijection. A ring of
-- order q has at most q - 1 units, which gives the bound. In the equality case every nonzero
-- element of each R/qₚR is a unit, so it is a finite division ring, hence (Wedderburn) the field
-- with qₚ elements, and R is isomorphic to ∏ₚ GF(qₚ), which attains the bound.

open OMA.S_mo_273868

namespace MO273868

variable {R : Type} [Ring R]

/-- Congruence modulo the central element `q`. -/
def rc (q : ℕ) : RingCon R where
  r x y := ∃ t, x - y = (q : R) * t
  iseqv := ⟨fun x => ⟨0, by simp⟩, fun ⟨t, h⟩ => ⟨-t, by rw [mul_neg, ← h]; abel⟩,
    fun ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨t1 + t2, by rw [mul_add, ← h1, ← h2]; abel⟩⟩
  add' := fun ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨t1 + t2, by rw [mul_add, ← h1, ← h2]; abel⟩
  mul' := by
    rintro w x y z ⟨t1, h1⟩ ⟨t2, h2⟩
    refine ⟨w * t2 + t1 * z, ?_⟩
    have e : w * y - x * z = w * (y - z) + (w - x) * z := by noncomm_ring
    rw [e, h1, h2, mul_add, ← mul_assoc, ← (Nat.cast_commute q w).eq, mul_assoc, mul_assoc]

lemma card_units_le [Finite R] [Nontrivial R] : Nat.card Rˣ ≤ Nat.card R - 1 := by
  classical
  have := Fintype.ofFinite R
  let f : Rˣ → {a : R // a ≠ 0} := fun u => ⟨u, u.ne_zero⟩
  have hf : Function.Injective f := fun u v h => Units.ext (congrArg Subtype.val h)
  have h1 := Nat.card_le_card_of_injective f hf
  have h2 : Nat.card {a : R // a ≠ 0} = Nat.card R - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  omega

lemma units_of_card_eq [Finite R] [Nontrivial R] (h : Nat.card Rˣ = Nat.card R - 1) :
    ∀ a : R, IsUnit a ∨ a = 0 := by
  classical
  have := Fintype.ofFinite R
  let f : Rˣ → {a : R // a ≠ 0} := fun u => ⟨u, u.ne_zero⟩
  have hf : Function.Injective f := fun u v h => Units.ext (congrArg Subtype.val h)
  have h2 : Nat.card {a : R // a ≠ 0} = Nat.card R - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have hb := hf.bijective_of_nat_card_le (by omega)
  intro a
  by_cases ha : a = 0
  · exact Or.inr ha
  · obtain ⟨u, hu⟩ := hb.2 ⟨a, ha⟩
    exact Or.inl ⟨u, congrArg Subtype.val hu⟩



/-- The field with `p ^ v_p(n)` elements, for a prime factor `p` of `n`. -/
def GF (n : ℕ) (p : n.primeFactors) : Type :=
  haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  GaloisField p (n.factorization p)

noncomputable instance (n : ℕ) (p : n.primeFactors) : Field (GF n p) :=
  haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  inferInstanceAs (Field (GaloisField p (n.factorization p)))

instance (n : ℕ) (p : n.primeFactors) : Finite (GF n p) :=
  haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  inferInstanceAs (Finite (GaloisField p (n.factorization p)))

lemma fact_ne (n : ℕ) (p : n.primeFactors) : n.factorization p ≠ 0 :=
  Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact p.2)

lemma card_GF (n : ℕ) (p : n.primeFactors) : Nat.card (GF n p) = p ^ n.factorization p := by
  haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact GaloisField.card _ _ (fact_ne n p)

lemma prod_q (n : ℕ) (hn : n ≠ 0) : ∏ p : n.primeFactors, (p : ℕ) ^ n.factorization p = n := by
  rw [Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]

lemma q_ge_two (n : ℕ) (p : n.primeFactors) : 2 ≤ (p : ℕ) ^ n.factorization p := by
  have hp := Nat.prime_of_mem_primeFactors p.2
  calc 2 ≤ (p : ℕ) := hp.two_le
    _ = (p : ℕ) ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr (fact_ne n p))

lemma toGF (Q : Type) [Ring Q] [Finite Q] (n : ℕ) (p : n.primeFactors)
    (hc : Nat.card Q = p ^ n.factorization p) (hu : ∀ a : Q, IsUnit a ∨ a = 0) :
    Nonempty (Q ≃+* GF n p) := by
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by have := q_ge_two n p; omega)
  letI : DivisionRing Q := DivisionRing.ofIsUnitOrEqZero hu
  letI : Field Q := littleWedderburn Q
  haveI := Fintype.ofFinite Q
  haveI := Fintype.ofFinite (GF n p)
  exact ⟨FiniteField.ringEquivOfCardEq (by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hc, card_GF])⟩

lemma key (n : ℕ) (hn : n ≠ 0) (R : Type) [Ring R] [Finite R] (hR : Nat.card R = n) :
    Nat.card Rˣ ≤ maxUnits n ∧
      (Nat.card Rˣ = maxUnits n → Nonempty (R ≃+* ∀ p : n.primeFactors, GF n p)) := by
  classical
  set q : n.primeFactors → ℕ := fun p => (p : ℕ) ^ n.factorization p with hq
  let Q : n.primeFactors → Type := fun p => (rc (R := R) (q p)).Quotient
  let φ : R →+* ∀ p, Q p := Pi.ringHom fun p => (rc (q p)).mk'
  have hnR : (n : R) = 0 := by
    have := card_nsmul_eq_zero' (G := R) (x := 1)
    rwa [hR, nsmul_one] at this
  -- φ is injective
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hd : ∀ p : n.primeFactors, ∃ t, x - y = (q p : R) * t := fun p =>
      (RingCon.eq _).mp (congrFun hxy p)
    have hdiv : ∀ p : n.primeFactors, addOrderOf (x - y) ∣ n / q p := by
      intro p
      obtain ⟨t, ht⟩ := hd p
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [ht, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
        Nat.div_mul_cancel (Nat.ordProj_dvd n p), hnR, zero_mul]
    have hn' : addOrderOf (x - y) ∣ n := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [nsmul_eq_mul, hnR, zero_mul]
    have h1 : addOrderOf (x - y) = 1 := by
      rw [Nat.eq_one_iff_not_exists_prime_dvd]
      intro r hr hrd
      have hrn : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrd.trans hn', hn⟩
      exact Nat.not_dvd_ordCompl hr hn (hrd.trans (hdiv ⟨r, hrn⟩))
    have := addOrderOf_nsmul_eq_zero (x - y)
    rw [h1, one_nsmul, sub_eq_zero] at this
    exact this
  -- the factors
  have hsurj : ∀ p, Function.Surjective ((rc (R := R) (q p)).mk') := fun p y =>
    Quot.inductionOn y fun x => ⟨x, rfl⟩
  have hfin : ∀ p, Finite (Q p) := fun p => Finite.of_surjective _ (hsurj p)
  have hcdvd : ∀ p, Nat.card (Q p) ∣ n := fun p =>
    hR ▸ AddSubgroup.card_dvd_of_surjective ((rc (R := R) (q p)).mk').toAddMonoidHom (hsurj p)
  have hcle : ∀ p, Nat.card (Q p) ≤ q p := by
    intro p
    have hp := Nat.prime_of_mem_primeFactors p.2
    haveI : Fact (p : ℕ).Prime := ⟨hp⟩
    haveI := hfin p
    haveI := Fintype.ofFinite (Q p)
    have hc0 : Nat.card (Q p) ≠ 0 := Nat.card_pos.ne'
    have huniq : ∀ {d : ℕ}, d.Prime → d ∣ Nat.card (Q p) → d = p := by
      intro d hd hdd
      haveI : Fact d.Prime := ⟨hd⟩
      rw [Nat.card_eq_fintype_card] at hdd
      obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card d hdd
      have hqy : q p • y = 0 := by
        obtain ⟨x, rfl⟩ := hsurj p y
        rw [← map_nsmul, ← map_zero ((rc (R := R) (q p)).mk')]
        exact (RingCon.eq _).mpr ⟨x, by rw [sub_zero, nsmul_eq_mul]⟩
      have := addOrderOf_dvd_of_nsmul_eq_zero hqy
      rw [hy] at this
      exact (Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow this)
    have he := Nat.eq_prime_pow_of_unique_prime_dvd hc0 huniq
    have hle : (Nat.card (Q p)).primeFactorsList.length ≤ n.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hn, ← he]
      exact hcdvd p
    rw [he]
    exact Nat.pow_le_pow_right hp.pos hle
  have hprod : ∏ p, q p = n := prod_q n hn
  have hcard_eq : ∀ p, Nat.card (Q p) = q p := by
    by_contra hne
    push_neg at hne
    obtain ⟨p0, hp0⟩ := hne
    have hlt : ∏ p, Nat.card (Q p) < ∏ p, q p :=
      Finset.prod_lt_prod (fun p _ => Nat.card_pos) (fun p _ => hcle p)
        ⟨p0, Finset.mem_univ _, lt_of_le_of_ne (hcle p0) hp0⟩
    have hge : n ≤ ∏ p, Nat.card (Q p) :=
      calc n = Nat.card R := hR.symm
        _ ≤ Nat.card (∀ p, Q p) := Nat.card_le_card_of_injective φ hinj
        _ = ∏ p, Nat.card (Q p) := Nat.card_pi
    omega
  have hnt : ∀ p, Nontrivial (Q p) := fun p =>
    Finite.one_lt_card_iff_nontrivial.mp (by
      have h2 : 2 ≤ q p := q_ge_two n p
      rw [hcard_eq]; omega)
  have hu_le : ∀ p, Nat.card (Q p)ˣ ≤ q p - 1 := fun p => by
    haveI := hnt p
    calc Nat.card (Q p)ˣ ≤ Nat.card (Q p) - 1 := card_units_le
      _ = q p - 1 := by rw [hcard_eq p]
  have hunits : Nat.card Rˣ ≤ ∏ p, Nat.card (Q p)ˣ := by
    rw [← Nat.card_pi, ← Nat.card_congr (MulEquiv.piUnits (M := Q)).toEquiv]
    exact Nat.card_le_card_of_injective _ (Units.map_injective (f := (φ : R →* ∀ p, Q p)) hinj)
  have hmax : maxUnits n = ∏ p, (q p - 1) :=
    (Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p - 1)).symm
  refine ⟨hunits.trans (hmax ▸ Finset.prod_le_prod' fun p _ => hu_le p), fun heq => ?_⟩
  have hueq : ∀ p, Nat.card (Q p)ˣ = q p - 1 := by
    by_contra hne
    push_neg at hne
    obtain ⟨p0, hp0⟩ := hne
    have hlt : ∏ p, Nat.card (Q p)ˣ < ∏ p, (q p - 1) :=
      Finset.prod_lt_prod (fun p _ => Nat.card_pos) (fun p _ => hu_le p)
        ⟨p0, Finset.mem_univ _, lt_of_le_of_ne (hu_le p0) hp0⟩
    omega
  have he : ∀ p, Nonempty (Q p ≃+* GF n p) := fun p => by
    haveI := hnt p
    exact toGF (Q p) n p (hcard_eq p)
      (units_of_card_eq (by rw [hueq p, hcard_eq p]))
  have hbij : Function.Bijective φ := hinj.bijective_of_nat_card_le (by
    rw [Nat.card_pi, hR]
    simp only [hcard_eq]
    exact hprod.le)
  exact ⟨(RingEquiv.ofBijective φ hbij).trans
    (RingEquiv.piCongrRight fun p => (he p).some)⟩

end MO273868

open MO273868 in
theorem OMA.solution : type_of% @OMA.S_mo_273868.main := by
  intro n hn0
  have hn : n ≠ 0 := hn0.ne'
  refine ⟨fun R _ _ hR => (key n hn R hR).1, ⟨∀ p : n.primeFactors, GF n p, inferInstance,
    inferInstance, ?_, ?_⟩, fun R S _ _ _ _ hR hS hRu hSu => ?_⟩
  · rw [Nat.card_pi]
    simp only [card_GF]
    exact prod_q n hn
  · rw [Nat.card_congr (MulEquiv.piUnits (M := fun p : n.primeFactors => GF n p)).toEquiv,
      Nat.card_pi]
    simp only [Nat.card_units, card_GF]
    exact Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p - 1)
  · obtain ⟨e1⟩ := (key n hn R hR).2 hRu
    obtain ⟨e2⟩ := (key n hn S hS).2 hSu
    exact ⟨e1.trans e2.symm⟩


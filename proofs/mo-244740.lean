import OMAStatements.S_mo_244740

open MvPolynomial OMA.S_mo_244740
open scoped ENat

private abbrev Coeff := Polynomial (ZMod 2)
private abbrev Base := FractionRing Coeff
private abbrev Closure := AlgebraicClosure Base

private noncomputable def parameter : Base := algebraMap Coeff Base Polynomial.X

private lemma not_square (x : Base) : x ^ 2 ≠ parameter := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective Coeff x
  intro hx
  have hq0 := nonZeroDivisors.ne_zero hq
  have hqm := map_ne_zero_iff _ (IsFractionRing.injective Coeff Base) |>.2 hq0
  rw [div_pow, div_eq_iff (pow_ne_zero _ hqm)] at hx
  have hpq : p ^ 2 = (Polynomial.X : Coeff) * q ^ 2 :=
    (IsFractionRing.injective Coeff Base) (by simpa only [parameter, map_mul, map_pow] using hx)
  have hn := congrArg Polynomial.natDegree hpq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_mul (pow_ne_zero _ hq0),
    Polynomial.natDegree_pow] at hn
  omega

private noncomputable def generator : MvPolynomial Unit Base := X () ^ 2 - C parameter

private lemma generator_degree : generator.totalDegree = 2 := by
  rw [generator, sub_eq_add_neg, ← map_neg]
  rw [totalDegree_add_eq_left_of_totalDegree_lt]
  · simp [totalDegree_X_pow]
  · simp [totalDegree_X_pow]

private lemma generator_ne : generator ≠ 0 := by
  intro he
  have hd := generator_degree
  simp [he] at hd

private lemma generator_prime : Prime generator := by
  let E := MvPolynomial.uniqueAlgEquiv Base Unit
  apply (MulEquiv.prime_iff E.toMulEquiv).mp
  have he : E generator = (Polynomial.X : Polynomial Base) ^ 2 - Polynomial.C parameter := by
    simp [generator, E]
  change Prime (E generator)
  rw [he]
  apply Irreducible.prime
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [Polynomial.natDegree_sub_C]
  · intro x hx
    exact not_square x (by simpa [Polynomial.IsRoot, sub_eq_zero] using hx)

private noncomputable def counterIdeal : Ideal (MvPolynomial Unit Base) := Ideal.span {generator}

private lemma zero_iff (x : Unit → Closure) :
    x ∈ zeros counterIdeal ↔ (x ()) ^ 2 = algebraMap Base Closure parameter := by
  let ev := MvPolynomial.eval₂Hom (algebraMap Base Closure) x
  have he : ev generator = (x ()) ^ 2 - algebraMap Base Closure parameter := by
    simp [ev, generator]
  constructor
  · intro hx
    have hz := hx generator (Ideal.mem_span_singleton_self _)
    change ev generator = 0 at hz
    rwa [he, sub_eq_zero] at hz
  · intro hx p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    change ev (generator * q) = 0
    rw [map_mul, he, hx, sub_self, zero_mul]

private lemma one_zero : (zeros counterIdeal).encard = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Base Closure parameter)
    (n := 2) (by decide)
  have hset : zeros counterIdeal = {fun _ : Unit => r} := by
    ext x
    rw [zero_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have two_zero : (2 : Closure) = 0 := CharP.cast_eq_zero Closure 2
      have hz : (x () - r) ^ 2 = 0 := by
        rw [sub_sq, two_zero, zero_mul, zero_mul, sub_zero, hx, hr]
        rw [← two_mul, two_zero, zero_mul]
      funext u
      cases u
      rw [pow_two, mul_eq_zero] at hz
      exact sub_eq_zero.mp (hz.elim id id)
    · intro hx
      simpa [hx] using hr
  simp [hset]

set_option maxHeartbeats 500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244740.main) := by
  intro h
  have hrad : counterIdeal.IsRadical := (Ideal.isPrime_span_singleton_of_prime generator_prime).isRadical
  let F : Finset (MvPolynomial Unit Base) := {generator}
  have hF : Ideal.span (F : Set (MvPolynomial Unit Base)) = counterIdeal := by
    simp [F, counterIdeal]
  have h' := h Base Unit F 1
  simp only [hF] at h'
  obtain ⟨_, G, hG, _, hdeg⟩ := h' hrad (by simpa using one_zero)
  have hz : Ideal.span (G : Set (MvPolynomial Unit Base)) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    intro p hp
    have hmem : p ∈ counterIdeal := hG ▸ Ideal.subset_span hp
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, rfl⟩
    by_cases hq : q = 0
    · simp [hq]
    · have hd := hdeg (generator * q) hp
      rw [totalDegree_mul_of_isDomain generator_ne hq, generator_degree] at hd
      omega
  apply generator_ne
  apply Ideal.mem_bot.mp
  apply hz
  rw [hG]
  exact Ideal.mem_span_singleton_self _

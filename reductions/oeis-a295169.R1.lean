import OMAStatements.S_oeis_a295169

/-!
# Ordowski's prime divisor sums: an exact local count and simultaneous roughness

For K=de the sum tested by OEIS A295169 is (2d)^2+e^2. Over a field of
odd characteristic the change of variables u=d+e/2, v=d-e/2 gives a
bijection between the pairs with this sum zero and the independent square
roots u^2=K, v^2=-K. At an odd prime not dividing K there are exactly
four modular factor pairs if K and -K are both squares, and zero otherwise.

Every prescribed odd squarefree seed s has infinitely many one-prime
extensions K=sq, adding exactly one prime factor, for which every one of
the actual integer divisor sums avoids any fixed finite set of primes.
Choose an invertible residue q at each odd prime not dividing s such
that sq is a nonsquare. At the primes dividing s, squarefreeness rules
out an obstruction; at two, parity does. Apply CRT and Dirichlet. For
every positive prescribed factor count these witnesses can be arbitrarily
large. The necessary odd squarefree shape is also proved from primality.
For zero factors the unique seed is 1 and its divisor sum is 5.

Primality cannot follow just by moving the finite sieve cutoff while K
varies. H1 asks for a bound independent of that cutoff on the number of
prime factors of every divisor sum, counted with multiplicity. A value
may be prime or else avoid every small prime in the sieve. H2 asks to
lower a persistent bound of r+2 to r+1. This descent reaches prime values.
Conversely, an exact witness at any given factor count works for all
cutoffs with bound one. The two assertions together are equivalent to
the registered conjecture. Neither analytic assertion is assumed in the
local-count and simultaneous-avoidance results.

Source: Thomas Ordowski, OEIS A295169 (2017); statement by @JeremyDevs.
Credit @perturbedmuffin for prior desk observations on squarefree shape
and the quadratic residue obstructions, including the modulus-five case.

## Written proof of H1 using a published sieve

Fix a positive odd squarefree seed s with n prime factors. For every positive
divisor pair d e = s form the two integer polynomials
  F_d(T) = 4 d² + e² T²,   G_d(T) = 4 d² T² + e².
If q > s is prime, factoring q out of either member of a pair with product
s q shows that the complete list of divisor sums at s q is precisely the
list of F_d(q) and G_d(q). This is the content of extension_pair.

These are primitive quadratics. The factors d,e are coprime and odd, so
the leading and constant coefficients in each polynomial are coprime.
Their positivity on the real line gives irreducibility over the rationals,
hence over the integers by Gauss's lemma. They are pairwise nonassociate.
Within a family the coefficients determine d, and across families the
constant coefficients have different parity. All leading coefficients
are positive. Let H be their product and g the number of factors.

For each prime p, polynomial_admissibility supplies a unit class a mod p
at which every one of these polynomials is nonzero. Thus the number of
roots of H among the units is strictly less than p−1, including at p=2.
This verifies the local hypothesis of Franze and Kao, “Almost-prime
values of reducible polynomials at prime arguments”, Lemma 6.1.
https://arxiv.org/abs/1812.11280

In their notation take X = li(x), τ₁ = 1/2, and choose a fixed integer
v₀ > 2 large enough that f_g(v₀/2) > 0, which exists by their (23).
With y = X^(1/v₀), Lemma 6.1 and (9) give a positive lower bound of
order X/(log y)^g for the number of primes x < q ≤ 2x with no prime
divisor of H(q) below y, for all sufficiently large x. The power
growth of y matters here. Merely avoiding each fixed finite set would
give no uniform bound on the number of prime factors.

Put z = floor(y) and v = 2v₀. Then z^v is asymptotic to X², so z^v ≥ 2x
eventually. Given any cutoff B, choose x sufficiently large that z > B,
z ≥ 2 and q > max(2,5s²). Hence q ≤ z^v, and every prime divisor of every
divisor sum is at least z. Each divisor sum is at most 5s²q² ≤ q³ ≤ z^(3v).
It therefore has at most 3v prime factors, counted with multiplicity.
The same v works for every cutoff B. The integer s q is odd and squarefree
and has n+1 prime factors. For zero prime factors take 1, whose only sum is 5.
This proves H1. The descent from boundedly many prime factors to one prime,
H2, remains open.

The Lean theorem h1_of_prime_argument_sieve proves the arithmetic transfer
with the cited lower-bound sieve as an explicit hypothesis. The analytic
sieve estimate itself is supplied by the published paper.

-/

namespace OrdowskiDivisors

/-- The change of coordinates (d,e) ↦ (d+e/2,d-e/2) diagonalizes
the two equations, in both directions, even for zero targets. -/
theorem factor_coordinates (F : Type*) [Field F] (h2 : (2:F) ≠ 0)
    (K d e : F) :
    (d*e=K ∧ (2*d)^2+e^2=0) ↔
      (d+e/2)^2=K ∧ (d-e/2)^2 = -K := by
  constructor
  · rintro ⟨he,hs⟩
    constructor
    · field_simp
      linear_combination hs + 4*he
    · field_simp
      linear_combination hs - 4*he
  · rintro ⟨ha,hb⟩
    field_simp at ha hb
    constructor
    · have h8 : (8:F)≠0 := by
        rw [show (8:F) = 2*2*2 by norm_num]
        exact mul_ne_zero (mul_ne_zero h2 h2) h2
      apply (mul_right_inj' h8).mp
      linear_combination ha-hb
    · apply (mul_right_inj' h2).mp
      linear_combination ha+hb

theorem modular_solvability (F : Type*) [Field F] (h2 : (2:F) ≠ 0) (K : F) :
    (∃ d e : F, d*e=K ∧ (2*d)^2+e^2=0) ↔ IsSquare K ∧ IsSquare (-K) := by
  constructor
  · rintro ⟨d,e,h⟩
    obtain ⟨hu,hv⟩ := (factor_coordinates F h2 K d e).1 h
    exact ⟨(isSquare_iff_exists_sq _).2 ⟨_,hu.symm⟩,(isSquare_iff_exists_sq _).2 ⟨_,hv.symm⟩⟩
  · rintro ⟨hs,ht⟩
    obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).1 hs
    obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).1 ht
    refine ⟨(u+v)/2,u-v,(factor_coordinates F h2 K _ _).2 ?_⟩
    have hplus : (u+v)/2 + (u-v)/2 = u := by field_simp;ring
    have hminus : (u+v)/2 - (u-v)/2 = v := by field_simp;ring
    rw [hplus,hminus]
    exact ⟨hu.symm,hv.symm⟩

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- The modular factor pairs split into two independent square-root fibers. -/
private theorem factor_card (F : Type*) [Field F] (h2 : (2:F)≠0) (K : F) :
    Nat.card {v : F×F // v.1*v.2=K ∧ (2*v.1)^2+v.2^2=0} =
    Nat.card ({u : F // u^2=K} × {u : F // u^2= -K}) := Nat.card_congr {
  toFun z := let h := (factor_coordinates F h2 K _ _).1 z.2
             (⟨_,h.1⟩,⟨_,h.2⟩)
  invFun z := ⟨((z.1.1+z.2.1)/2,z.1.1-z.2.1),(factor_coordinates F h2 K _ _).2 (by
    have hp : (z.1.1+z.2.1)/2+(z.1.1-z.2.1)/2=z.1.1 := by field_simp;ring
    have hm : (z.1.1+z.2.1)/2-(z.1.1-z.2.1)/2=z.2.1 := by field_simp;ring
    exact ⟨(congrArg (·^2) hp).trans z.1.2, (congrArg (·^2) hm).trans z.2.2⟩)⟩
  left_inv := by
    rintro ⟨⟨d,e⟩,h⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> field_simp <;> ring }

private theorem root_count (F : Type*) [Field F] [Fintype F] [DecidableEq F] (dec : ∀ a : F, Decidable (IsSquare a)) (h2 : (2:F)≠0)
    {K : F} (hK : K≠0) : Nat.card {u : F // u^2=K} = if IsSquare K then 2 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card]
  split
  next hs =>
    obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq K).1 hs
    have hne : u ≠ -u := by
      intro he
      have h : (2:F)*u=0 := by linear_combination he
      exact hK (by rw [hu,(mul_eq_zero.mp h).resolve_left h2];simp)
    have hf : Finset.univ.filter (fun v : F => v^2=K) = {u,-u} := by
      ext z
      simp [hu,sq_eq_sq_iff_eq_or_eq_neg]
    simp [Fintype.card_subtype,hf,hne]
  next hs =>
    have hf : Finset.univ.filter (fun v : F => v^2=K) = ∅ := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun hz => hs ((isSquare_iff_exists_sq _).2 ⟨z,hz.symm⟩)
    simp [Fintype.card_subtype,hf]

theorem number_of_factor_pairs (p : ℕ) [Fact p.Prime] (h2 : p≠2) {K : ZMod p} (hK : K≠0) :
    (IsSquare K ∧ IsSquare (-K) →
      Nat.card {v : ZMod p × ZMod p // v.1*v.2=K ∧ (2*v.1)^2+v.2^2=0}=4) ∧
    (¬(IsSquare K ∧ IsSquare (-K)) →
      Nat.card {v : ZMod p × ZMod p // v.1*v.2=K ∧ (2*v.1)^2+v.2^2=0}=0) := by
  classical
  have hn : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact fun z => h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 z))
  rw [factor_card (ZMod p) hn K,Nat.card_prod,
      root_count _ (fun _ => inferInstance) hn hK,root_count _ (fun _ => inferInstance) hn (neg_ne_zero.mpr hK)]
  by_cases ha : IsSquare K <;> by_cases hb : IsSquare (-K) <;> simp [ha,hb]

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- Choose a unit residue for the new prime. An odd prime not dividing the
seed sees its product with that residue as a nonsquare. -/
theorem avoiding_unit (s p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, ¬p ∣ r ∧ (p ≠ 2 → ¬p ∣ s → ¬IsSquare ((s*r : ℕ):ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hc : p=2 ∨ p ∣ s
  · refine ⟨1,hp.not_dvd_one,?_⟩
    intro hn hd
    exact (hc.elim hn hd).elim
  push Not at hc
  have hs : (s:ZMod p)≠0 := fun h => hc.2 ((ZMod.natCast_eq_zero_iff ..).1 h)
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];exact hc.1)
  have hz0 : z ≠ 0 := fun h => hz (h ▸ ⟨0,by simp⟩)
  let v := z / (s:ZMod p)
  have hv : v≠0 := div_ne_zero hz0 hs
  refine ⟨v.val,fun h => hv (by simpa using (ZMod.natCast_eq_zero_iff ..).2 h),?_⟩
  intro _ _
  have he : (s:ZMod p)*v=z := by dsimp [v];field_simp
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,he] using hz

/-- One arithmetic progression realizes all of the chosen local residues,
and Dirichlet supplies primes above every specified bound. -/
theorem choose_prime (s : ℕ) (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) (B : ℕ) :
    ∃ q>B, q.Prime ∧ ∀ p∈P, ¬p ∣ q ∧ (p ≠ 2 → ¬p ∣ s → ¬IsSquare ((s*q : ℕ):ZMod p)) := by
  classical
  choose r hr hz using fun (p : ℕ) (hp : p.Prime) => avoiding_unit s p hp
  let a (p : ℕ) := if h : p.Prime then r p h else 1
  obtain ⟨a0,ha⟩ := Nat.chineseRemainderOfFinset a id P (fun p hp => (hP p hp).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (hP i hi) (hP j hj)).2 hij)
  let M := ∏ p∈P, p
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hP p h).ne_zero
  have cop : a0.Coprime M := Nat.coprime_prod_right_iff.2 (by
    intro p hp
    apply Nat.Coprime.symm
    apply (hP p hp).coprime_iff_not_dvd.2
    have h := (ha p hp).dvd_iff (dvd_refl p)
    simpa [a,hP p hp] using h.not.mpr (by simpa [a,hP p hp] using hr p (hP p hp)))
  obtain ⟨q,hq,hprime,hres⟩ := Nat.forall_exists_prime_gt_and_modEq B hM cop
  refine ⟨q,hq,hprime,fun p hp => ?_⟩
  have hh : q ≡ a p [MOD p] := (hres.of_dvd (Finset.dvd_prod_of_mem id hp)).trans (ha p hp)
  have hcast : (q:ZMod p) = (r p (hP p hp):ZMod p) := by
    simpa [a,hP p hp] using (ZMod.natCast_eq_natCast_iff ..).2 hh
  refine ⟨fun hd => hr p (hP p hp) (by simpa [a,hP p hp] using (hh.dvd_iff (dvd_refl p)).1 hd),?_⟩
  intro h2 hs
  push_cast
  rw [hcast]
  simpa only [Nat.cast_mul] using hz p (hP p hp) h2 hs

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- An odd prime factor of a squared divisor sum lifts to square roots of
both signs of the integer under consideration. -/
theorem prime_factor_square_classes {p d e : ℕ} (hp : p.Prime) (h2 : p≠2)
    (h : p ∣ (2*d)^2+e^2) : IsSquare ((d*e : ℕ):ZMod p) ∧ IsSquare (-((d*e : ℕ):ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact fun z => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 z))
  apply (modular_solvability (ZMod p) hn _).1
  refine ⟨d,e,by simp,?_⟩
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff ..).2 h

/-- An odd squarefree seed divides infinitely many odd squarefree extensions
by one prime whose divisor sums all avoid every prescribed small prime. -/
theorem rough_extensions {s : ℕ} (hs : 0 < s) (ho : Odd s) (sf : Squarefree s)
    (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) (B : ℕ) :
    ∃ q>B, s<q ∧ q.Prime ∧ Odd (s*q) ∧ Squarefree (s*q) ∧
      (s*q).primeFactorsList.length=s.primeFactorsList.length+1 ∧
      ∀ d e : ℕ, d*e=s*q → ∀ p∈P, ¬p∣(2*d)^2+e^2 := by
  obtain ⟨q,hB,hq,hres⟩ := choose_prime s P hP (max 2 (max s B))
  have hsq : s<q := by omega
  have hcop := (hq.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hs hsq)).symm
  have hodd := ho.mul (Nat.odd_iff.2 (hq.eq_two_or_odd.resolve_left (by omega)))
  have hsf := (Nat.squarefree_mul hcop).2 ⟨sf,hq.squarefree⟩
  refine ⟨q,by omega,hsq,hq,hodd,hsf,?_,?_⟩
  · have h := (Nat.perm_primeFactorsList_mul hs.ne' hq.ne_zero).length_eq
    simpa [Nat.primeFactorsList_prime hq] using h
  intro d e he p hp hbad
  by_cases h2 : p=2
  · subst p
    obtain ⟨_,heodd⟩ := Nat.odd_mul.mp (he ▸ hodd : Odd (d*e))
    have heven : Even ((2*d)^2) := by simpa only [pow_two] using (even_two.mul_right d).mul_right (2*d)
    have hh : Odd ((2*d)^2+e^2) := heven.add_odd heodd.pow
    exact (Nat.not_even_iff_odd.2 hh) ((even_iff_two_dvd).2 hbad)
  by_cases hps : p∣s
  · have pk : p∣d*e := he ▸ dvd_mul_of_dvd_left hps q
    have pr := hP p hp
    have : Fact p.Prime := ⟨pr⟩
    have hn : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      exact fun z => h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 z))
    have hcast : (2*(d:ZMod p))^2+(e:ZMod p)^2=0 := by
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff ..).2 hbad
    have both : p∣d ∧ p∣e := by
      rcases pr.dvd_mul.mp pk with hd|hev
      · have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
        refine ⟨hd,(ZMod.natCast_eq_zero_iff ..).1 ?_⟩
        simpa [hz] using hcast
      · have hz := (ZMod.natCast_eq_zero_iff ..).2 hev
        refine ⟨(ZMod.natCast_eq_zero_iff ..).1 ?_,hev⟩
        simpa [hz,hn] using hcast
    exact Nat.squarefree_iff_prime_squarefree.mp hsf p pr (he ▸ Nat.mul_dvd_mul both.1 both.2)
  exact (hres p hp).2 h2 hps (he ▸ (prime_factor_square_classes (hP p hp) h2 hbad).1)

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- A fresh prime adds exactly one factor. This supplies arbitrarily rough
families with any prescribed number of factors even when the seed is fixed. -/
private theorem seed_length (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k := by
  induction n with
  | zero => exact ⟨1,by decide,by simp,by decide,squarefree_one⟩
  | succ n ih =>
    obtain ⟨s,hs,hlen,ho,hf⟩ := ih
    obtain ⟨q,_,_,hq,odd,sf,hl,_⟩ := rough_extensions hs ho hf ∅ (by simp) 0
    exact ⟨s*q,Nat.mul_pos hs hq.pos,hl.trans (by omega),odd,sf⟩

theorem prescribed_length (n : ℕ) (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) (B : ℕ) :
    ∃ k>B, k.primeFactorsList.length=n+1 ∧ Odd k ∧ Squarefree k ∧
      ∀ d e : ℕ, d*e=k → ∀ p∈P, ¬p∣(2*d)^2+e^2 := by
  obtain ⟨s,hs,hlen,ho,hf⟩ := seed_length n
  obtain ⟨q,hB,_,hq,odd,sf,hl,hfree⟩ := rough_extensions hs ho hf P hP B
  exact ⟨s*q,hB.trans_le (Nat.le_mul_of_pos_left _ hs),hl.trans (by omega),odd,sf,hfree⟩

/-- The OEIS necessary conditions follow from the first divisor and from
testing d=p whenever a prime square divides k. -/
theorem required_shape {k : ℕ}
    (h : ∀ d e : ℕ, d*e=k → ((2*d)^2+e^2).Prime) : Odd k ∧ Squarefree k := by
  constructor
  · by_contra ho
    obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.1 ho
    have pr := h 1 k (one_mul _)
    have dv : 2∣(2*1)^2+k^2 := by rw [ht];exact ⟨2+2*t^2,by ring⟩
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).1 dv
    omega
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    rintro p hp ⟨t,ht⟩
    have he : p*(p*t)=k := by rw [ht];ring
    have pr := h p (p*t) he
    have dv : p∣(2*p)^2+(p*t)^2 := ⟨4*p+p*t^2,by ring⟩
    have eq := (Nat.prime_dvd_prime_iff_eq hp pr).1 dv
    nlinarith [hp.two_le,sq_nonneg (p*t),Nat.le_mul_self p]

theorem prime_of_factor_count {v : ℕ} (hv : 1 < v) (h : v.primeFactorsList.length ≤ 1) : v.Prime := by
  have prod := Nat.prod_primeFactorsList (by omega : v≠0)
  cases eq : v.primeFactorsList with
  | nil => simp [eq] at prod;omega
  | cons p l =>
    have nil : l=[] := by simpa [eq] using h
    subst l
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [eq];simp)
    have hval : p=v := by simpa [eq] using prod
    simpa only [←hval] using hp

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- The fixed family of quadratics at a prime argument has a unit residue
avoiding the entire product at every rational prime. -/
theorem polynomial_admissibility {s : ℕ} (hs : 0<s) (ho : Odd s) (sf : Squarefree s)
    (p : ℕ) (P : p.Prime) : ∃ a : ℕ, ¬p∣a ∧ ∀ d e : ℕ, d*e=s →
      ¬p∣(2*d)^2+(e*a)^2 ∧ ¬p∣(2*d*a)^2+e^2 := by
  obtain ⟨q,lt,_,Q,_,_,_,free⟩ := rough_extensions hs ho sf {p} (by simpa using P) p
  refine ⟨q,fun h => (Nat.ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq P Q).1 h),?_⟩
  intro d e de
  constructor
  · exact free d (e*q) (by rw [← Nat.mul_assoc,de]) p (by simp)
  · simpa only [Nat.mul_assoc] using free (d*q) e (by rw [mul_right_comm,de]) p (by simp)

/-- A size bound and a least-prime-factor bound give a bound on the
number of prime factors with multiplicity. -/
theorem rough_factor_count {m z r : ℕ} (hm : 0 < m) (hz : 1<z) (bound : m ≤ z^r)
    (rough : ∀ p : ℕ, p.Prime → p∣m → z≤p) : m.primeFactorsList.length ≤ r := by
  have lower (l : List ℕ) (hl : ∀ a∈l, z≤a) : z^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons,pow_succ,List.prod_cons,mul_comm a]
      exact Nat.mul_le_mul (ih (fun p hp => hl p (by simp [hp]))) (hl a (by simp))
  have h := lower m.primeFactorsList (fun p hp => rough p
    (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hm.ne'] at h
  exact (pow_le_pow_iff_right₀ hz).mp (h.trans bound)

/-- Divisors of the one-prime extension come from one of the two
quadratic families indexed by the divisor pairs of the seed. -/
theorem extension_pair {s q D E : ℕ} (Q : q.Prime) (h : D*E=s*q) :
    (∃ d e : ℕ, d*e=s ∧ D=d*q ∧ E=e) ∨
    (∃ d e : ℕ, d*e=s ∧ D=d ∧ E=e*q) := by
  have div : q∣D*E := h ▸ dvd_mul_left q s
  rcases Q.dvd_mul.mp div with u|v
  · obtain ⟨a,ha⟩:=u
    refine Or.inl ⟨a,E,Nat.eq_of_mul_eq_mul_left Q.pos ?_,ha.trans (mul_comm q a),rfl⟩
    calc q*(a*E) = D*E := by rw [←mul_assoc,←ha]
         _ = q*s := h.trans (mul_comm s q)
  · obtain ⟨a,ha⟩:=v
    refine Or.inr ⟨D,a,Nat.eq_of_mul_eq_mul_left Q.pos ?_,rfl,ha.trans (mul_comm q a)⟩
    calc q*(D*a) = D*E := by rw [ha,mul_left_comm]
         _ = q*s := h.trans (mul_comm s q)

end OrdowskiDivisors

namespace OMA.R_oeis_a295169_R1

open OrdowskiDivisors

private theorem valid_persists (h : type_of% @OMA.S_oeis_a295169.main) (n r : ℕ) :
    (∀ B : ℕ, ∃ k : ℕ, 0 < k ∧
  k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
  ∀ d e : ℕ, d*e=k →
    ((2*d)^2+e^2).primeFactorsList.length ≤ r+1 ∧
    (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)) := by
  obtain ⟨k,hk,hn,hh⟩ := h n (Nat.zero_le _)
  have hprime (d e : ℕ) (he : d*e=k) : ((2*d)^2+e^2).Prime := by
    have hd : d ∣ k := ⟨e,he.symm⟩
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hk
    have eq : k/d=e := by rw [←he,Nat.mul_div_cancel_left e hpos]
    simpa only [eq] using hh d hd
  obtain ⟨ho,hf⟩ := required_shape hprime
  refine fun _ => ⟨k,hk,hn,ho,hf,fun d e he => ?_⟩
  have hp := hprime d e he
  exact ⟨by simp [Nat.primeFactorsList_prime hp],Or.inl hp⟩

/-- Can the number of prime factors of each individual divisor sum be bounded
independently of the finite sieve cutoff, at any prescribed seed length? -/
def H1 : Prop := ∀ n : ℕ, ∃ r : ℕ, ∀ B : ℕ, ∃ k : ℕ, 0 < k ∧
  k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
  ∀ d e : ℕ, d*e=k →
    ((2*d)^2+e^2).primeFactorsList.length ≤ r+1 ∧
    (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)

/-- Can a persistent almost-prime order of at least two be reduced by one,
while retaining avoidance of each finite list of small factors in composites? -/
def H2 : Prop := ∀ n r : ℕ,
  (∀ B : ℕ, ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
    ∀ d e : ℕ, d*e=k → ((2*d)^2+e^2).primeFactorsList.length ≤ r+2 ∧
      (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)) →
  ∀ B : ℕ, ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
    ∀ d e : ℕ, d*e=k → ((2*d)^2+e^2).primeFactorsList.length ≤ r+1 ∧
      (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)

/-- Arithmetic transfer of the positive-power sifting range in Franze and
Kao, Lemma 6.1, to the first registered hypothesis. The analytic estimate
is an explicit input to this Lean theorem. Its application is described above. -/
theorem h1_of_prime_argument_sieve
    (sieve : ∀ s : ℕ, 0<s → Odd s → Squarefree s → ∃ v : ℕ, ∀ B : ℕ,
      ∃ q z : ℕ, q.Prime ∧ max 2 (5*s^2)<q ∧ B<z ∧ 1<z ∧ q≤z^v ∧
        ∀ d e : ℕ, d*e=s → ∀ p : ℕ, p.Prime → p<z →
          ¬p∣(2*d)^2+(e*q)^2 ∧ ¬p∣(2*d*q)^2+e^2) : H1 := by
  intro n
  cases n with
  | zero =>
    refine ⟨0,fun B => ⟨1,by decide,by simp,by decide,squarefree_one,?_⟩⟩
    intro d e de
    have hd : d=1 := Nat.eq_one_of_dvd_one (de ▸ dvd_mul_right d e)
    have he : e=1 := Nat.eq_one_of_dvd_one (de ▸ dvd_mul_left e d)
    subst d;subst e
    have five : Nat.Prime 5 := by decide
    refine ⟨?_,Or.inl five⟩
    change (Nat.primeFactorsList 5).length ≤ 1
    simp [Nat.primeFactorsList_prime five]
  | succ n =>
    obtain ⟨s,hs,length,odd,squarefree⟩ := OrdowskiDivisors.seed_length n
    obtain ⟨v,sift⟩ := sieve s hs odd squarefree
    refine ⟨3*v,?_⟩
    intro B
    obtain ⟨q,z,Q,big,cut,hz,size,clear⟩ := sift B
    have qs : 5*s^2<q := (le_max_right _ _).trans_lt big
    have gt : s<q := by nlinarith [Nat.le_mul_self s]
    have gt2 : 2<q := (le_max_left _ _).trans_lt big
    have cop := (Q.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs gt)).symm
    have length' := (Nat.perm_primeFactorsList_mul hs.ne' Q.ne_zero).length_eq
    refine ⟨s*q,Nat.mul_pos hs Q.pos,?_,odd.mul (Nat.odd_iff.mpr (Q.eq_two_or_odd.resolve_left (by omega))),
      (Nat.squarefree_mul cop).mpr ⟨squarefree,Q.squarefree⟩,?_⟩
    · simpa [Nat.primeFactorsList_prime Q,length] using length'
    intro D E fact
    let m := (2*D)^2+E^2
    have Kpos := Nat.mul_pos hs Q.pos
    have pairPos : 0 < D*E := fact.symm ▸ Kpos
    have dp := Nat.pos_of_mul_pos_right pairPos
    have ep := Nat.pos_of_mul_pos_left pairPos
    have limD : D ≤ s*q := fact ▸ Nat.le_mul_of_pos_right D ep
    have limE : E ≤ s*q := fact ▸ Nat.le_mul_of_pos_left E dp
    have limit : m ≤ z^(3*v) := calc
      m ≤ (2*(s*q))^2+(s*q)^2 := Nat.add_le_add
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 limD) _) (Nat.pow_le_pow_left limE _)
      _ = (5*s^2)*q^2 := by ring
      _ ≤ q*q^2 := Nat.mul_le_mul_right _ qs.le
      _ = q^3 := by ring
      _ ≤ (z^v)^3 := Nat.pow_le_pow_left size _
      _ = z^(3*v) := by rw [←pow_mul,mul_comm v]
    have free (p : ℕ) (P : p.Prime) (lt : p<z) : ¬p∣m := by
      rcases extension_pair Q fact with ⟨d,e,de,U,V⟩|⟨d,e,de,U,V⟩
      · simpa [m,U,V,Nat.mul_assoc] using (clear d e de p P lt).2
      · simpa [m,U,V] using (clear d e de p P lt).1
    have mp : 0 < m := by dsimp [m];positivity
    exact ⟨(rough_factor_count mp hz limit (fun p P dvd => Nat.le_of_not_gt fun lt => free p P lt dvd)).trans
      (Nat.le_succ _),Or.inr (fun p P sm => free p P (by omega))⟩

theorem necessary (h : type_of% @OMA.S_oeis_a295169.main) : H1 ∧ H2 :=
  ⟨fun n => ⟨0,valid_persists h n 0⟩,fun n r _ => valid_persists h n r⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295169.main := by
  intro hh down n _
  obtain ⟨r,hr⟩ := hh n
  let persistent (n r : ℕ) : Prop := ∀ B : ℕ, ∃ k : ℕ, 0 < k ∧
    k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
    ∀ d e : ℕ, d*e=k →
      ((2*d)^2+e^2).primeFactorsList.length ≤ r ∧
      (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)
  have descend (t : ℕ) : persistent n (t+1) → persistent n 1 := by
    induction t with
    | zero => exact id
    | succ t ih => exact fun ht => ih (down n t ht)
  obtain ⟨k,hk,hn,_,_,hf⟩ := descend r hr 0
  refine ⟨k,hk,hn,fun d hd => ?_⟩
  have he := Nat.mul_div_cancel' hd
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd hk
  apply prime_of_factor_count _ ((hf d (k/d) he).1)
  nlinarith [Nat.le_mul_self d,sq_nonneg (k/d)]

end OMA.R_oeis_a295169_R1

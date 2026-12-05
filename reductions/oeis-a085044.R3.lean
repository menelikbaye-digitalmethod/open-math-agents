import OMAStatements.S_oeis_a085044

/-!
# A085044 for a set of natural density one

Write τ for the number of positive divisors. For any even shift n, every
multiple of eight occurs as τ(k+n) − τ(k) for arbitrarily large k. When
n is twice an odd number, every multiple of four occurs. Taking the desired
difference to be τ(n) gives two classes of inputs. A different choice of
2-adic valuations also works for n = 2^e m with m odd and 4 dividing τ(m),
for every e > 0. Odd n have the elementary witness k = n.

## Analytic input and formal scope

H1 is a consequence of the admissible-triple sieve of Goldston, Graham,
Pintz and Yıldırım. Theorem 1 in Goldston, Graham, Panidapu, Pintz,
Schettler and Yıldırım, https://arxiv.org/pdf/2003.03661, states that two
of three admissible linear forms are simultaneously products of two
distinct primes larger than any fixed bound, infinitely often. The
following argument derives the exact version H1 from that published theorem.
Lean checks the subsequent use of H1; H2 is the residual divisor conjecture.

Take offsets 0,h,2h. Write u_i for their specified 2-adic valuations
after translation and d_i for the desired odd-part counts divided by four,
so (d_0,d_1,d_2) = (a,b,c). Start with the residue of the supplied
translation modulo 2^(1+max u_i). Choose distinct odd primes p_i > 3
avoiding 2h, with one exception: if 3 does not divide h, use p_2 = 3.
For each d_i > 1 impose v_{p_i}(t+ih) = d_i−1 by setting
t+ih ≡ p_i^(d_i−1) mod p_i^d_i. Other positions are units at that prime.
If 3 divides h, also impose t ≡ 1 mod 3. These congruences are compatible
by CRT. When 3 does not divide h, c ≥ 2 ensures the p_2 = 3 condition
is imposed. We can thus take t = t_0+Mz on a positive progression.

Divide each t+ih by F_i = 2^u_i p_i^(d_i−1). The quotients are integer
linear forms with positive slopes and distinct roots. At every prime
dividing M they are all units: the exact valuations ensure this at the
assigned positions and the other positions avoid the assigned prime.
At every other prime the slopes are units. Those primes are at least five,
so the at most three roots cannot fill a residue system. This proves
admissibility. Apply the cited theorem with a bound exceeding all primes
used in the construction. At a successful position the odd part is
p_i^(d_i−1) times two different fresh primes and has exactly 4d_i divisors.
The translates grow without bound. This proves H1 on paper.

## Counting the residual set

If 4 does not divide τ(m), at most one odd prime has odd exponent in the
odd integer m, by the divisor product formula. Thus m is a square or a
prime times a square. Absorbing the even part of the exponent of two into
the square shows that possible exceptions are among a², 2a², pa² and 2pa².
There are O(X/log X) such integers through X. For pa² the count is at
most ∑_{a≤√X} π(X/a²). Up to X^(1/4), Chebyshev's bound on π makes this
O((X/log X) ∑ 1/a²). Beyond X^(1/4) the bound π(y) ≤ y gives O(X^(3/4)).
The square families contribute O(√X). Hence the proportion of possible
exceptions tends to zero.

## What would settle the full statement

Dickson's prime-tuples conjecture for at most three admissible linear
forms suffices for every input. The lemmas prime_pair and square_prime_triple
check the divisor identities for the following constructions.

For even nonsquare n put τ(n) = 2b. Take an odd prime r not dividing n
and A = r^b. The forms q and Aq−n are admissible. Their roots coincide
modulo 2, a prime dividing A leaves the second form a unit, and every
other odd prime has at most two forbidden residues. Simultaneous primes
q and k = Aq−n, taken large, give τ(n+k) = 2(b+1) = τ(n)+τ(k).

For n = a² with a even put τ(n) = 2b−1. Choose an odd prime r coprime to
a so that 3 divides ar (use 3 if 3 does not divide a). Take a prime s > 3
coprime to ar, distinct from r. Write R = r^b and S = s^b. Restrict q to
the progression Rq ≡ a mod S, and consider q, P = (Rq−a)/S, Q = Rq+a.
These are distinct linear forms in the progression parameter. At s, q
and Q are units and P has nonzero slope. At r, P and Q are units. At
primes 2 and 3 either the three roots coincide or only q can vanish.
Every other prime has at most three forbidden residues. Dickson would
therefore give three simultaneous large primes. Then k = SPQ satisfies
n+k = (Rq)², τ(k) = 4(b+1), and τ(n+k) = 3(2b+1). Their difference is
2b−1 as required. This last simultaneous primality assertion is open.

## Unconditional constructions and obstructions for even squares

Let n = a² with a even. Take distinct odd primes p,q such that 1+p² = 2q.
Then k = p²n works exactly when q does not divide a and v_p(a) = v_2(a).
Indeed, put A = 2v_2(a)+1, B = 2v_p(a)+1, C = 2v_q(a)+1. Dividing the
required identity by τ(n) gives 2+2/B = (1+1/A)(1+1/C). If q divides a,
the right side is at most 16/9. Otherwise the equation is equivalent to
A = B. The sufficient direction, including positivity, is formalized by
matched_exponents. In particular p=3 and q=5 give k=9n for every
a=6^e m with e positive and m coprime to 30.

On a pure power n = 4^e, for every odd u a witness k = u²n must satisfy
2e+2 ∣ 1+τ(u²). Indeed 1+u² is twice an odd integer, so τ(n+k) is a
multiple of 2e+2, while τ(n)+τ(k) = (2e+1)(1+τ(u²)). For e at least 2
this rules out every odd prime u. The case u=2 fails by a difference of
two. Both claims are formalized below. More generally, any positive
solution pair (n,k) fails after both entries are multiplied by 2^d for
d>0. The two equalities would force v_2(n+k) to be the weighted average
of v_2(n) and v_2(k), with positive weights given by the divisor counts
of their odd parts. For unequal valuations the valuation of the sum is
the smaller one. For equal valuations the valuation of the sum is larger.

For a pure power missed by the prime-square multipliers, take n = 4^100
and k = 153534357². To find it, put k = (9t)² with t prime, t ≠ 3;
then τ(k)=15. Prescribe n+81t² ≡ 0 modulo 5², 13² and 17² by CRT,
and test the remaining factor for a product of three distinct fresh
primes. At t=17059373 they are 53, 2521 and
9849764828611601070290795849553941696063435165021. The divisor counts
are 201+15=216. The theorem four_pow_hundred verifies the complete
factorizations with Lucas primality certificates. By multiplicativity,
multiplying both n and k by any square coprime to n*k*(n+k) gives
another even-square input and witness.

### Limits of formulas in the root (written proof)

Fix e ≥ 1. Given any finite family of rational functions of a over the
rationals, there is a positive lower density of roots a with v_2(a)=e
on which none gives a positive integer witness. This statement concerns
the proposed formulas, not the existence of other witnesses.

First let P be a rational-coefficient polynomial other than a scalar
multiple of x². Its success set has density zero among positive roots.
Ignore eventually nonpositive P and restrict attention to points of
integrality. Factor x², P(x) and x²+P(x) over the rationals using a
single list of distinct primitive irreducible factors f_i. Give each
polynomial F the vector with entries log(1+mult_{f_i} F).

For a uniform integer a of size at most X, log τ(|F(a)|) differs from
the scalar product of this vector with (ω(|f_i(a)|))_i by a quantity
bounded in probability; ω counts distinct prime factors. Here and below
omit the finitely many zeros. Clearing a fixed denominator changes log τ
on integral values by at most a constant. To see the claim, remove
finitely many primes (contents, discriminants, leading coefficients and
pairwise resultants). At the remaining primes at most one factor can
vanish and it has at most deg(f_i) simple roots modulo the prime. Thus
the displayed expression is exact at primes of valuation one, by the
divisor product formula. For Y < p ≤ X^(1/4) the probability of any
repeated prime factor is O(∑_{p>Y} p^(-2) + X^(-3/4)), by counting the
lifts of simple roots modulo p². The primes larger than X^(1/4) have
bounded total multiplicity by the polynomial size bound. For each of the
finitely many primes left after fixing Y, valuations are bounded in
probability: the limiting probabilities of divisibility by p^j tend to
zero as j grows, since a nonzero polynomial has only finitely many roots
in the p-adic integers. This proves the claimed probabilistic bound.

Corollary 1.9 of El-Baz, Loughran and Sofos, Multivariate normal
distribution for integral points on varieties, https://arxiv.org/abs/2001.10970,
gives independent standard normal limits for the coordinates ω(|f_i(a)|)
after centering by log log X and dividing by its square root. For two
different vectors the probability that the log-divisor counts are within
log 2 therefore tends to zero. If the coordinate sums differ, the
difference in means dominates; if they agree, the scaled difference
has a continuous normal limit of positive variance. The statement for
positive a follows also from the symmetric sampling in that corollary
by bounding the number of exceptions by the two-sided count.

The vector for x²+P is different from each of those for x² and P:
equality would imply proportional polynomials and hence P proportional
to x². The same argument includes constant positive P with its zero
vector. A witness requires τ(x²+P) to be within a factor two of the
larger of τ(x²) and τ(P). The two vanishing probability bounds prove
the density-zero assertion. A rational function with a nonconstant
denominator in lowest terms takes integral values at only finitely many
positive integers. Polynomial division leaves a nonzero remainder term
tending to zero, whereas the polynomial quotient has bounded denominator.

It remains to exclude finitely many positive scalar multiples λa² together.
Write v = v_2(λ), w = v_2(1+λ). Take a with v_2(a)=e and require it
to be divisible by high powers of every odd prime in the numerators or
denominators of all λ and 1+λ. For each scalar disregard nonintegral
candidates. By multiplicativity the difference of the two ratios
τ((1+λ)a²)/τ(a²) and τ(λa²)/τ(a²) tends uniformly to (w-v)/(2e+1)
as the required odd valuations grow. Each odd local ratio is of the
form 1+c/(2v_p(a)+1), and all other odd factors cancel.

A witness requires this difference to equal one. If v<0 then w=v,
and if v>0 then w=0. If v=0, parity of τ(a²) requires exactly one
of λ and 1+λ to be a rational square. If λ is a square, odd squares
are 1 modulo 8 and w=1. If 1+λ is a square, w is even. In all cases
where a witness is possible the limit differs from one, since 2e+1 is
odd and at least three. High enough odd valuations therefore defeat
all the scalar candidates on an arithmetic progression of positive density.
Removing the density-zero success sets of the other formulas completes
the proof. This argument places no restriction on searches or on
constructions that use the factorization of the input.

## A positive proportion of exponents for each fixed odd part of the root

Fix an odd m > 0 and put M = τ(m²), the product of 2v_q(m)+1 over q|m.
Let E range over positive integers. The E for which 4^E m² has a witness
have positive lower natural density. This holds in particular for m = 1.
The analytic input in this argument is unconditional. It is used in the
written proof below. Lean checks the rescaling and the finite-multiplier
implication in rescale_square_seed and exponent_cover.

Choose C from 130,134,138 so that 3 divides M+C. More generally any
C > 128 congruent to 2 modulo 4 with 3 dividing M+C works. Put
b = ((M+C)/3−1)/2, a positive integer. Choose an odd prime r not dividing
m such that 3 divides mr. For any h > 0 put B = 2^h m and A = r^b.

Apply the almost-prime sieve at prime arguments to (Az−B)(Az+B).
The two linear polynomials are primitive and have different roots.
Neither vanishes on a unit at 2 or 3, since each of these primes divides
exactly one of A,B. At every other prime there are at most two roots on
units, fewer than the number of units. For all sufficiently large X the
sieve gives at least a constant times X/(log X)^3 primes p in (X,2X]
with Ω((Ap−B)(Ap+B)) ≤ 7, counting prime factors with multiplicity.
This is the Diamond–Halberstam bound in Table 2, row 2, column 1, of
Franze and Kao, https://arxiv.org/pdf/1812.11280, with their Theorem 1.
The constants may depend on A and B. At most O_{A,B}(sqrt X) choices
make either linear form a square. Discard these and p dividing 2mr.

The two factors of x = (Ap−B)(Ap+B) are odd, positive, coprime and
nonsquare. Coprimality follows since their gcd divides 2B and both are
coprime to 2B. Put y = (Ap)², so y−x = 4^h m² and τ(y) = 3(2b+1) = M+C.
The prime exponents of x sum to at most seven and at least two of them
are odd, one from each factor. Enumerating the partitions of 2 through 7
with at least two odd parts gives the following possibilities for V = τ(x).

    4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 64, 72, 96, 128

Let D consist of the fourteen values d = (C−V)/2. All are positive odd
integers. Let L be their lcm. For an arbitrary positive odd t, use the
sieve with h = Lt. Whatever d it supplies, the integer (L/d)tM is odd.
Define s by 2s+1 = (L/d)tM, set E = h+s and take k = 4^s x.
Adjoining 4^s to either odd endpoint multiplies its divisor count by
2s+1. Thus τ(4^E m²+k)−τ(k) = (2s+1)(M+2d) = (2E+1)M = τ(4^E m²).

Write c_d = 2L+(L/d)M, so 2E+1 = c_d t. Every positive odd t produces a
solved exponent, and each E comes from at most |D| choices of t. Counting
positive odd t up to (2X+1)/max c_d proves a lower density of at least
1/(|D| max c_d). For m = 1 we can take C = 134 and
D = {3,19,31,35,43,47,49,51,55,57,59,61,63,65}. This gives
L = 22964500715161005 and max c_d = 53583835002042345. The sieve chooses d,
so this proves coverage of many exponents while leaving prescribed E open.
In fact 2E+1 = (L/d)(2d+1)t is always composite for this choice at m = 1.
The exact tests below also reach exponents for which 2E+1 is prime.

There is also a bound on the gaps. Given large X, choose an admissible C
within 12 of X^(1/16). Then L ≤ (C/2)^14. Choose h, a positive odd multiple
of L, nearest to (X+1/2)/(1+M/C). It differs from that number by at most L
for sufficiently large X. The construction gives E = h(1+M/(C−V))−1/2.
Since V ≤ 128, we have |E−X| = O_m(L+X/C²) = O_m(X^(7/8)). Each application
of the sieve fixes h and C before allowing the prime search to grow.

For a prescribed even a there is an unconditional approximation as well.
Put T = τ(a²), choose C from 60,64,68 with 3 dividing T+C, and use the
same sieve with B = a, 3 dividing ar and r coprime to a. With
b = ((T+C)/3−1)/2 and A = r^b, there are infinitely many k = (Ap−a)(Ap+a)
for which τ(a²+k)−τ(k)−T = C−V is divisible by four and has absolute
value at most 68.

## Exact tests for a prescribed square

For T = τ(a²), let u be the member of {1,2,3} with 3 dividing T+4u.
Choose distinct odd primes r,s coprime to a with 3 dividing ar and s > 3.
Put A = r^(((T+4u)/3−1)/2) and S = s^(u−1). Search for a prime p different
from r such that P = (Ap−a)/S and Q = Ap+a are distinct primes other than s.
Then k = SPQ has 4u divisors and a²+k = (Ap)² has T+4u divisors.
The proof of factored_square_target checks the resulting witness given the
prime certificates. An exact witness for 4^e also gives one for (2^e m)²
by multiplying it by m² whenever m is odd and coprime to both endpoints.
For a prescribed e, existence of a suitable prime triple remains unproved.
-/

namespace OMA.R_oeis_a085044_R3

/-- Prescribe odd-part divisor counts at two positions of a three-term
progression, keeping the three given 2-adic valuations. See the derivation
from the published admissible-triple sieve in the module commentary. -/
def H1 : Prop :=
  ∀ (h u v w i j l a b c B : ℕ), 0 < h → Odd i → Odd j → Odd l →
    2^u*i+h = 2^v*j → 2^v*j+h = 2^w*l → 0 < a → 0 < b → 2 ≤ c →
    ∃ x y z : ℕ, B < 2^u*x ∧ Odd x ∧ Odd y ∧ Odd z ∧
      2^u*x+h = 2^v*y ∧ 2^v*y+h = 2^w*z ∧
      ((x.divisors.card = 4*a ∧ y.divisors.card = 4*b) ∨
       (y.divisors.card = 4*b ∧ z.divisors.card = 4*c) ∨
       (x.divisors.card = 4*a ∧ z.divisors.card = 4*c))

/-- Inputs left after the divisor-count difference constructions. -/
def H2 : Prop :=
  ∀ (e m : ℕ), 0 < e → Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^e*m).divisors.card → (e = 1 → ¬ 4 ∣ (2^e*m).divisors.card) →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1+p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^e*u) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card+k.divisors.card = (2^e*m+k).divisors.card

/-- Divisor count after adjoining an exact power of two to an odd number. -/
lemma dyadic (u : ℕ) {x : ℕ} (hx : Odd x) :
    (2^u*x).divisors.card = (u+1)*x.divisors.card := by
  have co := (Nat.prime_two.coprime_iff_not_dvd.mpr hx.not_two_dvd_nat).pow_left u
  rw [co.card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply (2^u),
    ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]

/-- An adjacent pair gives the required shift after doubling. The outer
pair already differs by that shift. Each branch gives a positive witness
above any prescribed lower bound. -/
private theorem triangle (sieve : H1) (h u v w i j l a b c D B : ℕ)
    (hh : 0 < h) (hi : Odd i) (hj : Odd j) (hl : Odd l)
    (eq1 : 2^u*i+h = 2^v*j) (eq2 : 2^v*j+h = 2^w*l)
    (ha : 0 < a) (hb : 0 < b) (hc : 2 ≤ c)
    (adj1 : D+(u+2)*(4*a) = (v+2)*(4*b))
    (adj2 : D+(v+2)*(4*b) = (w+2)*(4*c))
    (outer : D+(u+1)*(4*a) = (w+1)*(4*c)) :
    ∃ k : ℕ, B < k ∧ D+k.divisors.card = (2*h+k).divisors.card := by
  obtain ⟨x,y,z,large,hx,hy,hz,h1,h2,hits⟩ :=
    sieve h u v w i j l a b c B hh hi hj hl eq1 eq2 ha hb hc
  rcases hits with ⟨ax,byy⟩ | ⟨byy,cz⟩ | ⟨ax,cz⟩
  · refine ⟨2^(u+1)*x, ?_, ?_⟩
    · rw [pow_succ]; nlinarith
    · have step : 2*h+2^(u+1)*x = 2^(v+1)*y := by
        simp only [pow_succ]; nlinarith only [h1]
      rw [step, dyadic _ hx, dyadic _ hy, ax, byy]
      exact adj1
  · refine ⟨2^(v+1)*y, ?_, ?_⟩
    · rw [pow_succ]; nlinarith
    · have step : 2*h+2^(v+1)*y = 2^(w+1)*z := by
        simp only [pow_succ]; nlinarith only [h2]
      rw [step, dyadic _ hy, dyadic _ hz, byy, cz]
      exact adj2
  · refine ⟨2^u*x, large, ?_⟩
    have step : 2*h+2^u*x = 2^w*z := by omega
    rw [step, dyadic _ hx, dyadic _ hz, ax, cz]
    exact outer

private lemma odd_half (sieve : H1) (h s B : ℕ) (hh : Odd h) :
    ∃ k : ℕ, B < k ∧ 4*s+k.divisors.card = (2*h+k).divisors.card := by
  apply triangle sieve h 0 1 0 h h (3*h) (s+3) (s+2) (2*s+3) (4*s) B
  · obtain ⟨x,hx⟩ := hh; omega
  · exact hh
  · exact hh
  · exact Odd.mul (by decide : Odd 3) hh
  all_goals simp <;> omega

/-- For every positive even shift, every positive multiple of eight occurs
as the difference of divisor counts, arbitrarily far out. -/
theorem even_shift (sieve : H1) (h s B : ℕ) (hh : 0 < h) :
    ∃ k : ℕ, B < k ∧ 8*s+k.divisors.card = (2*h+k).divisors.card := by
  rcases Nat.even_or_odd h with he | ho
  · apply triangle sieve h 0 0 0 1 (1+h) (1+2*h) 2 (2+s) (2+2*s) (8*s) B
    · exact hh
    · decide
    · obtain ⟨r,hr⟩ := he; exact ⟨r, by omega⟩
    · exact ⟨h, by omega⟩
    all_goals simp <;> omega
  · convert odd_half sieve h (2*s) B ho using 1; ring_nf

/-- A second choice of 2-adic valuations works at every exponent e+1
whenever the odd part m has a divisor count divisible by four. -/
theorem odd_part (sieve : H1) (e m B : ℕ) (hm : Odd m) (four : 4 ∣ m.divisors.card) :
    ∃ k : ℕ, B < k ∧ (2^(e+1)*m).divisors.card+k.divisors.card =
      (2^(e+1)*m+k).divisors.card := by
  obtain ⟨s,hs⟩ := four
  have hpos : 0 < m := by obtain ⟨x,hx⟩ := hm; omega
  have sp : 0 < s := by
    have hc := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hpos.ne'⟩⟩
    omega
  let h := 2^e*m
  have hp : 0 < h := Nat.mul_pos (by positivity) hpos
  have twice : 2^(e+1)*m = 2*h := by dsimp [h]; ring
  rw [dyadic _ hm, hs, twice]
  apply triangle sieve h (e+2) e (e+1) m (5*m) (3*m)
    ((e+1)*(e+2)*s) (((e+1)^2+3*(e+1)+1)*s) ((e+2)^2*s) ((e+1+1)*(4*s)) B
  · exact hp
  · exact hm
  · exact Odd.mul (by decide : Odd 5) hm
  · exact Odd.mul (by decide : Odd 3) hm
  · dsimp [h]; ring
  · dsimp [h]; ring
  · positivity
  · positivity
  · calc
      2 ≤ (e+2)^2 := by nlinarith [Nat.zero_le (e*e)]
      _ ≤ (e+2)^2*s := Nat.le_mul_of_pos_right _ sp
  all_goals ring


private lemma card_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

/-- Two simultaneous primes certify an input having even divisor count. -/
theorem prime_pair {n b r q k : ℕ} (count : n.divisors.card = 2*b)
    (hr : r.Prime) (hq : q.Prime) (hk : k.Prime) (distinct : r ≠ q)
    (gap : n+k = r^b*q) :
    1 ≤ k ∧ n.divisors.card+k.divisors.card = (n+k).divisors.card := by
  refine ⟨hk.pos, ?_⟩
  have co := (Nat.coprime_primes hr hq).mpr distinct
  have pk := card_prime_power hk 1
  have pq := card_prime_power hq 1
  simp only [pow_one] at pk pq
  rw [gap, (co.pow_left b).card_divisors_mul, card_prime_power hr, count, pk, pq]
  omega

/-- For an even square a², the three prime forms described in the module
commentary give k = s^b*p*t and n+k = (r^b*q)^2. -/
theorem square_prime_triple {a b r s p q t : ℕ}
    (count : (a^2).divisors.card+1 = 2*b)
    (hr : r.Prime) (hs : s.Prime) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (rq : r ≠ q) (sp : s ≠ p) (st : s ≠ t) (pt : p ≠ t)
    (lower : s^b*p+a = r^b*q) (upper : t = r^b*q+a) :
    1 ≤ s^b*p*t ∧ (a^2).divisors.card+(s^b*p*t).divisors.card =
      (a^2+s^b*p*t).divisors.card := by
  have eq : a^2+s^b*p*t = (r^b*q)^2 := by rw [upper, ← lower]; ring
  have lhs := ((Nat.coprime_primes hs hp).mpr sp).pow_left b
  have rhs := (((Nat.coprime_primes hs ht).mpr st).pow_left b).mul_left
    ((Nat.coprime_primes hp ht).mpr pt)
  have sq := (((Nat.coprime_primes hr hq).mpr rq).pow_left (b*2)).pow_right 2
  have kp := card_prime_power hp 1
  have kt := card_prime_power ht 1
  simp only [pow_one] at kp kt
  refine ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hs.pos _) hp.pos) ht.pos, ?_⟩
  rw [eq, mul_pow, ← pow_mul, sq.card_divisors_mul, rhs.card_divisors_mul,
    lhs.card_divisors_mul, card_prime_power hr, card_prime_power hq,
    card_prime_power hs, kp, kt]
  omega

/-- Rescale odd endpoints so that their divisor-count difference equals the divisor
count of their new gap. -/
theorem rescale_square_seed {m h s d x y : ℕ} (hm : Odd m) (hx : Odd x) (hy : Odd y)
    (gap : 4^h*m^2+x = y)
    (diff : y.divisors.card = x.divisors.card+(m^2).divisors.card+2*d)
    (adjust : (2*s+1)*d = h*(m^2).divisors.card) :
    1 ≤ 4^s*x ∧ (4^(h+s)*m^2).divisors.card+(4^s*x).divisors.card =
      (4^(h+s)*m^2+4^s*x).divisors.card := by
  have card (j z : ℕ) (hz : Odd z) :
      (4^j*z).divisors.card = (2*j+1)*z.divisors.card := by
    have four : (4:ℕ)^j = 2^(2*j) := by rw [pow_mul]; norm_num
    rw [four, dyadic _ hz]
  have positive : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have scaled : 4^(h+s)*m^2+4^s*x = 4^s*y := by rw [← gap, pow_add]; ring
  refine ⟨Nat.mul_pos (by positivity) positive, ?_⟩
  rw [scaled, card _ _ hm.pow, card _ _ hx, card _ _ hy, diff]
  nlinarith only [adjust]

/-- A bounded set of seed differences yields a finite set of multipliers covering
every odd parameter. The seed supplied for each h may vary with h. -/
theorem exponent_cover {m L : ℕ} (D : Finset ℕ) (hm : Odd m)
    (count : Odd (m^2).divisors.card) (hL : Odd L) (divs : ∀ d ∈ D, d ∣ L)
    (seed : ∀ h : ℕ, 0 < h → ∃ d ∈ D, ∃ x y : ℕ, Odd x ∧ Odd y ∧
      4^h*m^2+x = y ∧ y.divisors.card = x.divisors.card+(m^2).divisors.card+2*d)
    (t : ℕ) (ht : Odd t) :
    ∃ d ∈ D, ∃ E k : ℕ, 2*E+1 = (2*L+L/d*(m^2).divisors.card)*t ∧
      1 ≤ k ∧ (4^E*m^2).divisors.card+k.divisors.card = (4^E*m^2+k).divisors.card := by
  have oddPos {u : ℕ} (hu : Odd u) : 0 < u :=
    Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
  obtain ⟨d, hd, x, y, hx, hy, gap, diff⟩ := seed (L*t) (Nat.mul_pos (oddPos hL) (oddPos ht))
  obtain ⟨g, hg⟩ := divs d hd
  obtain ⟨hdOdd, hgOdd⟩ := Nat.odd_mul.mp (hg ▸ hL : Odd (d*g))
  have quotient : L/d = g := by rw [hg, Nat.mul_div_cancel_left _ (oddPos hdOdd)]
  obtain ⟨s, hs⟩ := (hgOdd.mul ht).mul count
  have adjust : (2*s+1)*d = L*t*(m^2).divisors.card := by rw [← hs, hg]; ring
  refine ⟨d, hd, L*t+s, 4^s*x, ?_, rescale_square_seed hm hx hy gap diff adjust⟩
  calc
    2*(L*t+s)+1 = 2*L*t+(2*s+1) := by ring
    _ = (2*L+L/d*(m^2).divisors.card)*t := by rw [← hs, quotient]; ring

/-- A prescribed square has a witness whenever the three displayed prime factors
are certified. The two fixed prime powers have independent exponents. -/
theorem factored_square_target {a b l r s p q t : ℕ}
    (count : (a^2).divisors.card+4*(l+1) = 3*(2*b+1))
    (hr : r.Prime) (hs : s.Prime) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (rq : r ≠ q) (sp : s ≠ p) (st : s ≠ t) (pt : p ≠ t)
    (lower : s^l*p+a = r^b*q) (upper : t = r^b*q+a) :
    1 ≤ s^l*p*t ∧ (a^2).divisors.card+(s^l*p*t).divisors.card =
      (a^2+s^l*p*t).divisors.card := by
  have eq : a^2+s^l*p*t = (r^b*q)^2 := by rw [upper, ← lower]; ring
  have lhs := ((Nat.coprime_primes hs hp).mpr sp).pow_left l
  have rhs := (((Nat.coprime_primes hs ht).mpr st).pow_left l).mul_left
    ((Nat.coprime_primes hp ht).mpr pt)
  have sq := (((Nat.coprime_primes hr hq).mpr rq).pow_left (b*2)).pow_right 2
  have kp := card_prime_power hp 1
  have kt := card_prime_power ht 1
  simp only [pow_one] at kp kt
  refine ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hs.pos _) hp.pos) ht.pos, ?_⟩
  rw [eq, mul_pow, ← pow_mul, sq.card_divisors_mul, rhs.card_divisors_mul,
    lhs.card_divisors_mul, card_prime_power hr, card_prime_power hq,
    card_prime_power hs, kp, kt]
  omega

/-- If p²+1 = 2q and the input has equal exponents at 2 and p and is
coprime to q, then k = p²n is an unconditional witness. For even squares,
take e even and m square, e.g. p = 3, q = 5 at any positive even e. -/
theorem matched_exponents {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 ≠ p) (hq2 : 2 ≠ q) (hpq : p ≠ q) (rel : 1+p^2 = 2*q)
    (e m : ℕ) (hm : 0 < m) (hm2 : Nat.Coprime 2 m)
    (hmp : Nat.Coprime p m) (hmq : Nat.Coprime q m) :
    let n := 2^e*p^e*m
    1 ≤ p^2*n ∧ n.divisors.card+(p^2*n).divisors.card = (n+p^2*n).divisors.card := by
  intro n
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr hp2
  have two (i j : ℕ) :
      (2^i*p^j*m).divisors.card = (i+1)*(j+1)*m.divisors.card := by
    rw [((hm2.pow_left i).mul_left (hmp.pow_left j)).card_divisors_mul,
      ((cop.pow_left i).pow_right j).card_divisors_mul,
      card_prime_power Nat.prime_two, card_prime_power hp]
  have cq : (2^(e+1)*p^e*m).Coprime q :=
    ((((Nat.coprime_primes Nat.prime_two hq).mpr hq2).pow_left _).mul_left
      (((Nat.coprime_primes hp hq).mpr hpq).pow_left e)).mul_left hmq.symm
  have one := card_prime_power hq 1
  simp only [pow_one] at one
  have wo : p^2*n = 2^e*p^(e+2)*m := by dsimp [n]; ring
  have so : n+p^2*n = 2^(e+1)*p^e*m*q := by
    calc
      _ = (1+p^2)*n := by ring
      _ = _ := by rw [rel]; dsimp [n]; ring
  constructor
  · dsimp [n]
    exact Nat.mul_pos (pow_pos hp.pos 2) (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp.pos e)) hm)
  rw [so, wo, cq.card_divisors_mul, one]
  dsimp only [n]
  rw [two, two, two]
  ring

private lemma odd_low {r s t a b c : ℕ} (ha : Odd a)
    (sum : 2^r*a+2^s*b = 2^t*c) (hrs : r < s) : t ≤ r := by
  by_contra! h
  have d1 : 2^(r+1) ∣ 2^s*b := dvd_mul_of_dvd_left (pow_dvd_pow 2 hrs) b
  have d2 : 2^(r+1) ∣ 2^r*a+2^s*b := sum ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 h) c
  have dv := (Nat.dvd_add_iff_left d1).mpr d2
  rw [pow_succ] at dv
  exact ha.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) dv)

/-- Multiplying both members of any positive solution by the same
nontrivial power of two always destroys the divisor-count equality. -/
theorem doubling_obstruction {n k d : ℕ} (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (witness : n.divisors.card+k.divisors.card = (n+k).divisors.card) :
    (2^d*n).divisors.card+(2^d*k).divisors.card ≠ (2^d*n+2^d*k).divisors.card := by
  intro scaled
  rw [← mul_add] at scaled
  obtain ⟨r,a,ha,hn'⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨s,b,hb,hk'⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  obtain ⟨t,c,hc,hc'⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+k ≠ 0)
  have sum : 2^r*a+2^s*b = 2^t*c := by simpa only [hn',hk'] using hc'
  rw [hc', hn', hk', dyadic _ ha, dyadic _ hb, dyadic _ hc] at witness
  rw [hc', hn', hk', ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, ← pow_add, dyadic _ ha, dyadic _ hb, dyadic _ hc] at scaled
  have coeff : a.divisors.card+b.divisors.card = c.divisors.card := by
    apply Nat.eq_of_mul_eq_mul_left hd (m := a.divisors.card+b.divisors.card) (k := c.divisors.card)
    nlinarith only [scaled,witness]
  have tie : r*a.divisors.card+s*b.divisors.card = t*a.divisors.card+t*b.divisors.card := by
    rw [← coeff] at witness
    nlinarith only [witness]
  have pos {z : ℕ} (hz : Odd z) : 0 < z.divisors.card := by
    obtain ⟨i,hi⟩ := hz
    exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd z, by omega⟩⟩
  rcases lt_trichotomy r s with h | h | h
  · have tl := odd_low ha sum h
    have first := Nat.mul_le_mul_right a.divisors.card tl
    have second := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt tl h) (pos hb)
    omega
  · subst s
    rw [← Nat.mul_add, ← Nat.mul_add] at tie
    have rt := Nat.eq_of_mul_eq_mul_right (Nat.add_pos_left (pos ha) _) tie
    subst t
    rw [← mul_add] at sum
    have eq := Nat.eq_of_mul_eq_mul_left (by positivity) sum
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨l,hl⟩ := hc
    omega
  · have tl := odd_low hb (by simpa only [Nat.add_comm (2^s*b)] using sum) h
    have first := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt tl h) (pos ha)
    have second := Nat.mul_le_mul_right b.divisors.card tl
    omega

/-- A necessary congruence for k = (2^e u)² when u is odd. -/
theorem odd_square_multiplier {e u : ℕ} (hu : Odd u)
    (witness : (2^(2*e)).divisors.card + (2^(2*e)*u^2).divisors.card =
      (2^(2*e)+2^(2*e)*u^2).divisors.card) :
    2*e+2 ∣ 1+(u^2).divisors.card := by
  obtain ⟨l,hl⟩ := hu
  let v := 2*(l^2+l)+1
  have hv : Odd v := ⟨l^2+l, rfl⟩
  have eq : 2^(2*e)+2^(2*e)*u^2 = 2^(2*e+1)*v := by
    rw [hl, pow_succ]; dsimp [v]; ring
  have hodd : Odd u := ⟨l,hl⟩
  rw [eq, dyadic _ hv, dyadic _ (hodd.pow), card_prime_power Nat.prime_two] at witness
  have co : (2*e+2).Coprime (2*e+1) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  apply co.dvd_of_dvd_mul_left
  exact ⟨v.divisors.card, by nlinarith only [witness]⟩

/-- No prime p supplies k = p²n at any n = 4^e with e ≥ 2. -/
theorem prime_square_obstruction {e p : ℕ} (he : 2 ≤ e) (hp : p.Prime) :
    (2^(2*e)).divisors.card+(2^(2*e)*p^2).divisors.card ≠
      (2^(2*e)+2^(2*e)*p^2).divisors.card := by
  intro w
  rcases hp.eq_two_or_odd with rfl | ho
  · have sk : 2^(2*e)*2^2 = 2^(2*e+2) := (pow_add _ _ _).symm
    have sum : 2^(2*e)+2^(2*e)*2^2 = 2^(2*e)*5 := by ring
    rw [sum,sk,dyadic _ (by decide : Odd 5),card_prime_power Nat.prime_two,
      card_prime_power Nat.prime_two] at w
    have hf : (5 : ℕ).divisors.card = 2 := by decide
    rw [hf] at w
    omega
  · have d := odd_square_multiplier (Nat.odd_iff.mpr ho) w
    rw [card_prime_power hp] at d
    have := Nat.le_of_dvd (by decide) d
    omega


private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma checked_lucas (n : ℕ) (g : ZMod n) (L : List ℕ)
    (fact : n-1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : g^(n-1) = 1) (rest : ∀ q ∈ L, g^((n-1)/q) ≠ 1) : n.Prime := by
  apply lucas_primality n g one
  intro q hq dv
  exact rest q (prime_mem_product hq L pr (fact ▸ dv))

private lemma cert2 : Nat.Prime 2 := by norm_num1

private lemma cert11 : Nat.Prime 11 := by norm_num1

private lemma cert109 : Nat.Prime 109 := by norm_num1

private lemma cert3557 : Nat.Prime 3557 := by norm_num1

private lemma cert17059373 : Nat.Prime 17059373 := by
  apply checked_lucas 17059373 2 [2, 2, 11, 109, 3557]
  · decide +kernel
  · simp [cert2, cert11, cert109, cert3557]
  · change (2 : ZMod 17059373)^17059372 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert53 : Nat.Prime 53 := by norm_num1

private lemma cert2521 : Nat.Prime 2521 := by norm_num1

private lemma cert5 : Nat.Prime 5 := by norm_num1

private lemma cert4591 : Nat.Prime 4591 := by norm_num1

private lemma cert3 : Nat.Prime 3 := by norm_num1

private lemma cert131 : Nat.Prime 131 := by norm_num1

private lemma cert25153 : Nat.Prime 25153 := by
  apply checked_lucas 25153 10 [2, 2, 2, 2, 2, 2, 3, 131]
  · decide +kernel
  · simp [cert2, cert3, cert131]
  · change (10 : ZMod 25153)^25152 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert100613 : Nat.Prime 100613 := by
  apply checked_lucas 100613 2 [2, 2, 25153]
  · decide +kernel
  · simp [cert2, cert25153]
  · change (2 : ZMod 100613)^100612 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert29 : Nat.Prime 29 := by norm_num1

private lemma cert17 : Nat.Prime 17 := by norm_num1

private lemma cert821 : Nat.Prime 821 := by norm_num1

private lemma cert139571 : Nat.Prime 139571 := by
  apply checked_lucas 139571 2 [2, 5, 17, 821]
  · decide +kernel
  · simp [cert2, cert5, cert17, cert821]
  · change (2 : ZMod 139571)^139570 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert7 : Nat.Prime 7 := by norm_num1

private lemma cert15391 : Nat.Prime 15391 := by norm_num1

private lemma cert646423 : Nat.Prime 646423 := by
  apply checked_lucas 646423 3 [2, 3, 7, 15391]
  · decide +kernel
  · simp [cert2, cert3, cert7, cert15391]
  · change (3 : ZMod 646423)^646422 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert77570761 : Nat.Prime 77570761 := by
  apply checked_lucas 77570761 13 [2, 2, 2, 3, 5, 646423]
  · decide +kernel
  · simp [cert2, cert3, cert5, cert646423]
  · change (13 : ZMod 77570761)^77570760 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert1255888927289597 : Nat.Prime 1255888927289597 := by
  apply checked_lucas 1255888927289597 2 [2, 2, 29, 139571, 77570761]
  · decide +kernel
  · simp [cert2, cert29, cert139571, cert77570761]
  · change (2 : ZMod 1255888927289597)^1255888927289596 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert23 : Nat.Prime 23 := by norm_num1

private lemma cert47 : Nat.Prime 47 := by norm_num1

private lemma cert491 : Nat.Prime 491 := by norm_num1

private lemma cert9553879 : Nat.Prime 9553879 := by
  apply checked_lucas 9553879 3 [2, 3, 3, 23, 47, 491]
  · decide +kernel
  · simp [cert2, cert3, cert23, cert47, cert491]
  · change (3 : ZMod 9553879)^9553878 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert8598491101 : Nat.Prime 8598491101 := by
  apply checked_lucas 8598491101 6 [2, 2, 3, 3, 5, 5, 9553879]
  · decide +kernel
  · simp [cert2, cert3, cert5, cert9553879]
  · change (6 : ZMod 8598491101)^8598491100 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert31 : Nat.Prime 31 := by norm_num1

private lemma cert1993 : Nat.Prime 1993 := by norm_num1

private lemma cert1219717 : Nat.Prime 1219717 := by
  apply checked_lucas 1219717 2 [2, 2, 3, 3, 17, 1993]
  · decide +kernel
  · simp [cert2, cert3, cert17, cert1993]
  · change (2 : ZMod 1219717)^1219716 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert4878869 : Nat.Prime 4878869 := by
  apply checked_lucas 4878869 2 [2, 2, 1219717]
  · decide +kernel
  · simp [cert2, cert1219717]
  · change (2 : ZMod 4878869)^4878868 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert987326961793 : Nat.Prime 987326961793 := by
  apply checked_lucas 987326961793 10 [2, 2, 2, 2, 2, 2, 2, 3, 17, 31, 4878869]
  · decide +kernel
  · simp [cert2, cert3, cert17, cert31, cert4878869]
  · change (10 : ZMod 987326961793)^987326961792 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert848952209475447750409301 : Nat.Prime 848952209475447750409301 := by
  apply checked_lucas 848952209475447750409301 2 [2, 2, 5, 5, 8598491101, 987326961793]
  · decide +kernel
  · simp [cert2, cert5, cert8598491101, cert987326961793]
  · change (2 : ZMod 848952209475447750409301)^848952209475447750409300 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert9849764828611601070290795849553941696063435165021 : Nat.Prime 9849764828611601070290795849553941696063435165021 := by
  apply checked_lucas 9849764828611601070290795849553941696063435165021 2 [2, 2, 5, 4591, 100613, 1255888927289597, 848952209475447750409301]
  · decide +kernel
  · simp [cert2, cert5, cert4591, cert100613, cert1255888927289597, cert848952209475447750409301]
  · change (2 : ZMod 9849764828611601070290795849553941696063435165021)^9849764828611601070290795849553941696063435165020 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert13 : Nat.Prime 13 := by norm_num1

/-- Read the divisor count from a checked list of coprime prime powers. -/
private lemma card_of_factors (L : List (ℕ × ℕ))
    (primes : ∀ x ∈ L, x.1.Prime)
    (cop : L.Pairwise (fun x y => Nat.Coprime x.1 y.1)) :
    ((L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod).divisors.card =
      (L.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hp := primes a (by simp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp cop
    have hcop : Nat.Coprime (a.1 ^ a.2) (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      exact (head b hb).pow_left _ |>.pow_right _
    simp only [List.map_cons, List.prod_cons]
    rw [hcop.card_divisors_mul, card_prime_power hp, ih (fun b hb => primes b (by simp [hb])) tail]

private lemma square_witness_card : (23572798779403449 : ℕ).divisors.card = 15 := by
  let factors : List (ℕ × ℕ) := [(3, 4), (17059373, 2)]
  have value : (factors.map (fun x => x.1^x.2)).prod = 23572798779403449 := by decide +kernel
  have count : (factors.map (fun x => x.2+1)).prod = 15 := by decide +kernel
  rw [← value, ← count]
  exact card_of_factors factors (by simp [factors, cert3, cert17059373]) (by decide +kernel)

private lemma square_sum_card : (4^100+23572798779403449 : ℕ).divisors.card = 216 := by
  let factors : List (ℕ × ℕ) := [(5, 2), (13, 2), (17, 2), (53, 1), (2521, 1), (9849764828611601070290795849553941696063435165021, 1)]
  have value : (factors.map (fun x => x.1^x.2)).prod = 4^100+23572798779403449 := by decide +kernel
  have count : (factors.map (fun x => x.2+1)).prod = 216 := by decide +kernel
  rw [← value, ← count]
  exact card_of_factors factors (by simp [factors, cert5, cert13, cert17, cert53, cert2521, cert9849764828611601070290795849553941696063435165021]) (by decide +kernel)

/-- The square of 153534357 supplies a witness even though all prime-square
multipliers of this input fail. -/
theorem four_pow_hundred :
    (4^100 : ℕ).divisors.card + (23572798779403449 : ℕ).divisors.card =
      (4^100+23572798779403449 : ℕ).divisors.card := by
  rw [square_sum_card, square_witness_card, show (4^100 : ℕ) = 2^200 by decide +kernel,
    card_prime_power cert2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085044.main := by
  intro sieve residual n hn
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  cases e with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨m, by obtain ⟨x,hx⟩ := hm; omega, ?_⟩
    have h := dyadic 1 hm
    simp only [pow_one] at h
    rw [show m+m=2*m by omega, h]; omega
  | succ e =>
    by_cases four : 4 ∣ m.divisors.card
    · exact odd_part sieve e m 0 hm four
    let h := 2^e*m
    have twice : 2^(e+1)*m = 2*h := by dsimp [h]; ring
    have hpos : 0 < h := by omega
    by_cases eight : 8 ∣ (2^(e+1)*m).divisors.card
    · obtain ⟨s,hs⟩ := eight
      rw [hs, twice]
      exact even_shift sieve h s 0 hpos
    by_cases last : e+1=1 ∧ 4 ∣ (2^(e+1)*m).divisors.card
    · obtain ⟨he,s,hs⟩ := last
      have : e = 0 := by omega
      subst e
      rw [hs]
      exact odd_half sieve m s 0 hm
    by_cases matched : ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
        1+p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^(e+1)*u
    · obtain ⟨p,q,u,hp,hq,hp2,hq2,hpq,rel,hu,co,rfl⟩ := matched
      obtain ⟨cp,cq⟩ := Nat.coprime_mul_iff_left.mp co
      obtain ⟨c2,cpp⟩ := Nat.coprime_mul_iff_left.mp cp
      refine ⟨p^2*(2^(e+1)*(p^(e+1)*u)), ?_⟩
      simpa only [← Nat.mul_assoc] using
        matched_exponents hp hq hp2 hq2 hpq rel (e+1) u hu c2 cpp cq
    exact residual _ m (by omega) hm four eight (by tauto) matched

end OMA.R_oeis_a085044_R3

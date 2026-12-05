import Mathlib

/-!
# A version of weak approximation with S-integers

Source: https://mathoverflow.net/questions/327176
Credit: @pankajarm

What is stated: the question takes a finite field k, a finite extension K of k(t), a finite set
S of places of K, the ring O_{K,S} of S-integers (elements of K with v(x) >= 0 for all places v
outside S) and asks whether the embedding of m_S = prod_{v in S} m_v into K_S / O_{K,S} is
surjective; in the asker's own restatement: given alpha = (alpha_v)_{v in S} in K_S, does there
exist beta in O_{K,S} with alpha_v - beta in m_v for all v in S? `main` records that the answer
is no in general, by a concrete instance: K = k(t) itself, S = {0, infinity} (the place of the
prime (t) and the place at infinity), alpha_0 = 0 and alpha_infinity = 1. For every finite field
k there is no beta in k(t) such that (1) beta is integral at every finite place other than (t),
that is, beta is an S-integer, (2) 0 - beta lies in the maximal ideal at the place (t), and
(3) 1 - beta lies in the maximal ideal at infinity.
Reading choices: K = k(t) is `RatFunc k`. The places of k(t) are the height one primes of k[t]
(`IsDedekindDomain.HeightOneSpectrum (Polynomial k)`, with `Polynomial.idealX k` the prime (t))
together with the place at infinity (`RatFunc.inftyValuation k`). Valuations are Mathlib's
multiplicative ones with values in `ℤᵐ⁰`, so v(x) >= 0 in the additive convention of the question
reads `valuation x ≤ 1`, and membership in the maximal ideal m_v reads `valuation x < 1`. The
components alpha_0 = 0 and alpha_infinity = 1 lie in K, so the conditions alpha_v - beta in m_v
are conditions on the valuations of elements of K and the completions K_v need not be mentioned.
The hypothesis `DecidableEq (RatFunc k)` is only there because Mathlib's `RatFunc.inftyValuation`
asks for it; it carries no mathematical content.
Asks left out: the general case (arbitrary K and S) is not classified; only the negative answer
by this instance is recorded. The text of the question available to us is cut off after the
restatement.
How it is settled: refuted by the instance above, in the proof file: (1) and (2) make beta a
polynomial divisible by t, (3) forces the polynomial 1 - beta to be 0, so beta = 1, which is
not divisible by t.
-/

namespace OMA.S_mo_327176

theorem main :
    ∀ (k : Type) [Field k] [Finite k] [DecidableEq (RatFunc k)],
      ¬ ∃ β : RatFunc k,
        (∀ v : IsDedekindDomain.HeightOneSpectrum (Polynomial k),
            v ≠ Polynomial.idealX k → v.valuation (RatFunc k) β ≤ 1) ∧
        (Polynomial.idealX k).valuation (RatFunc k) (0 - β) < 1 ∧
        RatFunc.inftyValuation k (1 - β) < 1 := by sorry

end OMA.S_mo_327176

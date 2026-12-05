import Mathlib

/-!
# In characteristic p, d(b + a^p) = db

Title of the post: 'differentials of truncated Witt vectors'.

The posing sentences, quoted from the post (TeX as posted):

'There's a description of the $p$-torsion of the Brauer group of a field $F$ of characteristic $p>0$ in
terms of differential forms. Certain things are made easy this way. For instance,
$d(b+a^p)=d(b)+d(a^p)=d(b)+pd(a^{p-1})=db+0=db$.'

Reading choices.
* F is any field of characteristic p, p prime, and d is the universal derivation F → Ω¹_F into the
  absolute Kähler differentials, the differentials over ℤ (the same module as over the prime field).
* The chain is read for its two ends: d(b + a^p) = db for all a and b in F. Its middle step is read as
  the Leibniz rule d(a^p) = p·a^(p-1)·da, which is 0 because p = 0 in F; the expression p·d(a^(p-1)) as
  printed is not formalized on its own.
* The questions about Witt vectors of length m (d(b,0,…,0), and the sum (b,0,…,0) + (a^(p^m),0,…,0)) are
  not formalized.

Formalized here: the post's example d(b + a^p) = d(b).

Source: https://mathoverflow.net/questions/499996
-/

namespace OMA.S_mo_499996

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (a b : F),
    KaehlerDifferential.D ℤ F (b + a ^ p) = KaehlerDifferential.D ℤ F b := by
  sorry

end OMA.S_mo_499996

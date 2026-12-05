import Mathlib

/-!
# Fibres of a nonzero linear functional on a finite field extension

Source: https://arxiv.org/abs/2512.24689, Lemma 2.8 (B. Csajbók, M. R. Kepes, E. M. Robin,
B. Sógor, S. Wang and E. Williams, "Small 3-fold blocking sets in PG(2,p^n)")

Let f be a nonzero F_q-linear functional from F_{q^h} to F_q. Then for every k in F_q the
equation f(x) = k has exactly q^(h-1) solutions x in F_{q^h}.

Modelling notes. The pair F_q ⊆ F_{q^h} is modelled as an arbitrary extension K / F of finite
fields, so that q is the cardinality of F and h is the degree `Module.finrank F K` of the
extension; every extension of finite fields has this form. The functional is an `F`-linear map
`K →ₗ[F] F`. This is the paper's auxiliary Lemma 2.8, used for the trace construction of blocking
sets; it is not the open question on small 3-fold blocking sets discussed in the paper.
-/

namespace OMA.S_arxiv_2512_24689

theorem main : ∀ (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (f : K →ₗ[F] F), f ≠ 0 → ∀ k : F,
    Nat.card {x : K | f x = k} = Fintype.card F ^ (Module.finrank F K - 1) := by
  sorry

end OMA.S_arxiv_2512_24689

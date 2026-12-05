import Mathlib

/-!
# Order relations in a left-ordered involutory quandle

Source: https://arxiv.org/abs/2310.05735, Lemmas 3.2, 3.3 and 3.4 (Hamid Abchir and Mohammed
Sabak, "On left-orderability of involutory quandles of links")

An involutory quandle is a set `Q` with a binary operation `*` such that `x * x = x`,
`(x * y) * y = x` and `(x * y) * z = (x * z) * (y * z)`. A left-order on `Q` is a strict linear
order such that `x < y` implies `z * x < z * y` for all `z`. Fix a left-order and let `◇` be one
of the three symbols `=`, `<`, `>`.

* Lemma 3.2: for all `x, y` the following are equivalent: (i) `z * x ◇ z * y` for some `z`;
  (ii) `x ◇ y`; (iii) `z * x ◇ z * y` for every `z`; (iv) `y * x ◇ x`.
* Lemma 3.3: `x ◇ y` if and only if `y^((xy)^i) ◇ x^((xy)^(i+1))` for every `i ≥ 0`, where
  `z^(xy) = (z * x) * y` and `z^((xy)^i)` is the result of applying `z ↦ z^(xy)` to `z`
  exactly `i` times.
* Lemma 3.4: every sequence with `x_(i+2) = x_i * x_(i+1)` is monotonic, i.e. there is one symbol
  `◇` among `=`, `<`, `>` with `x_i ◇ x_(i+1)` for all `i`.

Modelling notes. The paper writes `z^x` for `z * x`, so its operation is `op z x` below, and
the paper's exponent word `(xy)^i` acts by the `i`-fold iterate of `z ↦ op (op z x) y`. For an
involutory quandle the right-invertibility axiom is equivalent to `(x * y) * y = x`, which is the
form used here. The strict linear order is the `<` of a `LinearOrder` instance. The symbol `◇` is
a relation `R` equal to one of `=`, `<`, `>`. The statement is the conjunction of the three
lemmas for an arbitrary left-order. These are proved lemmas of the paper; its conjecture on
quasi-alternating links is not what is stated here.
-/

namespace OMA.S_arxiv_2310_05735

/-- `op` makes `Q` an involutory quandle and the order of `Q` is a left-order on it: idempotency,
the involutory form of right-invertibility, right self-distributivity, and invariance of `<`
under left multiplication. -/
structure IsLeftOrderedInvolutoryQuandle {Q : Type*} [LinearOrder Q] (op : Q → Q → Q) :
    Prop where
  idem : ∀ x, op x x = x
  invol : ∀ x y, op (op x y) y = x
  distrib : ∀ x y z, op (op x y) z = op (op x z) (op y z)
  left_order : ∀ x y z, x < y → op z x < op z y

/-- `R` is one of the three symbols `=`, `<`, `>`. -/
def IsSymbol {Q : Type*} [LinearOrder Q] (R : Q → Q → Prop) : Prop :=
  R = (fun a b => a = b) ∨ R = (fun a b => a < b) ∨ R = (fun a b => b < a)

/-- Lemmas 3.2, 3.3 and 3.4 for an arbitrary left-order on an involutory quandle. -/
theorem main : ∀ (Q : Type*) [LinearOrder Q] (op : Q → Q → Q),
    IsLeftOrderedInvolutoryQuandle op →
    (∀ R : Q → Q → Prop, IsSymbol R → ∀ x y : Q,
      [∃ z, R (op z x) (op z y), R x y, ∀ z, R (op z x) (op z y), R (op y x) x].TFAE ∧
      (R x y ↔ ∀ i : ℕ,
        R ((fun z => op (op z x) y)^[i] y) ((fun z => op (op z x) y)^[i + 1] x))) ∧
    (∀ s : ℕ → Q, (∀ i, s (i + 2) = op (s i) (s (i + 1))) →
      ∃ R : Q → Q → Prop, IsSymbol R ∧ ∀ i, R (s i) (s (i + 1))) := by
  sorry

end OMA.S_arxiv_2310_05735

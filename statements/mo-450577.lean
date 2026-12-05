import Mathlib
/-! # Homological algebra generalization of covering map
Source: https://mathoverflow.net/questions/450577

Twisted double covers over F₂. Write a nonnegatively graded complex as modules C n with adjacent differentials d n. The two sheets are interchanged by swap and their projection is addition. A degree -1 twist t on the base specifies transport between sheets. -/
namespace OMA.S_mo_450577
abbrev K := ZMod 2
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
def liftD (d t : M →ₗ[K] N) : M × M →ₗ[K] N × N :=
  let p := LinearMap.fst K M M
  let q := LinearMap.snd K M M
  let c := t.comp (p + q)
  ((d.comp p) + c).prod ((d.comp q) + c)

theorem main : ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (d : ∀ n, C (n+1) →ₗ[K] C n) (hd : ∀ n x, d n (d (n+1) x) = 0)
    (t : ∀ n, C (n+1) →ₗ[K] C n),
    ((∀ n x, liftD (d n) (t n) (liftD (d (n+1)) (t (n+1)) x) = 0) ↔
      ∀ n x, d n (t (n+1) x) + t n (d (n+1) x) = 0) ∧
    (∀ n x, (liftD (d n) (t n) x).1 + (liftD (d n) (t n) x).2 = d n (x.1 + x.2)) ∧
    (∀ n x, liftD (d n) (t n) x.swap = (liftD (d n) (t n) x).swap) ∧
    (∀ n (D : C (n+1) × C (n+1) →ₗ[K] C n × C n),
      (∀ x, (D x).1 + (D x).2 = d n (x.1 + x.2)) →
      (∀ x, D x.swap = (D x).swap) → ∃! u, D = liftD (d n) u) := by sorry
end OMA.S_mo_450577

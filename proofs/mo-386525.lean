import OMAStatements.S_mo_386525

/-!
# An exact product formula for multinomial coefficients (MO 386525)

For `f` a weak composition of `n` into `k + 2` parts, `multinomial f * ∏ i, (f i)! = n!`. Taking the
product over all `(n + k + 1).choose n` weak compositions gives
`multinomialProduct * ∏_f ∏_i (f i)! = n! ^ ((n + k + 1).choose n)`. By symmetry under transpositions
every coordinate contributes the same factor, and grouping by the value `a = f 0` (the fibre has
`(n - a + k).choose (n - a)` elements, via `Fin.cons`/`Fin.tail`) gives
`∏_f ∏_i (f i)! = (∏_{a ≤ n} a! ^ ((n - a + k).choose (n - a))) ^ (k + 2)`. Cardinalities come from
the stars-and-bars bijection `map_sym_eq_piAntidiag`.
-/

namespace OMA.MO386525Proof

open Finset OMA.S_mo_386525

lemma mem_wc {n k : ℕ} {f : Fin k → ℕ} : f ∈ weakCompositions n k ↔ ∑ i, f i = n := by
  simp [weakCompositions, mem_piAntidiag]

lemma card_wc (n m : ℕ) : (weakCompositions n (m + 1)).card = (n + m).choose n := by
  rw [weakCompositions, ← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ,
    Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]
  congr 1
  omega

lemma fiber_card (n k a : ℕ) (ha : a ≤ n) :
    ((weakCompositions n (k + 2)).filter (fun f => f 0 = a)).card = (n - a + k).choose (n - a) := by
  rw [← card_wc (n - a) k]
  refine Finset.card_nbij' (fun f => Fin.tail f) (fun g => Fin.cons a g) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_coe, mem_filter, mem_wc] at hf ⊢
    rw [Fin.sum_univ_succ] at hf
    simp only [Fin.tail]
    omega
  · intro g hg
    simp only [mem_coe, mem_filter, mem_wc] at hg ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, and_true]
    omega
  · intro f hf
    simp only [mem_coe, mem_filter] at hf
    simp only
    rw [← hf.2]
    exact Fin.cons_self_tail f
  · intro g _
    exact Fin.tail_cons _ _

lemma prod_sym (n k : ℕ) (i j : Fin k) :
    ∏ f ∈ weakCompositions n k, (f i).factorial = ∏ f ∈ weakCompositions n k, (f j).factorial := by
  refine Finset.prod_nbij' (fun f => f ∘ Equiv.swap i j) (fun f => f ∘ Equiv.swap i j)
    ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_wc] at hf ⊢
    rw [← hf]
    exact Equiv.sum_comp (Equiv.swap i j) f
  · intro f hf
    simp only [mem_wc] at hf ⊢
    rw [← hf]
    exact Equiv.sum_comp (Equiv.swap i j) f
  · intro f _
    funext x
    simp
  · intro f _
    funext x
    simp
  · intro f _
    simp

lemma prod_first (n k : ℕ) :
    ∏ f ∈ weakCompositions n (k + 2), (f 0).factorial =
      ∏ a ∈ range (n + 1), a.factorial ^ ((n - a + k).choose (n - a)) := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := weakCompositions n (k + 2)) (t := range (n + 1))
    (g := fun f => f 0)]
  · refine Finset.prod_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [Finset.prod_congr rfl (g := fun _ => a.factorial) (fun f hf => by
      rw [(Finset.mem_filter.mp hf).2]), Finset.prod_const, fiber_card n k a (by omega)]
  · intro f hf
    rw [mem_wc] at hf
    rw [Finset.mem_range]
    have : f 0 ≤ ∑ i, f i := Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (mem_univ 0)
    omega

theorem main_proof : type_of% @OMA.S_mo_386525.main := by
  intro n
  refine ⟨?_, ?_, fun k => ?_⟩
  · refine Finset.prod_eq_one fun f _ => ?_
    simp [Nat.multinomial]
  · refine Finset.prod_eq_one fun f _ => ?_
    simp only [Nat.multinomial, Fin.sum_univ_one, Fin.prod_univ_one]
    exact Nat.div_self (Nat.factorial_pos _)
  · set D := ∏ a ∈ range (n + 1), a.factorial ^ ((n - a + k).choose (n - a)) with hD
    have hDpos : 0 < D ^ (k + 2) := by
      apply pow_pos
      exact Finset.prod_pos fun a _ => pow_pos (Nat.factorial_pos a) _
    have hden : ∏ f ∈ weakCompositions n (k + 2), ∏ i, (f i).factorial = D ^ (k + 2) := by
      rw [Finset.prod_comm]
      rw [Finset.prod_congr rfl (g := fun _ => ∏ f ∈ weakCompositions n (k + 2), (f 0).factorial)
        (fun i _ => prod_sym n (k + 2) i 0), Finset.prod_const, card_univ, Fintype.card_fin,
        prod_first]
    have hkey : multinomialProduct n (k + 2) * D ^ (k + 2) =
        n.factorial ^ ((n + k + 1).choose n) := by
      rw [← hden, multinomialProduct, mul_comm, ← Finset.prod_mul_distrib]
      rw [Finset.prod_congr rfl (g := fun _ => n.factorial) (fun f hf => by
        rw [Nat.multinomial_spec, mem_wc.mp hf]), Finset.prod_const, card_wc n (k + 1),
        show n + (k + 1) = n + k + 1 by omega]
    rw [← hkey, Nat.mul_div_cancel _ hDpos]

end OMA.MO386525Proof

theorem OMA.solution : type_of% @OMA.S_mo_386525.main :=
  OMA.MO386525Proof.main_proof

import OMAStatements.S_opg_linear_size_circuits_for_stable_0_1_2_sorting
import Mathlib

/-!
Reduction opg-linear-size-circuits-for-stable-0-1-2-sorting.R1: stable
0,1 < 2 sorting, split into a specification lemma, finite base cases, and
the asymptotic linear-size construction.
Credit: muse-code (model muse-wonder-full-1.0)

H1 is the specification of the recursively defined f as a stable
partition: the symbols different from 2, in order, followed by the 2s, in
order. It is a routine induction on the input list (the cons case with
head 2 uses that every entry of the second filter is 2).
H2 is the finite base range n <= 6: explicit circuits exist there with
some constant, with no asymptotic content. Finite exhaustive checks over
all 3^n inputs for n <= 6 are oracle data only and prove nothing for
larger n; the step itself still needs explicit Lean circuits.
H3 is the open core: a linear-size circuit family computing the stable
partition, in filter form, for every n > 6. A one-symbol extension of a
circuit for n must insert a new non-2 symbol at a position depending on
the number of 2s, which costs O(n) extra gates in every known scheme and
gives an O(n^2) total; divide-and-conquer merging gives O(n log n). No
O(1)-amortised extension is known, and that gap is exactly H3.
-/

namespace OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting (f enc Circuit)

def H1 : Prop :=
  ∀ x : List (Fin 3),
    f x = x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))

def H2 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, n ≤ 6 → ∃ C : Circuit, C.gates.length ≤ c * n + c ∧
    ∀ x : List (Fin 3), x.length = n →
      C.eval (enc x) =
        enc (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2)))

def H3 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 6 < n → ∃ C : Circuit, C.gates.length ≤ c * n + c ∧
    ∀ x : List (Fin 3), x.length = n →
      C.eval (enc x) =
        enc (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2)))

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting.main := by
  intro h1 h2 h3
  obtain ⟨c2, hc2⟩ := h2
  obtain ⟨c3, hc3⟩ := h3
  refine ⟨c2 + c3, ?_⟩
  intro n
  have e : (c2 + c3) * n + (c2 + c3) = (c2 * n + c2) + (c3 * n + c3) := by ring
  by_cases hn : n ≤ 6
  · obtain ⟨C, hsize, hcorr⟩ := hc2 n hn
    refine ⟨C, ?_, ?_⟩
    · rw [e]
      omega
    · intro x hx
      rw [h1 x]
      exact hcorr x hx
  · have hn6 : 6 < n := by omega
    obtain ⟨C, hsize, hcorr⟩ := hc3 n hn6
    refine ⟨C, ?_, ?_⟩
    · rw [e]
      omega
    · intro x hx
      rw [h1 x]
      exact hcorr x hx

end OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1

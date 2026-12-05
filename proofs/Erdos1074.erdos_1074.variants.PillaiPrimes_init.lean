import FormalConjectures.ErdosProblems.«1074»

/-!
Proof shortening contribution: @varjain11.
Derived from the accepted certificate proof and the compact predicate
equivalence in PR 129640; the original solve credit remains in project history.
The finite certificate is transported directly into the set equality.
-/

open Nat Erdos1074

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.PillaiPrimes_init := by
  let P := fun n : ℕ => n.Prime ∧ ∃ m < n, 1 ≤ m ∧ ¬ n % m = 1 % m ∧ n ∣ m ! + 1
  have e : PillaiPrimes = P := Set.ext fun _ => ⟨fun ⟨hp, m, h⟩ => ⟨hp, m,
    not_le.mp fun q => hp.not_dvd_one ((Nat.dvd_add_right (hp.dvd_factorial.2 q)).1 h.2.2),
    h⟩, fun ⟨hp, m, _, h⟩ => ⟨hp, m, h⟩⟩
  let v : Fin 6 → ℕ := ![23, 29, 59, 61, 67, 71]
  have c : ∀ i : Fin 6, P (v i) ∧ count P (v i) = i := by decide
  rw [e, show Set.Icc 0 5 = {0,1,2,3,4,5} by ext; simp; omega]
  simp only [Set.image_insert_eq, Set.image_singleton]
  exact congrArg (fun f : Fin 6 → ℕ => ({f 0,f 1,f 2,f 3,f 4,f 5} : Set ℕ))
    (funext fun i => (c i).2 ▸ nth_count (c i).1)

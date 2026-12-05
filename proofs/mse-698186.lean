import OMAStatements.S_mse_698186
import Mathlib.NumberTheory.LSeries.PrimesInAP

private lemma pm (f : ℕ → ℤ) : ∀ l : List ℕ, (∀ p ∈ l, f p % 4 = (p : ℤ) % 4) → (l.map f).prod % 4 = (l.prod : ℤ) % 4
  | [], _ => rfl
  | p :: ps, h => by simp only [List.map_cons, List.prod_cons]; rw [Int.mul_emod, h p (by simp), pm f ps fun q hq => h q (by simp [hq]), ← Int.mul_emod]; simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_698186.main) := fun h => by
  let S : Set ℕ := {p | p.Prime ∧ p % 4 = 3}
  have ⟨n, _, hn⟩ := (h S (fun _ hp => hp.1) (by simpa [S, Nat.ModEq] using Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)) 4).nonempty
  let m := n + (3 - n % 4)
  have h1 : OMA.S_mse_698186.generated S m = 1 := hn (3 - n % 4) (by omega)
  have hmod : OMA.S_mse_698186.generated S m % 4 = (m.primeFactorsList.prod : ℤ) % 4 := pm _ _ fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have := hpp.eq_two_or_odd.resolve_left fun e => by rw [e] at hd; omega
    split_ifs with hS
    · have := hS.2; omega
    · have : p % 4 ≠ 3 := fun h3 => hS ⟨hpp, h3⟩; omega
  rw [h1, Nat.prod_primeFactorsList (by omega)] at hmod; omega

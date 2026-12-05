import OMAStatements.S_oeis_a269686

namespace A269686P
open OMA.S_oeis_a269686 Finset

def F n c r :=
  ∑ g : Fin n → Fin 5, if (repeats (c :: List.ofFn g)).head? = r ∧ Valid (c :: List.ofFn g) then 1 else 0

def T (c b : Fin 5) r' r :=
  if (c = b → ∀ y ∈ r', ¬ Adjacent c y) ∧ (if c = b then some c else r') = r then 1 else 0

theorem A (n c r) : F (n + 1) c r = ∑ b, ∑ r', T c b r' r * F n b r' := by
  rw [F, ← (Fin.consEquiv fun _ => Fin 5).sum_comp, Fintype.sum_prod_type]
  simp only [F, mul_sum, sum_comm (γ := Option (Fin 5))]
  congr! 2 with b g
  simp [T, ite_and]
  by_cases h : c = b <;> simp [Valid, repeats, h, List.isChain_cons] <;> split_ifs <;> simp_all

def K (c : Fin 5) : Option (Fin 5) → Fin 4
  | none => 0
  | some r => ![1, 2, 3, 3, 2] (r - c)

def M := ![![4, 0, 0, 0], ![1, 1, 2, 4], ![0, 1, 1, 2], ![0, 1, 2, 1]]

theorem B : ∀ c r j, (∑ b, ∑ r', T c b r' r *
    if K b r' = j then 1 else 0) = M (K c r) j := by
  decide +kernel

def V : ℕ → Fin 4 → ℕ
  | 0 => ![1, 0, 0, 0]
  | n + 1 => fun k => ∑ j, M k j * V n j

theorem D : ∀ n c r, F n c r = V n (K c r)
  | 0 => by decide +kernel
  | n + 1 => fun c r => by simp only [A, V, D n, ← B c r, sum_mul, mul_assoc, sum_comm (γ := Fin 4)]; simp

theorem E n : a (n + 1) = ∑ c, ∑ r, V n (K c r) := by
  rw [a, card_filter, ← (Fin.consEquiv fun _ => Fin 5).sum_comp, Fintype.sum_prod_type]
  simp [← D, F, sum_comm (γ := Option (Fin 5)), ite_and]

theorem G {S} [CommRing S] n : (a (n + 4) : S) = 8 * a (n + 3) - 13 * a (n + 2) - 12 * a (n + 1) := by
  simp [E, V, Fin.sum_univ_four, Fin.sum_univ_five, K, M]
  ring

theorem H : a 1 = 5 ∧ a 2 = 25 ∧ a 3 = 125 := by decide +kernel

end A269686P

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269686.main := by
  open OMA.S_oeis_a269686 A269686P in
  have hs : √7 ^ 2 = 7 := by simp
  refine ⟨?_, fun n => n.strong_induction_on fun n ih hn => ?_⟩
  · have e (f : ℕ → ℤ) : mk f = X * mk (fun n => f (n + 1)) + C (f 0) :=
      (eq_X_mul_shift_add_const _).trans (by simp)
    have h1 := e fun n => a (n + 1)
    have h2 := e fun n => a (n + 2)
    have h3 := e fun n => a (n + 3)
    have h4 : mk (fun n => (a (n + 4) : ℤ)) = 8 • mk (fun n => (a (n + 3) : ℤ)) -
        13 • mk (fun n => (a (n + 2) : ℤ)) - 12 • mk (fun n => (a (n + 1) : ℤ)) := by
      ext; simp [G, -nsmul_eq_mul]
    simp [H, add_assoc] at h1 h2 h3 h4
    linear_combination X * ((1 - 8 * X + 13 * X ^ 2) * h1 + (X - 8 * X ^ 2) * h2 + X ^ 2 * h3 + X ^ 3 * h4)
  · rcases n with _ | _ | _ | _ | n
    · omega
    · simp [H]; linarith
    · simp [H]; linear_combination (-95 / 21) * hs
    · simp [H]; linear_combination (-5 / 7 * √7 ^ 2 - 165 / 7) * hs
    · rw [G, ih, ih, ih] <;> try omega
      linear_combination (5 / 42) * ((-7 + 3 * √7) * (2 - √7) ^ (n + 1) * (-2 - √7) - (7 + 3 * √7) * (2 + √7) ^ (n + 1) * (√7 - 2)) * hs

import OMAStatements.S_arxiv_2401_14766
import Mathlib

open Matrix Polynomial

private def quart {F : Type} [Field F] [CharP F 2] (p : Fin 3 → F) : F →+ F where
  toFun x := x * p 0 + x ^ 2 * p 1 + x ^ 4 * p 2
  map_zero' := by simp
  map_add' x y := by
    have h2 (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := add_pow_char a b 2
    have h4 : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, pow_mul, h2, h2]
    rw [h2, h4]; ring

private def v3 {F : Type} [Semiring F] (x : F) : Fin 3 → F := ![x, x ^ 2, x ^ 4]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14766.main := by
  classical
  intro k hk
  let F := GaloisField 2 (k + 1)
  have hF : Nat.card F = 2 ^ (k + 1) := GaloisField.card 2 (k + 1) (by omega)
  have hU : Nat.card {x : F // x ≠ 0} = 2 ^ (k + 1) - 1 := by
    have hs := Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (0 : F))
    rw [Set.ncard_univ, hF] at hs
    rw [← hs, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun x => ⟨x.1, trivial, x.2⟩, fun x => ⟨x.1, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : Fin (2 ^ (k + 1) - 1) ≃ {x : F // x ≠ 0} := (Finite.equivFinOfCardEq hU).symm
  refine ⟨F, inferInstance, inferInstance, inferInstance, fun i => v3 (e i).1,
    fun i h => (e i).2 (by simpa [v3] using congrFun h 0), fun i j c h => ?_, fun p hp => ?_⟩
  · have h0 : (e i : F) = c * e j := by simpa [v3] using congrFun h 0
    have h1 : (e i : F) ^ 2 = c * (e j : F) ^ 2 := by simpa [v3] using congrFun h 1
    apply e.injective; apply Subtype.ext
    have hmul : (e i : F) * ((e i : F) - e j) = 0 := by linear_combination h1 - (e j : F) * h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (e i).2)
  · set P : F[X] := X * C (p 0) + X ^ 2 * C (p 1) + X ^ 4 * C (p 2) with hP
    have hP0 : P ≠ 0 := fun h0 => hp <| by
      have c1 := congrArg (·.coeff 1) h0; have c2 := congrArg (·.coeff 2) h0; have c4 := congrArg (·.coeff 4) h0
      simp [P, coeff_X_pow] at c1 c2 c4
      ext t; fin_cases t <;> simp [c1, c2, c4]
    have hle : Nat.card (quart p).ker ≤ 4 := by
      calc Nat.card (quart p).ker = ((quart p).ker : Set F).ncard := Nat.card_coe_set_eq _
        _ ≤ (P.roots.toFinset : Set F).ncard := Set.ncard_le_ncard (fun x hx => by
            rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot]
            calc P.eval x = quart p x := by simp [P, quart]; ring
              _ = 0 := hx) (Finset.finite_toSet _)
        _ ≤ P.roots.card := by rw [Set.ncard_coe_finset]; exact Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ ≤ 4 := by rw [hP]; compute_degree!
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hF ▸ AddSubgroup.card_addSubgroup_dvd_card (quart p).ker)
    have hj2 : j ≤ 2 := by
      by_contra! hgt; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt; omega
    have hcnt : Nat.card {i // v3 (e i).1 ⬝ᵥ p = 0} + 1 = Nat.card (quart p).ker := by
      have h3 : Nat.card ↥(quart p).ker = ((quart p).ker : Set F).ncard := Nat.card_coe_set_eq _
      rw [h3, ← Set.ncard_sdiff_singleton_add_one (s := ((quart p).ker : Set F))
        (a := 0) (by simp) (Set.toFinite _), ← Nat.card_coe_set_eq]
      congr 1
      exact Nat.card_congr <| (e.subtypeEquiv (q := fun x => quart p x.1 = 0) fun i => by
        simp [v3, dotProduct, Fin.sum_univ_three]; rfl).trans
        ⟨fun x => ⟨x.1.1, by simpa using x.2, x.1.2⟩,
          fun x => ⟨⟨x.1, x.2.2⟩, by simpa using x.2.1⟩, fun _ => rfl, fun _ => rfl⟩
    dsimp only
    rw [hj] at hcnt
    interval_cases j <;>
      simp only [pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 from rfl] at hcnt <;> omega

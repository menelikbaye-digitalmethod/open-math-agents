import OMAStatements.S_arxiv_1801_10607
import Mathlib

-- Upper bound: rooks on the hyperplane x₀ = 0 with directions {0, …, l-1} (n^k rooks; every
-- point is reached from its projection by changing coordinate 0). Lower bound: each rook
-- covers at most 1 + l(n - 1) points, and the rooks cover all n^(k+1) points.
-- The least covering size exists because the set of sizes is nonempty.

namespace OMA.Proof_arxiv_1801_10607

open OMA.S_arxiv_1801_10607

theorem main_proof :
    ∀ n k l : ℕ, 0 < n → 0 < l → l ≤ k + 1 →
      ∃ m : ℕ, IsLeast {m | ∃ S directions, Covers (n := n) (k := k + 1) l S directions ∧
        S.card = m} m ∧
        n ^ (k + 1) ≤ m * (l * (n - 1) + 1) ∧ m ≤ n ^ k := by
  classical
  intro n k l hn hl hlk
  set P : Set ℕ := {m | ∃ S directions, Covers (n := n) (k := k + 1) l S directions ∧
    S.card = m} with hP
  -- the witness of size n^k
  have hwit : n ^ k ∈ P := by
    let z : Fin n := ⟨0, hn⟩
    let D : Finset (Fin (k + 1)) := Finset.univ.image (fun i : Fin l => Fin.castLE hlk i)
    have hD : D.card = l := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hlk), Finset.card_univ,
        Fintype.card_fin]
    have h0D : (0 : Fin (k + 1)) ∈ D := Finset.mem_image.2 ⟨⟨0, hl⟩, Finset.mem_univ _, rfl⟩
    refine ⟨Finset.univ.image (fun v : Fin k → Fin n => (Fin.cons z v : Fin (k + 1) → Fin n)),
      fun _ => D, ⟨fun _ _ => hD, fun y => ?_⟩, ?_⟩
    · refine ⟨Fin.cons z (Fin.tail y), Finset.mem_image.2 ⟨Fin.tail y, Finset.mem_univ _, rfl⟩,
        Or.inr ⟨0, h0D, y 0, ?_⟩⟩
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · rw [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ]
        rfl
    · have hinj : Function.Injective (fun v : Fin k → Fin n => (Fin.cons z v : Fin (k + 1) → Fin n)) := by
        intro a b h
        have := congrArg Fin.tail h
        simpa using this
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hne : ∃ m, m ∈ P := ⟨_, hwit⟩
  refine ⟨Nat.find hne, ⟨Nat.find_spec hne, fun m hm => Nat.find_min' hne hm⟩, ?_, ?_⟩
  · obtain ⟨S, dirs, ⟨hcard, hcov⟩, hS⟩ := Nat.find_spec hne
    rw [← hS]
    let cov : (Fin (k + 1) → Fin n) → Finset (Fin (k + 1) → Fin n) := fun x =>
      insert x ((dirs x).biUnion
        (fun i => (Finset.univ.image (fun a => Function.update x i a)).erase x))
    have hsub : (Finset.univ : Finset (Fin (k + 1) → Fin n)) ⊆ S.biUnion cov := by
      intro y _
      obtain ⟨x, hx, hy⟩ := hcov y
      refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
      by_cases hyx : y = x
      · rw [hyx]; exact Finset.mem_insert_self _ _
      · rcases hy with h | ⟨i, hi, a, ha⟩
        · exact absurd h hyx
        · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, hi, ?_⟩)
          exact Finset.mem_erase.2 ⟨hyx, Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha.symm⟩⟩
    have hcovc : ∀ x ∈ S, (cov x).card ≤ l * (n - 1) + 1 := by
      intro x hx
      refine (Finset.card_insert_le _ _).trans ?_
      have : ((dirs x).biUnion
          (fun i => (Finset.univ.image (fun a => Function.update x i a)).erase x)).card ≤
          l * (n - 1) := by
        refine (Finset.card_biUnion_le).trans ?_
        rw [← hcard x hx, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hmem : x ∈ Finset.univ.image (fun a => Function.update x i a) :=
          Finset.mem_image.2 ⟨x i, Finset.mem_univ _, Function.update_eq_self i x⟩
        rw [Finset.card_erase_of_mem hmem]
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
          (f := fun a => Function.update x i a)
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      omega
    calc n ^ (k + 1) = (Finset.univ : Finset (Fin (k + 1) → Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ ≤ (S.biUnion cov).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ S, (cov x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, (l * (n - 1) + 1) := Finset.sum_le_sum hcovc
      _ = S.card * (l * (n - 1) + 1) := by rw [Finset.sum_const, smul_eq_mul]
  · exact Nat.find_min' hne hwit

end OMA.Proof_arxiv_1801_10607

open OMA.Proof_arxiv_1801_10607 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_10607.main := main_proof

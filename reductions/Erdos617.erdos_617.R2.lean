import FormalConjectures.ErdosProblems.«617»

-- Reduction Erdos617.erdos_617.R2
-- Credit: @sntntHb

namespace OMA.R_Erdos617_erdos_617_R2

open Finset

def H1 : Prop :=
  ∀ r : ℕ, Odd r → 3 ≤ r → ∀ (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    (∃ k₀ : Fin r, ∃ v₀ : Fin (r ^ 2 + 1),
      ((univ : Finset (Fin (r ^ 2 + 1))).filter (fun u => u ≠ v₀ ∧ c s(v₀, u) = k₀)).card ≤ r) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k

def H2 : Prop :=
  ∀ r : ℕ, Even r → 4 ≤ r → ∀ (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    (∃ k₀ : Fin r, ∃ v₀ : Fin (r ^ 2 + 1),
      ((univ : Finset (Fin (r ^ 2 + 1))).filter (fun u => u ≠ v₀ ∧ c s(v₀, u) = k₀)).card ≤ r) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k

lemma exists_sparse_color_vertex (r : ℕ) (hr : 3 ≤ r)
    (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r) :
    ∃ k₀ : Fin r, ∃ v₀ : Fin (r ^ 2 + 1),
      ((univ : Finset (Fin (r ^ 2 + 1))).filter (fun u => u ≠ v₀ ∧ c s(v₀, u) = k₀)).card ≤ r := by
  let v0 : Fin (r ^ 2 + 1) := ⟨0, by positivity⟩
  let U : Finset (Fin (r ^ 2 + 1)) := univ.erase v0
  have hUcard : U.card = r ^ 2 := by
    rw [card_erase_of_mem (mem_univ v0)]
    simp
  have hsum : ∑ k : Fin r, (U.filter (fun u => c s(v0, u) = k)).card = U.card := by
    simpa using card_eq_sum_card_fiberwise (f := fun u => c s(v0, u)) (s := U) (t := univ)
      (fun _ _ => mem_univ _) |>.symm
  by_contra hnone
  push_neg at hnone
  have hgt : ∀ k ∈ (univ : Finset (Fin r)),
      r + 1 ≤ (U.filter (fun u => c s(v0, u) = k)).card := by
    intro k _
    have hk := hnone k v0
    have heq : U.filter (fun u => c s(v0, u) = k) =
        univ.filter (fun u => u ≠ v0 ∧ c s(v0, u) = k) := by
      ext u; simp [U, mem_erase, and_assoc]
    rw [heq]; omega
  have hge : r * (r + 1) ≤ ∑ k : Fin r, (U.filter (fun u => c s(v0, u) = k)).card := by
    simpa using card_nsmul_le_sum (univ : Finset (Fin r))
      (fun k => (U.filter (fun u => c s(v0, u) = k)).card) (r + 1) hgt
  rw [hsum, hUcard] at hge
  nlinarith

theorem main : H1 → H2 → type_of% @Erdos617.erdos_617 := by
  intro h1 h2 r hr V _ _ hV coloring
  let e : Fin (r ^ 2 + 1) ≃ V := (Fintype.equivFinOfCardEq hV).symm
  let c : Sym2 (Fin (r ^ 2 + 1)) → Fin r := fun z => coloring (Sym2.map e z)
  have hsp := exists_sparse_color_vertex r hr c
  have hex : ∃ (S₀ : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S₀.card = r + 1 ∧ ∀ u ∈ S₀, ∀ v ∈ S₀, u ≠ v → c s(u, v) ≠ k := by
    rcases Nat.even_or_odd r with hev | hodd
    · exact h2 r hev (by rcases hev with ⟨m, rfl⟩; omega) c hsp
    · exact h1 r hodd hr c hsp
  obtain ⟨S₀, k, hScard, hSavoid⟩ := hex
  refine ⟨S₀.map e.toEmbedding, k, by simpa using hScard, ?_⟩
  intro u hu v hv huv
  obtain ⟨u₀, hu₀, rfl⟩ := mem_map.1 hu
  obtain ⟨v₀, hv₀, rfl⟩ := mem_map.1 hv
  have huv₀ : u₀ ≠ v₀ := fun h => huv (congrArg e h)
  exact hSavoid u₀ hu₀ v₀ hv₀ huv₀

end OMA.R_Erdos617_erdos_617_R2

import OMAStatements.S_oeis_a126198

open Finset

-- Problem: A126198: Triangle read by rows: T(n,k) (1 <= k <= n) = number of compositions of n into parts of size <= k.
-- Upstream: formal-conjectures statements/oeis-a126198.lean:0 (declaration OMA.S_oeis_a126198.main)
-- Proof idea: the lists of parts of the compositions of n+1 with parts at most k are the lists
-- (i+1) :: l with i < k, i <= n and l the list of parts of a composition of n-i with parts at
-- most k, so T(n+1,k) satisfies the recurrence of the postage stamp array F, and T(0,k) = 1 =
-- F(0,k). Hence T = F, and since F(n,0) = 0 for n >= 1 the row sum of F up to the diagonal is
-- the sum of T(n,k) over 1 <= k <= n.

open OMA.S_oeis_a126198 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126198.main := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Finset (List ℕ), ∀ m k, G m k =
      ((univ : Finset (Composition m)).filter (fun c => ∀ b ∈ c.blocks, b ≤ k)).image
        (fun c => c.blocks) := ⟨_, fun _ _ => rfl⟩
  have hT : ∀ m k, T m k = (G m k).card := fun m k => by
    rw [hG, card_image_of_injective _ fun c d h => Composition.ext h]; rfl
  have memG : ∀ m k (l : List ℕ), l ∈ G m k ↔ (∀ x ∈ l, 0 < x ∧ x ≤ k) ∧ l.sum = m := by
    intro m k l
    rw [hG, mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨fun x hx => ⟨c.blocks_pos hx, (mem_filter.1 hc).2 x hx⟩, c.blocks_sum⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨l, fun hx => (h1 _ hx).1, h2⟩, mem_filter.2 ⟨mem_univ _, fun x hx => (h1 x hx).2⟩, rfl⟩
  have hG0 : ∀ k, G 0 k = {[]} := fun k => by
    ext (_ | ⟨x, l⟩) <;> simp [memG]
    intros; omega
  have hrec : ∀ n k, G (n + 1) k = ((range k).filter (· ≤ n)).biUnion
      (fun i => (G (n - i) k).image (List.cons (i + 1))) := by
    intro n k
    ext (_ | ⟨x, l⟩) <;> simp [memG]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨x - 1, by omega, ⟨h2, by omega⟩, by omega⟩,
      fun ⟨i, h1, ⟨h2, h3⟩, h4⟩ => ⟨⟨by omega, h2⟩, by omega⟩⟩
  have hTF : ∀ n k, T n k = F n k := by
    intro n k
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [hT, hG0, card_singleton, F]
      · rw [hT, hrec, card_biUnion, sum_filter, F]
        · exact sum_congr rfl fun i _ => by
            split_ifs <;> simp [card_image_of_injective _ List.cons_injective, ← hT, ih (n - i) (by omega)]
        · intro i _ j _ hij
          simp only [Function.onFun, disjoint_left, mem_image]
          rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩
          exact hij (by have := (List.cons.inj hb).1; omega)
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a039671, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Ico_add_one_right_eq_Icc]
  simp [hTF, F]

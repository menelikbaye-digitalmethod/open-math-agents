import OMAStatements.S_oeis_a229082

namespace OMA.R_oeis_a229082_R1

-- A prime edge from a nonmultiple of three into a multiple of three must be
-- 1 → 0. Thus the multiples form a consecutive block in any admissible cycle.
-- We ask for block paths with a specified first nonmultiple, namely 2.
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ A : List (Fin (n + 1)),
  A.Nodup ∧ (∀ x, x ∈ A ↔ 3 ∣ x.val) ∧
  A.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
  A.head? = some 0 ∧ ∀ x ∈ A.getLast?, (2 * (x.val ^ 2 + 2) + 1).Prime

def H2 : Prop := ∀ n : ℕ, (hn : 2 ≤ n) → n ≠ 4 → ∃ B : List (Fin (n + 1)),
  B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
  B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
  B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩

lemma perm_of_blocks {n : ℕ} (hn : 1 ≤ n)
    {r : Fin (n + 1) → Fin (n + 1) → Prop} (A B : List (Fin (n + 1)))
    (hA : A.Nodup) (hB : B.Nodup)
    (mA : ∀ x, x ∈ A ↔ 3 ∣ x.val) (mB : ∀ x, x ∈ B ↔ ¬ 3 ∣ x.val)
    (cA : A.IsChain r) (cB : B.IsChain r)
    (ab : ∀ x ∈ A.getLast?, ∀ y ∈ B.head?, r x y)
    (ba : ∀ x ∈ B.getLast?, ∀ y ∈ A.head?, r x y) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, r (σ i) (σ (i + 1)) := by
  let L := A ++ B
  have hN : L.Nodup := List.nodup_append'.2
    ⟨hA, hB, List.disjoint_left.2 fun x ha hb => (mB x).1 hb ((mA x).1 ha)⟩
  have hM (x : Fin (n + 1)) : x ∈ L := by
    by_cases hx : 3 ∣ x.val
    · exact List.mem_append_left _ ((mA x).2 hx)
    · exact List.mem_append_right _ ((mB x).2 hx)
  let e := hN.getEquivOfForallMemList L hM
  have hlen : L.length = n + 1 := by simpa using Fintype.card_congr e
  refine ⟨(finCongr hlen.symm).trans e, ?_⟩
  intro i
  change r (L[i.val]'(by rw [hlen]; exact i.isLt))
    (L[(i+1).val]'(by rw [hlen]; exact (i+1).isLt))
  have chain : L.IsChain r := cA.append cB ab
  by_cases hi : i = Fin.last n
  · subst i
    have ha : A ≠ [] := by
      have hz := (mA 0).2 (by simp)
      exact List.ne_nil_of_mem hz
    have hb : B ≠ [] := by
      have ho := (mB ⟨1, by omega⟩).2 (by change ¬ 3 ∣ 1; decide)
      exact List.ne_nil_of_mem ho
    have hl : L ≠ [] := by simp [L, ha]
    have hlast : L.getLast hl ∈ B.getLast? := by
      rw [← List.getLast?_append_of_ne_nil A hb, List.getLast?_eq_some_getLast hl]
      rfl
    have hfirst : L.head hl ∈ A.head? := by
      rw [← List.head?_append_of_ne_nil (l₂ := B) A ha, List.head?_eq_some_head hl]
      rfl
    have edge := ba _ hlast _ hfirst
    simp only [List.getLast_eq_getElem, List.head_eq_getElem] at edge
    simpa only [Fin.val_last, Fin.val_add_one, if_true, hlen, Nat.add_sub_cancel] using edge
  · have hi' : i.val + 1 < L.length := by
      have hn' : i.val ≠ n := fun h => hi (Fin.ext h)
      have hb := i.isLt
      omega
    simpa only [Fin.val_add_one, if_neg hi] using List.isChain_iff_getElem.1 chain i.val hi'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229082.main := by
  intro left right n hn hne
  by_cases h : 2 ≤ n
  · obtain ⟨A, ha, ma, ca, firstA, lastA⟩ := left n h
    obtain ⟨B, hb, mb, cb, firstB, lastB⟩ := right n h hne
    apply perm_of_blocks hn A B ha hb ma mb ca cb
    · intro x hx y hy
      rw [firstB, Option.mem_some_iff] at hy
      subst y
      exact lastA x hx
    · intro x hx y hy
      rw [lastB, Option.mem_some_iff] at hx
      rw [firstA, Option.mem_some_iff] at hy
      subst x y
      exact Nat.prime_three
  · obtain rfl : n = 1 := by omega
    exact ⟨Equiv.refl _, by decide⟩

end OMA.R_oeis_a229082_R1

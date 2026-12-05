import FormalConjectures.ErdosProblems.«883»

-- Reduction Erdos883.erdos_883.parts.i.R2
-- Credit: @sntntHb (thanks to @marian2js for task-board notes on the multiples-of-2-or-3 threshold)

namespace OMA.R_Erdos883_erdos_883_parts_i_R2

open Finset

def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 6 ≤ n → A ⊆ Icc 1 n →
    n / 2 + n / 3 - n / 6 < A.card → (∃ u ∈ A, u.Coprime 6) →
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x.Coprime y ∧ y.Coprime z ∧ z.Coprime x

def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → A ⊆ Icc 1 n →
    n / 2 + n / 3 - n / 6 < A.card → (∃ u ∈ A, u.Coprime 6) →
    ∀ l : ℕ, Odd l → 5 ≤ l → l ≤ n / 3 + 1 →
      l ∈ (Erdos883.coprimeGraph.induce (A : Set ℕ)).oddCycleLengths

lemma card_mult_two_or_three (n : ℕ) :
    ((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = n / 2 + n / 3 - n / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, filter_insert]
    let q := n / 6
    let r := n % 6
    have hn : n = 6 * q + r := (Nat.div_add_mod n 6).symm
    have hr : r < 6 := Nat.mod_lt n (by decide)
    split_ifs with h
    · rw [card_insert_of_notMem (fun hm => hnot (mem_of_mem_filter _ hm)), ih, hn]
      rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ <;> (rw [hn] at hk; interval_cases r <;> omega)
    · rw [ih, hn]
      have h2' : (6 * q + r + 1) % 2 ≠ 0 := fun e => h (Or.inl (Nat.dvd_of_mod_eq_zero (hn ▸ e)))
      have h3' : (6 * q + r + 1) % 3 ≠ 0 := fun e => h (Or.inr (Nat.dvd_of_mod_eq_zero (hn ▸ e)))
      interval_cases r <;> omega

lemma exists_coprime_six {n : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 1 n)
    (hcard : n / 2 + n / 3 - n / 6 < A.card) : ∃ u ∈ A, u.Coprime 6 := by
  classical
  have hnot_sub : ¬ A ⊆ (Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x) := fun h => by
    have := card_le_card h
    rw [card_mult_two_or_three] at this
    omega
  obtain ⟨u, huA, hunot⟩ := not_subset.1 hnot_sub
  refine ⟨u, huA, ?_⟩
  have huIcc := hsub huA
  have hnot23 : ¬ (2 ∣ u ∨ 3 ∣ u) := fun h => hunot (mem_filter.2 ⟨huIcc, h⟩)
  push_neg at hnot23
  have hm2 : u % 2 ≠ 0 := fun e => hnot23.1 (Nat.dvd_of_mod_eq_zero e)
  have hm3 : u % 3 ≠ 0 := fun e => hnot23.2 (Nat.dvd_of_mod_eq_zero e)
  have hm6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
  rcases hm6 with h1 | h5
  · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h1]; rfl
  · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h5]; rfl

theorem main : H1 → H2 → type_of% @Erdos883.erdos_883.parts.i := by
  intro h1 h2 n A hsub hcard l hodd hl3 hln
  have hcop6 := exists_coprime_six hsub hcard
  by_cases hl5 : 5 ≤ l
  · exact h2 n A (by omega) hsub hcard hcop6 l hodd hl5 hln
  have hl_eq : l = 3 := by rcases hodd with ⟨k, rfl⟩; omega
  subst hl_eq
  obtain ⟨x, hxA, y, hyA, z, hzA, hxy, hyz, hzx, hcxy, hcyz, hczx⟩ :=
    h1 n A (by omega) hsub hcard hcop6
  let G' := Erdos883.coprimeGraph.induce (A : Set ℕ)
  let u : (A : Set ℕ) := ⟨x, hxA⟩
  let v : (A : Set ℕ) := ⟨y, hyA⟩
  let w : (A : Set ℕ) := ⟨z, hzA⟩
  have huv_ne : u ≠ v := fun h => hxy (Subtype.ext_iff.1 h)
  have hvw_ne : v ≠ w := fun h => hyz (Subtype.ext_iff.1 h)
  have hwu_ne : w ≠ u := fun h => hzx (Subtype.ext_iff.1 h)
  have huv : G'.Adj u v := ⟨hxy, Or.inl hcxy⟩
  have hvw : G'.Adj v w := ⟨hyz, Or.inl hcyz⟩
  have hwu : G'.Adj w u := ⟨hzx, Or.inl hczx⟩
  let c : G'.Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  refine ⟨⟨u, c, ?_, rfl⟩, ⟨1, rfl⟩⟩
  refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
  · simp [c, huv_ne, hvw_ne, hwu_ne, huv_ne.symm, hwu_ne.symm]
  · simp [c, huv_ne.symm, hvw_ne, hwu_ne]

end OMA.R_Erdos883_erdos_883_parts_i_R2

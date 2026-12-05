import OMAReductions.R_mo_393993_R1

/-!
# A bounded-residue certificate for zeros in stripped factorials

For large indices the stripped factorial still contains at least 256 factors
of two. Divide it by that fixed power of two and work modulo five to the
power 256. Each new factor of five in the index cancels one additional
factor of two, implemented by the inverse of two in this odd modulus.

The first step identifies this modular recurrence with the decimal suffix.
The second is a finite computation using one modular state for all indices.
-/

namespace OMA.R_mo_393993_R1_H1_R1

def H1 : Prop :=
  let m := 5 ^ 256
  let invTwo := (m + 1) / 2
  ∀ r : ℕ → ℕ, r 0 = invTwo ^ 256 % m →
    (∀ i : ℕ, let v := padicValNat 5 (i + 1)
      r (i + 1) = r i * ((i + 1) / 5 ^ v) * (invTwo ^ v % m) % m) →
    ∀ n : ℕ, 50040 < n →
      (n.factorial / 10 ^ padicValNat 10 n.factorial) % 10 ^ 256 = 2 ^ 256 * r n

def H2 : Prop :=
  let m := 5 ^ 256
  let invTwo := (m + 1) / 2
  ∃ r : ℕ → ℕ, r 0 = invTwo ^ 256 % m ∧
    (∀ i : ℕ, let v := padicValNat 5 (i + 1)
      r (i + 1) = r i * ((i + 1) / 5 ^ v) * (invTwo ^ v % m) % m) ∧
    ∀ n : ℕ, 50040 < n → n ≤ 100000000 → 0 ∈ Nat.digits 10 (2 ^ 256 * r n)

lemma mem_of_mem_digits_ofDigits (ds : List ℕ) (hd : ∀ a ∈ ds, a < 10)
    {d : ℕ} (hm : d ∈ Nat.digits 10 (Nat.ofDigits 10 ds)) : d ∈ ds := by
  induction ds with
  | nil => simp at hm
  | cons a ds ih =>
    by_cases hz : a = 0 ∧ Nat.ofDigits 10 ds = 0
    · simp [Nat.ofDigits_cons, hz.1, hz.2] at hm
    · rw [Nat.ofDigits_cons, Nat.digits_add 10 (by decide) _ _
            (hd a List.mem_cons_self) (by tauto)] at hm
      rcases List.mem_cons.mp hm with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) h)

lemma mem_take_of_mem_residue {d x width : ℕ}
    (h : d ∈ Nat.digits 10 (x % 10 ^ width)) :
    d ∈ (Nat.digits 10 x).take width := by
  rw [Nat.self_mod_pow_eq_ofDigits_take width x (by decide : 2 ≤ 10)] at h
  exact mem_of_mem_digits_ofDigits _ (fun _ hx =>
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hx)) h

theorem main : H1 → H2 → OMA.R_mo_393993_R1.H1 := by
  intro arithmetic computation
  obtain ⟨r, initial, step, certified⟩ := computation
  intro n hn hbound
  apply mem_take_of_mem_residue
  rw [arithmetic r initial step n hn]
  exact certified n hn hbound

end OMA.R_mo_393993_R1_H1_R1

import OMAStatements.S_oeis_a077712

/-! Multiset containment forces every equal-length successor to be a
permutation of its predecessor. If a squarefree binary-digit term ends in
one, appending zero gives a squarefree candidate, so its next term gains
at most one digit. Thus a jump of at least two digits can first introduce
a nonbinary digit only after a term ending in zero. -/
namespace OMA.R_oeis_a077712_R1
open OMA.S_oeis_a077712

/-- Exclude a first bad successor formed by inserting one digit at least two
and rearranging. An intervening qualifying integer is enough. -/
def H1 : Prop := ∀ n m d : ℕ, (∀ a ∈ Nat.digits 10 (term n), a ≤ 1) →
    term n < m → Squarefree m → 2 ≤ d →
    (Nat.digits 10 m : Multiset ℕ) = (Nat.digits 10 (term n) : Multiset ℕ) + {d} →
    ∃ z : ℕ, term n < z ∧ z < m ∧ Squarefree z ∧ ContainsDigits (term n) z

/-- Longer jumps need only be dealt with after a term ending in zero. -/
def H2 : Prop := ∀ n m : ℕ, (∀ a ∈ Nat.digits 10 (term n), a ≤ 1) →
    term n % 10 = 0 → term n < m → Squarefree m → ContainsDigits (term n) m →
    (Nat.digits 10 (term n)).length + 2 ≤ (Nat.digits 10 m).length →
    (∃ d ∈ Nat.digits 10 m, 2 ≤ d) →
    ∃ z : ℕ, term n < z ∧ z < m ∧ Squarefree z ∧ ContainsDigits (term n) z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077712.main := by
  intro single long
  have run (n : ℕ) : (term n = 0 ∨ Squarefree (term n)) ∧
      ∀ d ∈ Nat.digits 10 (term n), d ≤ 1 := by
    induction n with
    | zero =>
      constructor
      · exact Or.inr (by simp [term])
      · intro d hd
        have hdigits : Nat.digits 10 (term 0) = [1] := by decide +kernel
        rw [hdigits] at hd
        simp at hd
        omega
    | succ n ih =>
      let x := term n
      let S : Set ℕ := {m | x < m ∧ Squarefree m ∧ ContainsDigits x m}
      change (sInf S = 0 ∨ Squarefree (sInf S)) ∧ ∀ d ∈ Nat.digits 10 (sInf S), d ≤ 1
      by_cases hs : S.Nonempty
      · let m := sInf S
        obtain ⟨hlt,hsf,hcont⟩ : x < m ∧ Squarefree m ∧ ContainsDigits x m := Nat.sInf_mem hs
        refine ⟨Or.inr hsf, ?_⟩
        intro d hd
        by_contra! bad
        let A : Multiset ℕ := Nat.digits 10 x
        let B : Multiset ℕ := Nat.digits 10 m
        have incl : A ≤ B := hcont
        have mem : d ∈ B := hd
        have outside : d ∉ A := fun h => (by have := ih.2 d h; omega)
        have longer : A.card < B.card := by
          by_contra! h
          rw [Multiset.eq_of_le_of_card_le incl h] at outside
          exact outside mem
        have earlier : ∃ z : ℕ, x < z ∧ z < m ∧ Squarefree z ∧ ContainsDigits x z := by
          by_cases one : B.card = A.card+1
          · obtain ⟨U,hu⟩ := Multiset.le_iff_exists_add.mp incl
            have count := congrArg Multiset.card hu
            rw [Multiset.card_add] at count
            obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp (show U.card = 1 by omega)
            have he : d = e := by
              rw [hu,Multiset.mem_add] at mem
              simpa using mem.resolve_left outside
            subst e
            exact single n m d ih.2 hlt hsf (by omega) hu
          · have gap : (Nat.digits 10 x).length+2 ≤ (Nat.digits 10 m).length := by
              change A.card+2 ≤ B.card
              omega
            have last : x % 10 = 0 := by
              by_contra nonzero
              have hx : 0 < x := by omega
              have dx : x % 10 ∈ Nat.digits 10 x := by
                rw [Nat.digits_def' (by decide) hx]
                exact List.mem_cons_self
              have hx1 : x % 10 = 1 := by have := ih.2 _ dx; omega
              have cop : Nat.Coprime 10 x := by
                change Nat.gcd 10 x = 1
                rw [Nat.gcd_rec, hx1]
                decide
              have sfx : Squarefree x := ih.1.resolve_left (Nat.ne_of_gt hx)
              have napp := Nat.digits_base_mul (by decide : 1 < 10) hx
              have ten : Squarefree (10 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
                ⟨Nat.squarefree_two, Nat.prime_five.prime.squarefree⟩
              have cand : 10*x ∈ S := by
                refine ⟨by omega, (Nat.squarefree_mul cop).mpr ⟨ten,sfx⟩,?_⟩
                unfold ContainsDigits
                rw [napp]
                exact Multiset.le_cons_self _ _
              have len := Nat.le_length_digits_le 10 m (10*x) (Nat.sInf_le cand)
              rw [napp, List.length_cons] at len
              omega
            exact long n m ih.2 last hlt hsf hcont gap ⟨d,hd,by omega⟩
        obtain ⟨z,hx,hz,hzsf,hzc⟩ := earlier
        exact (not_lt_of_ge (Nat.sInf_le (s := S) (m := z) ⟨hx,hzsf,hzc⟩)) hz
      · rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty]
        simp
  exact fun n => (run n).2

end OMA.R_oeis_a077712_R1

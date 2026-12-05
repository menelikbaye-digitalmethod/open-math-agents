import OMAStatements.S_mo_427145
import Mathlib

open OMA.S_mo_427145
universe u

private theorem ramsey (dc : DependentChoice.{u}) {α : Type u} (μ : ℕ)
    (i₀ : Fin μ) [DecidableEq α] (r : ℕ) (s : Set α) (hs : s.Infinite)
    (c : Finset α → Fin μ) :
    ∃ (H : Set α) (i : Fin μ), H ⊆ s ∧ H.Infinite ∧
      ∀ t : Finset α, t.card = r → (↑t : Set α) ⊆ H → c t = i := by
  classical
  induction r generalizing s c with
  | zero =>
    refine ⟨s, c ∅, (fun x hx => hx), hs, ?_⟩
    intro t ht _
    rw [Finset.card_eq_zero.mp ht]
  | succ r ih =>
    let X := {p : Set α × α × Fin μ // p.1.Infinite}
    let R (p q : X) := q.val.2.1 ∈ p.val.1 ∧ q.val.1 ⊆ p.val.1 \ {q.val.2.1} ∧
      ∀ t : Finset α, t.card = r → (↑t : Set α) ⊆ q.val.1 →
        c (insert q.val.2.1 t) = q.val.2.2
    have serial : ∀ p, ∃ q, R p q := by
      intro p
      obtain ⟨a, ha⟩ := p.property.nonempty
      have hinf : (p.val.1 \ {a}).Infinite := p.property.diff (Set.finite_singleton a)
      obtain ⟨H, i, hH, hI, hh⟩ := ih _ hinf (fun t => c (insert a t))
      exact ⟨⟨(H,a,i),hI⟩, ha, hH, hh⟩
    obtain ⟨a₀, _⟩ := hs.nonempty
    obtain ⟨p, hp₀, hp⟩ := dc X R serial ⟨(s,a₀,i₀),hs⟩
    let S (n : ℕ) : Set α := (p n).val.1
    let a (n : ℕ) : α := (p (n+1)).val.2.1
    let k (n : ℕ) : Fin μ := (p (n+1)).val.2.2
    have hmem (n : ℕ) : a n ∈ S n := (hp n).1
    have hstep (n : ℕ) : S (n+1) ⊆ S n := fun x hx => ((hp n).2.1 hx).1
    have hanti : Antitone S := antitone_nat_of_succ_le hstep
    have hinj : Function.Injective a := by
      apply Function.Injective.of_lt_imp_ne
      intro n m hnm heq
      have hm : a m ∈ S (n+1) := hanti (by omega) (hmem m)
      exact ((hp n).2.1 hm).2 (Set.mem_singleton_iff.mpr heq.symm)
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber k
    let H : Set α := a '' (k ⁻¹' {i})
    have hI : H.Infinite := by
      exact (Set.infinite_coe_iff.mp hi).image hinj.injOn
    refine ⟨H, i, ?_, hI, ?_⟩
    · rintro x ⟨n, -, rfl⟩
      have h := hanti (Nat.zero_le n) (hmem n)
      simpa [S, hp₀] using h
    · intro t ht htH
      have hn : ∃ n, a n ∈ t := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
        obtain ⟨n, -, rfl⟩ := htH hx
        exact ⟨n, hx⟩
      let n := Nat.find hn
      have hnmem : a n ∈ t := Nat.find_spec hn
      have hki : k n = i := by
        obtain ⟨m, hm, he⟩ := htH hnmem
        have hmn : m = n := hinj he
        subst m
        simpa [Set.mem_singleton_iff] using hm
      have herase : (↑(t.erase (a n)) : Set α) ⊆ S (n+1) := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        obtain ⟨m, -, rfl⟩ := htH hx'.2
        have hle : n ≤ m := Nat.find_min' hn hx'.2
        have hne : m ≠ n := fun h => hx'.1 (congrArg a h)
        exact hanti (by omega) (hmem m)
      have hcard : (t.erase (a n)).card = r := by
        rw [Finset.card_erase_of_mem hnmem, ht, Nat.add_sub_cancel]
      have he := (hp n).2.2 (t.erase (a n)) hcard herase
      change c (insert (a n) (t.erase (a n))) = k n at he
      rw [Finset.insert_erase hnmem, hki] at he
      exact he

theorem OMA.solution : type_of% @OMA.S_mo_427145.main := by
  classical
  intro dc α inst r μ hr hμ c
  let i₀ : Fin μ := ⟨0,hμ⟩
  let C (t : Finset α) : Fin μ := if h : t.card = r then c ⟨t,h⟩ else i₀
  obtain ⟨H,i,_,hI,hH⟩ := ramsey dc μ i₀ r Set.univ Set.infinite_univ C
  refine ⟨H,i,hI,?_⟩
  intro t ht
  simpa [C, t.property] using hH t.val t.property ht

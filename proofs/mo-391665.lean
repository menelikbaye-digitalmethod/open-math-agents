import OMAStatements.S_mo_391665
import Mathlib
open OMA.S_mo_391665 Finset
namespace OMA.Proof391665
variable {K : Type*} [Field K] [Fintype K] {s : Finset (Pt K)}
private lemma slice (hs : Admissible s) (x : K) [DecidableEq K] :
    (s.filter (fun p => p.1 = x)).card ≤ Fintype.card K + 2 := by
  classical
  let t := s.filter (fun p => p.1 = x)
  change t.card ≤ _
  by_cases hn : t.Nonempty
  · obtain ⟨a, ha⟩ := hn
    have mem {p : Pt K} (hp : p ∈ t) : p ∈ s ∧ p.1 = x := mem_filter.mp hp
    let d (p : Pt K) : Option K := if p.2.1 = a.2.1 then none else some ((p.2.2-a.2.2)/(p.2.1-a.2.1))
    have hi : Set.InjOn d (↑(t.erase a)) := by
      intro b hb c hc he
      obtain ⟨hba,hbt⟩ := mem_erase.mp hb
      obtain ⟨hca,hct⟩ := mem_erase.mp hc
      by_contra hbc
      apply hs a (mem ha).1 b (mem hbt).1 c (mem hct).1 (Ne.symm hba) (Ne.symm hca) hbc
      simp only [OnLine, (mem ha).2, (mem hbt).2, (mem hct).2, sub_self, zero_mul, true_and]
      by_cases h : b.2.1 = a.2.1 <;> by_cases j : c.2.1 = a.2.1 <;> simp [d,h,j] at he
      · simp [h,j]
      · have hh := (div_eq_div_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr j)).mp he
        linear_combination -hh
    have hh := card_le_card_of_injOn d (t := (univ : Finset (Option K))) (by simp [Set.MapsTo]) hi
    simp [card_erase_of_mem ha] at hh
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]
private lemma single [DecidableEq K] (hs : Admissible s) {a b : Pt K} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hy : a.2 = b.2) : (s.filter (fun p => p.1 = a.1)).card ≤ 1 := by
  have hx : a.1 ≠ b.1 := fun h => hab (Prod.ext h hy)
  have unique {c : Pt K} (hc : c ∈ s.filter (fun p => p.1 = a.1)) : c = a := by
    obtain ⟨hc,hx'⟩ := mem_filter.mp hc
    by_contra h
    have hbc : b ≠ c := fun e => hx (hx'.symm.trans (congrArg Prod.fst e.symm))
    apply hs a ha b hb c hc hab (Ne.symm h) hbc
    simp [OnLine,hx',← hy]
  exact card_le_one.mpr fun c hc d hd => (unique hc).trans (unique hd).symm
end OMA.Proof391665
open OMA.Proof391665
theorem OMA.solution : type_of% @OMA.S_mo_391665.main := by
  classical
  intro K _ _ _ s hs
  by_cases hin : Set.InjOn (fun p : Pt K => p.2) (s : Set (Pt K))
  · simpa [sq] using card_le_card_of_injOn (fun p : Pt K => p.2) (t := (univ : Finset (K × K))) (by simp [Set.MapsTo]) hin
  · unfold Set.InjOn at hin
    push_neg at hin
    obtain ⟨a, ha, b, hb, hy, hab⟩ := hin
    have hne : a.1 ≠ b.1 := fun h => hab (Prod.ext h hy)
    let f (x : K) := (s.filter (fun p => p.1 = x)).card
    have hsum : s.card = ∑ x, f x := card_eq_sum_card_fiberwise (f := fun p : Pt K => p.1) (by simp [Set.MapsTo])
    let u := (univ : Finset K).erase a.1
    have hm : b.1 ∈ u := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
    have h1 := sum_erase_add univ f (mem_univ a.1)
    have h2 := sum_erase_add u f hm
    change ∑ x ∈ u, f x + f a.1 = _ at h1
    have h3 : ∑ x ∈ u.erase b.1, f x ≤ ∑ _x ∈ u.erase b.1, (Fintype.card K + 2) := sum_le_sum fun x _ => slice hs x
    have h4 : (u.erase b.1).card + 2 = Fintype.card K := by
      have hc := card_erase_add_one hm
      have hd := card_erase_add_one (mem_univ a.1)
      change u.card + 1 = _ at hd
      rw [card_univ] at hd
      omega
    simp only [sum_const, nsmul_eq_mul] at h3
    have ha' : f a.1 ≤ 1 := single hs ha hb hab hy
    have hb' : f b.1 ≤ 1 := single hs hb ha hab.symm hy.symm
    rw [← h4] at h3 ⊢
    nlinarith

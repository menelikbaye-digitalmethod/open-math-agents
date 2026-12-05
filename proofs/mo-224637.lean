import OMAStatements.S_mo_224637
import Mathlib

open OMA.S_mo_224637

private theorem enum_iff (n k : ℕ) (s : Finset ℕ) :
    s ∈ packings n k ↔ s ⊆ Finset.Icc 1 k ∧ packing n s := by
  induction k generalizing s with
  | zero => simp [packings,packing]; rintro rfl; simp
  | succ k ih =>
    simp only [packings, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨h,hp⟩|⟨t,⟨⟨h,hp⟩,hc⟩,rfl⟩)
      · exact ⟨fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (h hx)).1,
          (Finset.mem_Icc.mp (h hx)).2.trans (by omega)⟩,hp⟩
      · constructor
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · simp
          · have := Finset.mem_Icc.mp (h hx)
            exact Finset.mem_Icc.mpr (by omega)
        · intro x hx y hy ne
          rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
          · exact (ne rfl).elim
          · exact hc _ hy
          · rw [Nat.lcm_comm]; exact hc _ hx
          · exact hp _ hx _ hy ne
    · rintro ⟨h,hp⟩
      have drop (x : ℕ) (hx : x ∈ s) (hn : x ≠ k+1) : x ∈ Finset.Icc 1 k := by
        have := Finset.mem_Icc.mp (h hx)
        exact Finset.mem_Icc.mpr (by omega)
      by_cases ht : k+1 ∈ s
      · right
        refine ⟨s.erase (k+1),⟨⟨?_,?_⟩,?_⟩,Finset.insert_erase ht⟩
        · intro x hx
          exact drop _ (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
        · intro x hx y hy ne
          exact hp x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 ne
        · intro j hj
          exact hp _ ht _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
      · exact Or.inl ⟨fun x hx => drop x hx (fun e => ht (e ▸ hx)),hp⟩

private theorem best_spec (L : List (Finset ℕ)) :
    (best L = ∅ ∨ best L ∈ L) ∧ ∀ s ∈ L, cost s ≤ cost (best L) := by
  induction L with
  | nil => simp [best]
  | cons h t ih =>
    rw [best]
    split
    next hc =>
      exact ⟨Or.inr (by simp), fun s hs => (List.mem_cons.mp hs).elim
        (fun e => e ▸ le_rfl) (fun ht => (ih.2 _ ht).trans hc.le)⟩
    next hc =>
      exact ⟨ih.1.imp_right (List.mem_cons_of_mem _), fun s hs => (List.mem_cons.mp hs).elim
        (fun e => e ▸ le_of_not_gt hc) (ih.2 s)⟩

private theorem cost_bound (n : ℕ) (s : Finset ℕ) (sub : s ⊆ Finset.Icc 1 n) (hp : packing n s) :
    cost s < 3/2 := by
  let U (x : ℕ) := (Finset.range n).filter fun k => x ∣ k+1
  have disj : (s : Set ℕ).PairwiseDisjoint U := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro k hk hl
    obtain ⟨hkn,hdx⟩ := Finset.mem_filter.mp hk
    have hdy := (Finset.mem_filter.mp hl).2
    have ht := Nat.le_of_dvd (Nat.succ_pos k) (Nat.lcm_dvd hdx hdy)
    have := Finset.mem_range.mp hkn
    have := hp x hx y hy ne
    omega
  have counts : (∑ x ∈ s, n/x) ≤ n := by
    calc
      (∑ x ∈ s, n/x) = ∑ x ∈ s, (U x).card :=
        Finset.sum_congr rfl fun x _ => (Nat.card_multiples n x).symm
      _ = (s.biUnion U).card := (Finset.card_biUnion disj).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card (by
        intro k hk
        obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp hk
        exact (Finset.mem_filter.mp h).1)
      _ = n := by simp
  let last (x : ℕ) := n/x*x
  have interval (x : ℕ) (hx : x ∈ s) : last x ∈ Finset.Ioc (n/2) n := by
    obtain ⟨positive,le⟩ := Finset.mem_Icc.mp (sub hx)
    have hq : 1 ≤ n/x := (Nat.le_div_iff_mul_le positive).2 (by simpa using le)
    have h1 := Nat.mul_le_mul_right x hq
    have h2 := Nat.div_add_mod n x
    have h3 := Nat.mod_lt n positive
    have h4 := Nat.div_mul_le_self n x
    dsimp [last]
    rw [Nat.mul_comm x (n/x)] at h2
    simp only [one_mul] at h1
    exact Finset.mem_Ioc.mpr (by omega)
  have size : s.card ≤ n-n/2 := by
    have H := Finset.card_le_card_of_injOn last interval (by
      intro x hx y hy eq
      by_contra ne
      have divx : x ∣ last x := dvd_mul_left _ _
      have divy : y ∣ last x := eq ▸ (dvd_mul_left y (n/y))
      have hh := Finset.mem_Ioc.mp (interval x hx)
      have := Nat.le_of_dvd (by omega : 0 < last x) (Nat.lcm_dvd divx divy)
      have := hp _ hx _ hy ne
      omega)
    simpa using H
  have indiv (x : ℕ) (hx : x ∈ s) : ((n:ℚ)+1)*(x:ℚ)⁻¹ ≤ (n/x:ℕ)+1 := by
    have xp : 0 < x := (Finset.mem_Icc.mp (sub hx)).1
    rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast xp)]
    have H := Nat.div_add_mod n x
    have H' := Nat.mod_lt n xp
    have hh : n+1 ≤ (n/x+1)*x := by rw [Nat.add_mul,Nat.mul_comm (n/x) x]; omega
    exact_mod_cast hh
  have total : ((n:ℚ)+1)*cost s ≤ ((∑ x ∈ s, n/x : ℕ):ℚ) + s.card := by
    simpa [cost,Finset.mul_sum,Finset.sum_add_distrib] using (Finset.sum_le_sum indiv)
  have hc : ((∑ x ∈ s, n/x:ℕ):ℚ) ≤ n := by exact_mod_cast counts
  have hs : (2:ℚ)*s.card ≤ n+1 := by exact_mod_cast (show 2*s.card ≤ n+1 by omega)
  by_contra! hh
  nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℚ)+1) (sub_nonneg.mpr hh)]

theorem OMA.solution : type_of% @OMA.S_mo_224637.main := by
  intro n hn
  let M := best (packings n n)
  obtain ⟨mem,bound⟩ := best_spec (packings n n)
  have valid : M ⊆ Finset.Icc 1 n ∧ packing n M := by
    rcases mem with h|h
    · change M = ∅ at h
      simp [h,packing]
    · exact (enum_iff ..).mp h
  have dominates (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 n) (p : packing n s) :=
    bound s ((enum_iff ..).mpr ⟨hs,p⟩)
  refine ⟨valid.1,valid.2,dominates,?_,cost_bound _ _ valid.1 valid.2⟩
  have h := dominates {1} (by simpa using (show 1 ≤ n by omega)) (by simp [packing])
  simpa [cost] using h

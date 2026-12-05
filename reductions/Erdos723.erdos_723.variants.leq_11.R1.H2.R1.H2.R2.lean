import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1

/-! A hyperoval yields 99 perfect matchings on 12 labels. Each pair of disjoint edges belongs
to exactly one matching, since the corresponding secants intersect outside the hyperoval.
This is the exact-cover formulation of the secant submatrix used in the search of Bright,
Cheung, Stevens, Kotsireas and Ganesh. The even-set pencil bound follows the accepted
weight-sixteen development by @avivorly. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2

open Finset

def H1 : Prop :=
  ¬ (∃ F : Fin 99 → Finset (Finset (Fin 12)),
    (∀ t e, e ∈ F t → e.card = 2) ∧
    (∀ t i, ∃! e, e ∈ F t ∧ i ∈ e) ∧
    (∀ e f : (Finset (Fin 12)), e.card = 2 → f.card = 2 → Disjoint e f →
      ∃! t, e ∈ F t ∧ f ∈ F t))

def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let s : (Fin 111 → ZMod 2) → Fin 111 → ZMod 2 := fun a p =>
      ∑ l, a l * (if incidence l p = true then 1 else 0)
    ¬ ∃ a, hammingNorm (s a) = 15

theorem packing_of_hyperoval (A : (Fin 111) → (Fin 111) → Bool)
    (byPoints : ∀ p q, p ≠ q → ∃! l, A l p = true ∧ A l q = true)
    (byLines : ∀ l m, l ≠ m → ∃! p, A l p = true ∧ A m p = true)
    (S : Finset (Fin 111)) (size : S.card = 12)
    (cuts : ∀ l, (S.filter fun p => A l p = true).card = 0 ∨
      (S.filter fun p => A l p = true).card = 2) : ¬ H1 := by
  classical
  intro impossible
  apply impossible
  let trace (A : (Fin 111) → (Fin 111) → Bool) (ι : (Fin 12) ↪ (Fin 111)) (l : (Fin 111)) : (Finset (Fin 12)) :=
    univ.filter fun i => A l (ι i) = true

  let matching (A : (Fin 111) → (Fin 111) → Bool) (ι : (Fin 12) ↪ (Fin 111)) (x : (Fin 111)) : Finset (Finset (Fin 12)) :=
    ((univ.filter fun l => A l x = true ∧ (trace A ι l).card = 2).image (trace A ι))

  have edge_line (A : (Fin 111) → (Fin 111) → Bool) (ι : (Fin 12) ↪ (Fin 111))
      (byPoints : ∀ p q, p ≠ q → ∃! l, A l p = true ∧ A l q = true)
      (small : ∀ l, (trace A ι l).card ≤ 2) {e : (Finset (Fin 12))} (two : e.card = 2) :
      ∃! l, trace A ι l = e := by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp two
    obtain ⟨l, ⟨li, lj⟩, uniq⟩ := byPoints _ _ (ι.injective.ne hij)
    have imem : i ∈ trace A ι l := by simpa [trace] using li
    have jmem : j ∈ trace A ι l := by simpa [trace] using lj
    refine ⟨l, (Finset.eq_of_subset_of_card_le (Finset.insert_subset imem (Finset.singleton_subset_iff.mpr jmem)) ?_).symm, ?_⟩
    · simpa [hij] using small l
    · intro m hm
      apply uniq m
      constructor
      · have : i ∈ trace A ι m := by simp [hm]
        simpa [trace] using this
      · have : j ∈ trace A ι m := by simp [hm]
        simpa [trace] using this

  have matching_edge_size (A : (Fin 111) → (Fin 111) → Bool) (ι : (Fin 12) ↪ (Fin 111)) (x : (Fin 111))
      {e : (Finset (Fin 12))} (he : e ∈ matching A ι x) : e.card = 2 := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hl).2.2

  have matching_covers (A : (Fin 111) → (Fin 111) → Bool) (ι : (Fin 12) ↪ (Fin 111))
      (byPoints : ∀ p q, p ≠ q → ∃! l, A l p = true ∧ A l q = true)
      (sizes : ∀ l, (trace A ι l).card = 0 ∨ (trace A ι l).card = 2)
      (x : (Fin 111)) (off : x ∉ Set.range ι) (i : (Fin 12)) :
      ∃! e, e ∈ matching A ι x ∧ i ∈ e := by
    have ne : x ≠ ι i := fun h => off ⟨i, h.symm⟩
    obtain ⟨l, ⟨lx, li⟩, uniq⟩ := byPoints x (ι i) ne
    have imem : i ∈ trace A ι l := by simpa [trace] using li
    have nonempty := Finset.card_pos.mpr ⟨i, imem⟩
    have two := (sizes l).resolve_left (by omega)
    refine ⟨trace A ι l, ⟨Finset.mem_image.mpr ⟨l, by simp [lx,two], rfl⟩, imem⟩, ?_⟩
    rintro e ⟨he, ie⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
    have eq := uniq m ⟨(Finset.mem_filter.mp hm).2.1, by simpa [trace] using ie⟩
    exact congrArg _ eq

  have matchings_cover_disjoint (A : (Fin 111) → (Fin 111) → Bool) (ι : (Fin 12) ↪ (Fin 111))
      (byPoints : ∀ p q, p ≠ q → ∃! l, A l p = true ∧ A l q = true)
      (byLines : ∀ l m, l ≠ m → ∃! p, A l p = true ∧ A m p = true)
      (small : ∀ l, (trace A ι l).card ≤ 2) {e f : (Finset (Fin 12))}
      (he : e.card = 2) (hf : f.card = 2) (disj : Disjoint e f) :
      ∃! x : {x : (Fin 111) // x ∉ Set.range ι}, e ∈ matching A ι x ∧ f ∈ matching A ι x := by
    obtain ⟨l, le, ul⟩ := edge_line A ι byPoints small he
    obtain ⟨m, mf, um⟩ := edge_line A ι byPoints small hf
    have different : l ≠ m := by
      intro h
      have ef := le.symm.trans ((congrArg _ h).trans mf)
      rw [← ef] at disj
      have hempty := disjoint_self.mp disj
      simp [hempty] at he
    obtain ⟨x, ⟨lx, mx⟩, uniq⟩ := byLines l m different
    have outside : x ∉ Set.range ι := by
      rintro ⟨i, rfl⟩
      have il : i ∈ trace A ι l := by simpa [trace] using lx
      have im : i ∈ trace A ι m := by simpa [trace] using mx
      exact Finset.disjoint_left.mp disj (le ▸ il) (mf ▸ im)
    refine ⟨⟨x, outside⟩, ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨l, by simp [lx,le,he], le⟩
    · exact Finset.mem_image.mpr ⟨m, by simp [mx,mf,hf], mf⟩
    · rintro y ⟨ye,yf⟩
      obtain ⟨u, uy, ue⟩ := Finset.mem_image.mp ye
      obtain ⟨v, vy, vf⟩ := Finset.mem_image.mp yf
      have ueq := ul u ue
      have veq := um v vf
      subst u
      subst v
      exact Subtype.ext (uniq y ⟨(Finset.mem_filter.mp uy).2.1, (Finset.mem_filter.mp vy).2.1⟩)
  let labels : (Fin 12) ≃ S := (S.equivFinOfCardEq size).symm
  let ι : (Fin 12) ↪ (Fin 111) := labels.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have lt_mem (i : (Fin 12)) : ι i ∈ S := (labels i).property
  have rep {p : (Fin 111)} (hp : p ∈ S) : ∃ i, ι i = p := by
    obtain ⟨i, hi⟩ := labels.surjective ⟨p,hp⟩
    exact ⟨i, congrArg (fun s : S => (s : (Fin 111))) hi⟩
  have map_trace (l : (Fin 111)) : (trace A ι l).map ι = S.filter fun p => A l p = true := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_filter.mpr ⟨lt_mem i,(Finset.mem_filter.mp hi).2⟩
    · intro hp
      obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hp
      obtain ⟨i,rfl⟩ := rep hs
      exact Finset.mem_map.mpr ⟨i, by simp [trace,ha],rfl⟩
  have sizes (l : (Fin 111)) : (trace A ι l).card = 0 ∨ (trace A ι l).card = 2 := by
    have eq := congrArg Finset.card (map_trace l)
    simp only [Finset.card_map] at eq
    rw [eq]
    exact cuts l
  let Outside := {x : (Fin 111) // x ∉ Set.range ι}
  have marked : Fintype.card (Set.range ι) = 12 := by
    rw [← Fintype.card_congr (Equiv.ofInjective _ ι.injective)]
    rfl
  have outside : Fintype.card Outside = 99 := by
    change Fintype.card {x : (Fin 111) // ¬ x ∈ Set.range ι} = 99
    rw [Fintype.card_subtype_compl]
    change Fintype.card (Fin 111) - Fintype.card (Set.range ι) = 99
    rw [marked, Fintype.card_fin]
  let index : Fin 99 ≃ Outside := (Fintype.equivFinOfCardEq outside).symm
  refine ⟨fun t => matching A ι (index t), ?_, ?_, ?_⟩
  · intro t e he
    exact matching_edge_size A ι _ he
  · intro t i
    exact matching_covers A ι byPoints sizes _ (index t).property i
  · intro e f he hf hd
    obtain ⟨x,hx,uniq⟩ := matchings_cover_disjoint A ι byPoints byLines
      (fun l => (sizes l).elim (fun h => by omega) (fun h => by omega)) he hf hd
    refine ⟨index.symm x, by simpa only [index.apply_symm_apply] using hx, ?_⟩
    intro t ht
    exact index.injective ((uniq _ ht).trans (index.apply_symm_apply x).symm)



/-- In a binary word the sum of the entries records the parity of the support. -/
theorem binary_sum_on (s : Finset (Fin 111)) (w : Fin 111 → ZMod 2) :
    ∑ p ∈ s, w p = ((s.filter fun p => w p ≠ 0).card : ZMod 2) := by
  have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  calc
    _ = ∑ p ∈ s, if w p ≠ 0 then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rcases bit (w p) with h | h <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem word_line_parity (A : Fin 111 → Fin 111 → Bool)
    (rows : ∀ l, (univ.filter fun p => A l p = true).card = 11)
    (byLines : ∀ l m, l ≠ m → ∃! p, A l p = true ∧ A m p = true)
    (a : Fin 111 → ZMod 2)
    (w : Fin 111 → ZMod 2) (hw : ∀ p, w p = ∑ l, a l * if A l p then 1 else 0)
    (l : Fin 111) :
    ((univ.filter fun p => A l p = true ∧ w p ≠ 0).card : ZMod 2) =
      ((univ.filter fun p => w p ≠ 0).card : ZMod 2) := by
  have coefficients (s : Finset (Fin 111)) :
      ∑ p ∈ s, w p = ∑ m, a m * ((s.filter fun p => A m p = true).card : ZMod 2) := by
    simp_rw [hw]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    simp
  have overlap (m : Fin 111) :
      (((univ.filter fun p => A l p = true).filter fun p => A m p = true).card : ZMod 2) = 1 := by
    by_cases lm : l = m
    · subst m
      simp [Finset.filter_filter,rows]
      decide
    · obtain ⟨p,hp,uniq⟩ := byLines l m lm
      have eq : (univ.filter fun q => A l q = true ∧ A m q = true) = {p} := by
        ext q
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨uniq q,fun h => h ▸ hp⟩
      simp [Finset.filter_filter,eq]
  have lineSum := coefficients (univ.filter fun p => A l p = true)
  have fullSum := coefficients univ
  simp only [overlap,mul_one] at lineSum
  simp only [rows] at fullSum
  have eleven : (11 : ZMod 2) = 1 := by decide
  simp only [Nat.cast_ofNat,eleven,mul_one] at fullSum
  rw [binary_sum_on,Finset.filter_filter] at lineSum
  rw [binary_sum_on] at fullSum
  exact lineSum.trans fullSum.symm


lemma even_set_line_bound (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (univ.filter fun l => incidence l p = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111))
    (even_lines : ∀ l, 2 ∣ ((S.filter fun p => incidence l p = true)).card) (l : Fin 111) :
    ((S.filter fun p => incidence l p = true)).card ≤ S.card - 10 := by
  classical
  let pointsOnLine (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (l : Fin 111) := S.filter fun p => incidence l p = true

  let atPoint (incidence : Fin 111 → Fin 111 → Bool) (p : Fin 111) : Finset (Fin 111) :=
    Finset.univ.filter fun l => incidence l p = true

  have sum_pencil_avoiding_center (incidence : Fin 111 → Fin 111 → Bool)
      (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
      (S : Finset (Fin 111)) (p : Fin 111) (not_center : p ∉ S) :
      (∑ l ∈ atPoint incidence p, (pointsOnLine incidence S l).card) = S.card := by
    classical
    calc
      _ = ∑ l ∈ atPoint incidence p, ∑ q ∈ S, if incidence l q = true then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_filter]
        simp [pointsOnLine]
      _ = ∑ q ∈ S, (1 : ℕ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q hq
        have distinct : p ≠ q := fun equal => not_center (equal.symm ▸ hq)
        obtain ⟨l, on_both, unique⟩ := columnPairs p q distinct
        have one_line : (atPoint incidence p).filter (fun k => incidence k q = true) = {l} := by
          ext k
          simp only [atPoint, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨unique k, fun eq => eq.symm ▸ on_both⟩
        rw [← Finset.sum_filter, one_line]
        simp
      _ = _ := by simp


  by_cases empty : ((S.filter fun p => incidence l p = true)).card = 0
  · simp [empty]
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨in_S, on_l⟩ := Finset.mem_filter.mp hp
  let L := atPoint incidence p
  have l_mem : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on_l⟩
  have L_size : L.card = 11 := columnSize p
  let k := fun m => (pointsOnLine incidence (S.erase p) m).card
  have total : (∑ m ∈ L, k m) = S.card - 1 := by
    dsimp only [L, k]
    rw [sum_pencil_avoiding_center incidence columnPairs _ p (by simp),
      Finset.card_erase_of_mem in_S]
  have on_pencil (m : Fin 111) (hm : m ∈ L) :
      (pointsOnLine incidence S m).card = k m + 1 := by
    have p_mem : p ∈ pointsOnLine incidence S m :=
      Finset.mem_filter.mpr ⟨in_S, (Finset.mem_filter.mp hm).2⟩
    have erase_commutes : pointsOnLine incidence (S.erase p) m =
        (pointsOnLine incidence S m).erase p := by
      ext q
      simp [pointsOnLine, and_assoc]
    dsimp only [k]
    rw [erase_commutes, Finset.card_erase_of_mem p_mem]
    have := Finset.card_pos.mpr ⟨p, p_mem⟩
    omega
  have one_le (m : Fin 111) (hm : m ∈ L) : 1 ≤ k m := by
    have even := even_lines m
    rw [on_pencil m hm] at even
    omega
  have other_lines := Finset.sum_le_sum (s := L.erase l)
    (f := fun _ => (1 : ℕ)) (g := k) (fun m hm => one_le m (Finset.mem_of_mem_erase hm))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem l_mem,
    L_size] at other_lines
  have separated := Finset.sum_erase_add L k l_mem
  rw [total] at separated
  have lower := one_le l l_mem
  rw [on_pencil l l_mem]
  omega



theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1.H2 := by
  intro noPacking noFifteen A rows columns byLines byPoints
  dsimp only
  rintro ⟨a, twelve | fifteen⟩
  · let w : Fin 111 → ZMod 2 := fun p => ∑ l, a l * if A l p then 1 else 0
    let S := univ.filter fun p => w p ≠ 0
    have size : S.card = 12 := by simpa only [S, w, hammingNorm, Fin.cons_succ] using twelve
    have evenLines (l : Fin 111) : 2 ∣ (S.filter fun p => A l p = true).card := by
      have parity := word_line_parity A rows byLines a w (fun _ => rfl) l
      change _ = (S.card : ZMod 2) at parity
      rw [size] at parity
      have zero : (12 : ZMod 2) = 0 := by decide
      have val := congrArg ZMod.val (parity.trans zero)
      apply Nat.dvd_of_mod_eq_zero
      simpa only [S, Finset.filter_filter, and_comm, ZMod.val_natCast, ZMod.val_zero] using val
    apply packing_of_hyperoval A byPoints byLines S size _ noPacking
    intro l
    have bound := even_set_line_bound A columns byPoints S evenLines l
    have even := evenLines l
    omega
  · apply noFifteen A rows columns byLines byPoints
    exact ⟨a, fifteen⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2

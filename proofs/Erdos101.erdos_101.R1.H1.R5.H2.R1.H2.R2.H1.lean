import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2

/-! Rainbow pencil extraction proposed by @bennybuoy (#81486).
The coloring count extends the prescribed-support argument from #81097.H2
by allowing all six permutations on three witnesses. -/
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2.H1 := by
  classical
  intro τ hτ X XT f hsub hsize hstars
  let M (x : ℝ) := if h : x ∈ XT then (hstars x h).choose else ∅
  have spec x (hx : x ∈ XT) : τ * X.card ≤ ((M x).card : ℝ) ∧
      ∀ mb ∈ M x, f x = mb.1*x+mb.2 ∧ 4 ≤ (X.filter fun u => f u = mb.1*u+mb.2).card := by
    simpa [M,hx] using (hstars x hx).choose_spec
  let C := univ (α := ↥X → Fin 3)
  let extc (c : ↥X → Fin 3) (u : ℝ) := if h : u ∈ X then c ⟨u,h⟩ else 0
  let ok (x : ℝ) (c : ↥X → Fin 3) (b : ℝ × ℝ) :=
    ∀ i, ∃ u ∈ X, u ≠ x ∧ extc c u = i ∧ f u = b.1*u+b.2
  have count x (hx : x ∈ XT) b (hb : b ∈ M x) :
      2*C.card ≤ 9*(C.filter fun c => ok x c b).card := by
    let P := X.filter fun u => f u = b.1*u+b.2
    have hP : 4 ≤ P.card := ((spec x hx).2 b hb).2
    have hxp : x ∈ P := mem_filter.mpr ⟨hsub hx,((spec x hx).2 b hb).1⟩
    obtain ⟨T,hT,h3⟩ := exists_subset_card_eq (s := P.erase x)
      (show 3 ≤ (P.erase x).card by rw [card_erase_of_mem hxp]; omega)
    have ts : T ⊆ X := hT.trans ((erase_subset ..).trans (filter_subset ..))
    let e := T.equivFinOfCardEq h3
    let F := X \ T
    let lift (z : (↥F → Fin 3) × Equiv.Perm (Fin 3)) (u : ↥X) : Fin 3 :=
      if h : u.val ∈ T then z.2 (e ⟨u.val,h⟩) else z.1 ⟨u.val,mem_sdiff.mpr ⟨u.property,h⟩⟩
    have lc z : ok x (lift z) b := by
      intro i
      let u := e.symm (z.2.symm i)
      have hm := mem_erase.mp (hT u.property)
      exact ⟨u.val,ts u.property,hm.1,by simp [extc,lift,ts u.property,u.property,u],
        (mem_filter.mp hm.2).2⟩
    have inj : Function.Injective lift := by
      intro z w he
      apply Prod.ext
      · funext u
        have hu := mem_sdiff.mp u.property
        simpa [lift,hu.2] using congrFun he ⟨u.val,hu.1⟩
      · apply Equiv.ext
        intro i
        let u := e.symm i
        simpa [lift,u.property,u] using congrFun he ⟨u.val,ts u.property⟩
    have hh := card_le_card_of_injOn (s := univ) (t := C.filter fun c => ok x c b) lift
      (fun z _ => mem_filter.mpr ⟨mem_univ _,lc z⟩) inj.injOn
    have hcard : 3^F.card * 6 ≤ (C.filter fun c => ok x c b).card := by
      simpa [Fintype.card_perm,Nat.factorial] using hh
    have hX : X.card = F.card + 3 := by
      dsimp [F]
      rw [card_sdiff_of_subset ts]
      have := card_le_card ts
      omega
    change 2*(univ (α := ↥X → Fin 3)).card ≤ _
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hX,pow_add]
    omega
  let R x c := ((M x).filter (ok x c)).card
  let good (c : ↥X → Fin 3) (x : ℝ) := (M x).card ≤ 9 * R x c
  have gc x (hx : x ∈ XT) : C.card ≤ 9*(C.filter (fun c => good c x)).card := by
    let m := (M x).card
    let G := C.filter fun c => good c x
    by_cases hm : m = 0
    · have hg : G = C := filter_true_of_mem (fun c _ => by change m ≤ _; omega)
      change C.card ≤ 9*G.card
      rw [hg]; omega
    have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := M x) (ok x)
    simp only [bipartiteAbove,bipartiteBelow] at dbl
    have hs := sum_le_sum (count x hx)
    rw [sum_const,nsmul_eq_mul,← mul_sum,← dbl] at hs
    have hr (c) : R x c ≤ m := card_filter_le ..
    have bound (c) (hc : c ∈ C) : 9 * R x c ≤ m + (if c ∈ G then 9*m else 0) := by
      by_cases h : c ∈ G
      · simp [h]; have := hr c; omega
      · have hn : ¬ good c x := fun hg => h (mem_filter.mpr ⟨hc,hg⟩)
        change ¬ m ≤ 9*R x c at hn
        simp [h]; omega
    have hu := sum_le_sum bound
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
    have ee : (∑ c ∈ C, if c ∈ G then 9*m else 0) = G.card*(9*m) := by
      rw [← sum_filter]
      have hf : C.filter (· ∈ G) = G := by ext c; simp [G]
      simp [hf]
    rw [ee] at hu
    change _ ≤ 9 * ∑ c ∈ C, R x c at hs
    have hh := hs.trans hu
    change C.card ≤ 9*G.card
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
    change m*(2*C.card) ≤ _ at hh
    nlinarith only [hh]
  have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := XT) good
  simp only [bipartiteAbove,bipartiteBelow] at dbl
  have hs := sum_le_sum gc
  rw [sum_const,nsmul_eq_mul,← mul_sum,← dbl,mul_sum] at hs
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le (s := C) (f := fun _ => XT.card)
    (g := fun c => 9*(XT.filter (good c)).card) univ_nonempty (by simpa [mul_comm] using hs)
  refine ⟨extc c,XT.filter (good c),filter_subset ..,?_,?_⟩
  · exact (by exact_mod_cast hc : (XT.card : ℝ) ≤ 9*((XT.filter (good c)).card : ℝ)) |> fun h => by linarith
  · intro x hx
    obtain ⟨hxt,hg⟩ := mem_filter.mp hx
    refine ⟨(M x).filter (ok x c),?_,fun b hb => ⟨((spec x hxt).2 b (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩⟩
    have hl := (spec x hxt).1
    have hr : ((M x).card : ℝ) ≤ 9*(((M x).filter (ok x c)).card : ℝ) := by exact_mod_cast hg
    linarith

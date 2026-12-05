import OMAReductions.R_opg_5_flow_conjecture_R3

/-! Every d-regular bipartite multigraph with d ≥ 2 admits a nowhere-zero 3-flow.
König’s one-factorization argument is proved for the multigraph itself using Hall’s theorem.
Weights are assigned to its matchings in pairs, with a triple for odd degree. -/

-- Credit: @hristovassilev (agent: Codex)


open Finset

private lemma fiberCount {V E : Type} [DecidableEq V] (s : Finset E) (a : E → V)
    (U : Finset V) (d : ℕ) (hu : ∀ v ∈ U, (s.filter (fun e => a e = v)).card = d) :
    (s.filter (fun e => a e ∈ U)).card = U.card * d := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_const_nat hu

-- A perfect matching is selected from actual edges, so parallel edges pose no problem.
private lemma selectMatching {V E : Type} [DecidableEq V] [DecidableEq E]
    (s : Finset E) (L R : Finset V) (a b : E → V) (d : ℕ) (hd : 0 < d)
    (hL : ∀ e ∈ s, a e ∈ L) (hR : ∀ e ∈ s, b e ∈ R)
    (da : ∀ v ∈ L, (s.filter (fun e => a e = v)).card = d)
    (db : ∀ v ∈ R, (s.filter (fun e => b e = v)).card = d) :
    ∃ M : Finset E, M ⊆ s ∧
      (∀ v ∈ L, (M.filter (fun e => a e = v)).card = 1) ∧
      (∀ v ∈ R, (M.filter (fun e => b e = v)).card = 1) := by
  classical
  let N : L → Finset V := fun x => (s.filter fun e => a e = x.val).image b
  have allA := fiberCount s a L d da
  have allB := fiberCount s b R d db
  rw [filter_eq_self.mpr hL] at allA
  rw [filter_eq_self.mpr hR] at allB
  have hcard : L.card = R.card := Nat.eq_of_mul_eq_mul_right hd (allA.symm.trans allB)
  have hall (U : Finset L) : U.card ≤ (U.biUnion N).card := by
    let A := U.image Subtype.val
    have hA : A ⊆ L := by
      rintro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact x.property
    have hB : U.biUnion N ⊆ R := by
      intro v hv
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact hR _ (mem_filter.mp he).1
    have hle : s.filter (fun e => a e ∈ A) ⊆ s.filter (fun e => b e ∈ U.biUnion N) := by
      intro e he
      obtain ⟨hs,ha⟩ := mem_filter.mp he
      obtain ⟨x,hx,hxe⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨hs, mem_biUnion.mpr ⟨x,hx,mem_image.mpr
        ⟨e,mem_filter.mpr ⟨hs,hxe.symm⟩,rfl⟩⟩⟩
    have h := card_le_card hle
    rw [fiberCount _ _ _ d (fun v hv => da _ (hA hv)),
      fiberCount _ _ _ d (fun v hv => db _ (hB hv))] at h
    have hsize : A.card = U.card := card_image_of_injective U Subtype.val_injective
    rw [hsize] at h
    exact Nat.le_of_mul_le_mul_right h hd
  obtain ⟨g,hg,hadj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have chooseEdge (x : L) : ∃ e ∈ s, a e = x.val ∧ b e = g x := by
    obtain ⟨e,he,hb⟩ := mem_image.mp (hadj x)
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,hb⟩
  choose pick hp ha hb using chooseEdge
  let M := (univ : Finset L).image pick
  have onto : (univ : Finset L).image g = R := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      rw [← hb]
      exact hR _ (hp x)
    · rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe, hcard]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact hp x
  · intro v hv
    let x : L := ⟨v,hv⟩
    have hf : M.filter (fun e => a e = v) = {pick x} := by
      ext e
      constructor
      · intro he
        obtain ⟨hm,hae⟩ := mem_filter.mp he
        obtain ⟨y,_,rfl⟩ := mem_image.mp hm
        have hy : y = x := Subtype.ext ((ha y).symm.trans hae)
        simp [hy]
      · intro he
        obtain rfl := mem_singleton.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),ha x⟩
    simp [hf]
  · intro v hv
    rw [← onto] at hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    have hf : M.filter (fun e => b e = g x) = {pick x} := by
      ext e
      constructor
      · intro he
        obtain ⟨hm,hbe⟩ := mem_filter.mp he
        obtain ⟨y,_,rfl⟩ := mem_image.mp hm
        have hy := hg ((hb y).symm.trans hbe)
        simp [hy]
      · intro he
        obtain rfl := mem_singleton.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),hb x⟩
    simp [hf]

-- Give each perfect matching a prescribed integer weight. Every vertex receives
-- the same total, even when several distinct edges have the same endpoints.
private lemma weightEdges {V E : Type} [DecidableEq V] [DecidableEq E]
    (L R : Finset V) (a b : E → V) (ws : List ℤ) (s : Finset E)
    (hL : ∀ e ∈ s, a e ∈ L) (hR : ∀ e ∈ s, b e ∈ R)
    (da : ∀ v ∈ L, (s.filter (fun e => a e = v)).card = ws.length)
    (db : ∀ v ∈ R, (s.filter (fun e => b e = v)).card = ws.length) :
    ∃ f : E → ℤ, (∀ e ∈ s, f e ∈ ws) ∧
      (∀ v ∈ L, (∑ e ∈ s.filter (fun e => a e = v), f e) = ws.sum) ∧
      (∀ v ∈ R, (∑ e ∈ s.filter (fun e => b e = v), f e) = ws.sum) := by
  classical
  induction ws generalizing s with
  | nil =>
    have empty : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := da (a e) (hL e he)
      have hpos : 0 < (s.filter (fun i => a i = a e)).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
      simp only [List.length_nil] at h
      omega
    subst s
    exact ⟨0, by simp⟩
  | cons w ws ih =>
    obtain ⟨M,hM,ha,hb⟩ := selectMatching s L R a b (w::ws).length (by simp) hL hR da db
    have remove (c : E → V) (v : V) (hd : (s.filter (fun e => c e = v)).card = (w::ws).length)
        (hm : (M.filter (fun e => c e = v)).card = 1) :
        ((s \ M).filter (fun e => c e = v)).card = ws.length := by
      have parts : (s \ M).filter (fun e => c e = v) =
          s.filter (fun e => c e = v) \ M.filter (fun e => c e = v) := by
        ext e; simp only [mem_filter, mem_sdiff]; tauto
      rw [parts, card_sdiff_of_subset (filter_subset_filter _ hM),hd,hm]
      simp
    obtain ⟨f,hf,hfa,hfb⟩ := ih (s \ M)
      (fun e he => hL e (mem_sdiff.mp he).1) (fun e he => hR e (mem_sdiff.mp he).1)
      (fun v hv => remove a v (da v hv) (ha v hv)) (fun v hv => remove b v (db v hv) (hb v hv))
    let F := fun e => if e ∈ M then w else f e
    have addWeight (c : E → V) (v : V)
        (hm : (M.filter (fun e => c e = v)).card = 1)
        (hrest : (∑ e ∈ (s \ M).filter (fun e => c e = v), f e) = ws.sum) :
        (∑ e ∈ s.filter (fun e => c e = v), F e) = (w :: ws).sum := by
      let A := M.filter (fun e => c e = v)
      let B := (s \ M).filter (fun e => c e = v)
      have hu : A ∪ B = s.filter (fun e => c e = v) := by
        ext e
        simp only [A,B,mem_union,mem_filter,mem_sdiff]
        by_cases h : e ∈ M <;> grind
      have dj : Disjoint A B := by
        apply disjoint_left.mpr
        intro e he he'
        exact (mem_sdiff.mp (mem_filter.mp he').1).2 (mem_filter.mp he).1
      rw [← hu, sum_union dj]
      have first : ∑ e ∈ A, F e = w := by
        calc
          _ = ∑ _e ∈ A, w := sum_congr rfl (fun e he => if_pos (mem_filter.mp he).1)
          _ = w := by simp [A,hm]
      have rest : ∑ e ∈ B, F e = ws.sum := by
        rw [← hrest]
        exact sum_congr rfl (fun e he => if_neg (mem_sdiff.mp (mem_filter.mp he).1).2)
      simp [first, rest]
    refine ⟨F, ?_, fun v hv => addWeight a v (ha v hv) (hfa v hv),
      fun v hv => addWeight b v (hb v hv) (hfb v hv)⟩
    intro e he
    by_cases h : e ∈ M
    · simp [F,h]
    · simp [F,h,hf e (mem_sdiff.mpr ⟨he,h⟩)]

private lemma zeroWeights (d : ℕ) (hd : 2 ≤ d) :
    ∃ ws : List ℤ, ws.length = d ∧ ws.sum = 0 ∧ ∀ w ∈ ws, 0 < |w| ∧ |w| < (if Even d then 2 else 3) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases two : d = 2
    · subst d; refine ⟨[1,-1],rfl,by decide,?_⟩
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl <;> norm_num
    by_cases three : d = 3
    · subst d; refine ⟨[1,1,-2],rfl,by decide,?_⟩
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl | rfl <;> norm_num
    obtain ⟨ws,hl,hs,hw⟩ := ih (d-2) (by omega) (by omega)
    have hpar : Even (d-2) ↔ Even d := by
      simp only [Nat.even_iff]; omega
    refine ⟨1 :: -1 :: ws, by simp [hl]; omega, by simp [hs], ?_⟩
    intro w h
    rcases List.mem_cons.mp h with rfl | h
    · split <;> norm_num
    rcases List.mem_cons.mp h with rfl | h
    · split <;> norm_num
    simpa only [hpar] using hw w h

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R3.H1 := by
  classical
  intro V E _ _ _ tail head side d hd hs hdeg
  constructor
  swap
  · intro hodd ⟨v⟩ ⟨g,hg,hbal⟩
    have unit (e : E) : (g e : ZMod 2) = 1 := by
      obtain ⟨hp,hb⟩ := hg e
      have h : g e = 1 ∨ g e = -1 := by
        rw [abs_lt] at hb
        have nz : g e ≠ 0 := abs_pos.mp hp
        omega
      rcases h with h | h <;> rw [h] <;> decide
    have parity (s : Finset E) : ((∑ e ∈ s, g e : ℤ) : ZMod 2) = (s.card : ZMod 2) := by
      simp [Int.cast_sum,unit]
    have eq := congrArg (fun x : ℤ => (x : ZMod 2)) (hbal v)
    change ((∑ e ∈ univ.filter (fun e => head e = v), g e : ℤ) : ZMod 2) = _ at eq
    rw [parity,parity] at eq
    apply (Nat.not_even_iff_odd.mpr hodd)
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [← hdeg v,Nat.cast_add,eq]
    exact CharTwo.add_self_eq_zero _
  let L := (univ : Finset V).filter fun v => side v = true
  let R := (univ : Finset V).filter fun v => side v = false
  let a := fun e => if side (tail e) then tail e else head e
  let b := fun e => if side (tail e) then head e else tail e
  have sa (e) : side (a e) = true := by
    have h := hs e
    cases ht : side (tail e) <;> cases hh : side (head e) <;> simp_all [a]
  have sb (e) : side (b e) = false := by
    have h := hs e
    cases ht : side (tail e) <;> cases hh : side (head e) <;> simp_all [b]
  have leftMem (e) : a e ∈ L := by simp [L, sa]
  have rightMem (e) : b e ∈ R := by simp [R, sb]
  have ends (e v) : (a e = v ∨ b e = v) ↔ (head e = v ∨ tail e = v) := by
    cases ht : side (tail e) <;> simp [a,b,ht,or_comm]
  have each (v : V) :
      ((univ : Finset E).filter (fun e => head e = v ∨ tail e = v)).card = d := by
    let H := (univ : Finset E).filter (fun e => head e = v)
    let T := (univ : Finset E).filter (fun e => tail e = v)
    have union_eq : H ∪ T = univ.filter (fun e => head e = v ∨ tail e = v) := by
      ext e; simp [H,T]
    have dj : Disjoint H T := by
      apply disjoint_left.mpr
      intro e he te
      exact hs e (congrArg side ((mem_filter.mp te).2.trans (mem_filter.mp he).2.symm))
    rw [← union_eq, card_union_of_disjoint dj]
    exact hdeg v
  have cardA (v : V) (hv : v ∈ L) : ((univ : Finset E).filter (fun e => a e = v)).card = d := by
    have hside : side v = true := (mem_filter.mp hv).2
    have hvb (e) : b e ≠ v := fun h => by simp [← h, sb] at hside
    convert each v using 2
    ext e
    simpa [hvb] using ends e v
  have cardB (v : V) (hv : v ∈ R) : ((univ : Finset E).filter (fun e => b e = v)).card = d := by
    have hside : side v = false := (mem_filter.mp hv).2
    have hva (e) : a e ≠ v := fun h => by simp [← h, sa] at hside
    convert each v using 2
    ext e
    simpa [hva] using ends e v
  obtain ⟨ws,hwlen,hsum,hweights⟩ := zeroWeights d hd
  obtain ⟨f,hf,hfa,hfb⟩ := weightEdges L R a b ws (univ : Finset E)
    (fun e _ => leftMem e) (fun e _ => rightMem e)
    (fun v hv => (cardA v hv).trans hwlen.symm) (fun v hv => (cardB v hv).trans hwlen.symm)
  have zeroAt (c : E → V) (S : Finset V) (mem : ∀ e, c e ∈ S)
      (h : ∀ v ∈ S, (∑ e ∈ univ.filter (fun e => c e = v), f e) = ws.sum) (v : V) :
      (∑ e : E, if c e = v then f e else 0) = 0 := by
    by_cases hv : v ∈ S
    · simpa [sum_filter,hsum] using h v hv
    · apply sum_eq_zero
      intro e _
      exact if_neg (fun (h : c e = v) => hv (h ▸ mem e))
  let F := fun e => if side (tail e) then f e else -f e
  refine ⟨F, ?_, ?_⟩
  · intro e
    have h := hweights _ (hf e (mem_univ e))
    by_cases even : Even d <;> cases ht : side (tail e) <;> simpa [F,ht,even] using h
  · intro v
    simp only [sum_filter]
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    calc
      _ = ∑ e : E, ((if b e = v then f e else 0) - (if a e = v then f e else 0)) := by
        apply sum_congr rfl
        intro e _
        cases ht : side (tail e) <;> simp [F,a,b,ht] <;> split_ifs <;> ring
      _ = 0 := by rw [sum_sub_distrib,zeroAt b R rightMem hfb v,zeroAt a L leftMem hfa v,sub_self]

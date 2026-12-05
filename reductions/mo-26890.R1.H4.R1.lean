import OMAReductions.R_mo_26890_R1

/-! RESEARCH ATTEMPT (local): clique demand routing. -/
namespace OMA.R_mo_26890_R1_H4_R1

open SimpleGraph
open scoped BigOperators Sym2

variable {V I : Type*} [DecidableEq V] [DecidableEq I]
variable (G : SimpleGraph V)

private theorem oneRoute (S : Finset V)
    (clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (x y v : V) (hx : x ∈ S) (hy : y ∈ S) (hv : v ∈ S) :
    ∃ p : G.Walk x y, p.IsTrail ∧ (∀ z ∈ p.support, z ∈ S) ∧
      ∀ e ∈ p.edges, v ∈ e := by
  by_cases hxy : x = y
  · subst y
    exact ⟨Walk.nil, by simp, by simpa using hx, by simp⟩
  by_cases hxv : x = v
  · subst v
    let p : G.Walk x y := .cons (clique x hx y hy hxy) .nil
    refine ⟨p, by simp [p, Walk.isTrail_def], ?_, ?_⟩
    · intro z hz
      simp [p] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · intro e he
      simp [p] at he
      subst e
      exact Sym2.mem_mk_left _ _
  by_cases hyv : y = v
  · subst v
    let p : G.Walk x y := .cons (clique x hx y hy hxy) .nil
    refine ⟨p, by simp [p, Walk.isTrail_def], ?_, ?_⟩
    · intro z hz
      simp [p] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · intro e he
      simp [p] at he
      subst e
      exact Sym2.mem_mk_right _ _
  let p : G.Walk x y :=
    .cons (clique x hx v hv hxv) (.cons (clique v hv y hy (Ne.symm hyv)) .nil)
  refine ⟨p, by simp [p, Walk.isTrail_def, hxy, hxv], ?_, ?_⟩
  · intro z hz
    simp [p] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hv
    · exact hy
  · intro e he
    simp [p] at he
    rcases he with rfl | rfl
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _

omit [DecidableEq I] in
private theorem sumIncidence (S : Finset V) (D : Finset I) (f : I → V)
    (hf : ∀ i ∈ D, f i ∈ S) :
    (∑ v ∈ S, (D.filter fun i => f i = v).card) = D.card := by
  classical
  calc
    _ = ∑ v ∈ S, ∑ i ∈ D, if f i = v then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ i ∈ D, ∑ v ∈ S, if f i = v then 1 else 0 := Finset.sum_comm
    _ = D.card := by
      calc
        _ = ∑ i ∈ D, (1 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Finset.sum_eq_single (f i)]
          · simp
          · intro v hv hne
            simp [Ne.symm hne]
          · intro hn
            exact False.elim (hn (hf i hi))
        _ = _ := by simp

omit [DecidableEq I] in
private theorem lowIncidence (S : Finset V) (D : Finset I) (a b : I → V)
    (ha : ∀ i ∈ D, a i ∈ S) (hb : ∀ i ∈ D, b i ∈ S) (hsize : D.card < S.card) :
    ∃ v ∈ S, (D.filter fun i => a i = v).card + (D.filter fun i => b i = v).card ≤ 1 := by
  classical
  have hs : (∑ v ∈ S, ((D.filter fun i => a i = v).card +
      (D.filter fun i => b i = v).card)) = D.card + D.card := by
    rw [Finset.sum_add_distrib, sumIncidence S D a ha, sumIncidence S D b hb]
  by_contra! h
  have hle : (∑ v ∈ S, (2 : ℕ)) ≤ ∑ v ∈ S, ((D.filter fun i => a i = v).card +
      (D.filter fun i => b i = v).card) := by
    apply Finset.sum_le_sum
    intro v hv
    have := h v hv
    omega
  rw [hs] at hle
  simp at hle
  omega

private theorem onlyIncidence (D : Finset I) (a b : I → V) (v : V)
    (hlow : (D.filter fun i => a i = v).card + (D.filter fun i => b i = v).card ≤ 1)
    (i j : I) (hi : i ∈ D) (hj : j ∈ D)
    (hiv : a i = v ∨ b i = v) (hjv : a j = v ∨ b j = v) : i = j := by
  classical
  rcases hiv with hiA | hiB <;> rcases hjv with hjA | hjB
  · exact Finset.card_le_one.mp (by omega : (D.filter fun i => a i = v).card ≤ 1)
      i (Finset.mem_filter.mpr ⟨hi, hiA⟩) j (Finset.mem_filter.mpr ⟨hj,hjA⟩)
  · have h1 := Finset.card_pos.mpr (show (D.filter fun i => a i = v).Nonempty from
        ⟨i, Finset.mem_filter.mpr ⟨hi, hiA⟩⟩)
    have h2 := Finset.card_pos.mpr (show (D.filter fun i => b i = v).Nonempty from
        ⟨j, Finset.mem_filter.mpr ⟨hj, hjB⟩⟩)
    omega
  · have h1 := Finset.card_pos.mpr (show (D.filter fun i => a i = v).Nonempty from
        ⟨j, Finset.mem_filter.mpr ⟨hj, hjA⟩⟩)
    have h2 := Finset.card_pos.mpr (show (D.filter fun i => b i = v).Nonempty from
        ⟨i, Finset.mem_filter.mpr ⟨hi, hiB⟩⟩)
    omega
  · exact Finset.card_le_one.mp (by omega : (D.filter fun i => b i = v).card ≤ 1)
      i (Finset.mem_filter.mpr ⟨hi, hiB⟩) j (Finset.mem_filter.mpr ⟨hj,hjB⟩)

/-- Any at most |S|-1 demands in a clique S have pairwise edge-disjoint trails
supported in S, with repetitions of demand pairs allowed. -/
theorem cliqueRouting (S : Finset V) (D : Finset I) (a b : I → V)
    (clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (ha : ∀ i ∈ D, a i ∈ S) (hb : ∀ i ∈ D, b i ∈ S) (hsize : D.card < S.card) :
    ∃ path : ∀ i : D, G.Walk (a i.val) (b i.val),
      (∀ i, (path i).IsTrail) ∧
      (∀ i v, v ∈ (path i).support → v ∈ S) ∧
      ∀ i j, i ≠ j → ∀ e, e ∈ (path i).edges → e ∉ (path j).edges := by
  classical
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    by_cases hD : D.Nonempty
    · obtain ⟨v,hv,hlow⟩ := lowIncidence S D a b ha hb hsize
      obtain ⟨d,hd,avoid⟩ : ∃ d ∈ D, ∀ i ∈ D, i ≠ d → a i ≠ v ∧ b i ≠ v := by
        by_cases h : ∃ i ∈ D, a i = v ∨ b i = v
        · obtain ⟨d,hd,hinc⟩ := h
          refine ⟨d,hd, ?_⟩
          intro i hi hne
          constructor
          · intro hv'
            exact hne (onlyIncidence D a b v hlow i d hi hd (Or.inl hv') hinc)
          · intro hv'
            exact hne (onlyIncidence D a b v hlow i d hi hd (Or.inr hv') hinc)
        · obtain ⟨d,hd⟩ := hD
          refine ⟨d,hd, ?_⟩
          intro i hi _
          exact ⟨fun hi' => h ⟨i,hi,Or.inl hi'⟩, fun hi' => h ⟨i,hi,Or.inr hi'⟩⟩
      have hsize' : (D.erase d).card < (S.erase v).card := by
        rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hv]
        have hp := Finset.card_pos.mpr hD
        omega
      have ha' : ∀ i ∈ D.erase d, a i ∈ S.erase v := by
        intro i hi
        have ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨(avoid i hm hne).1,ha i hm⟩
      have hb' : ∀ i ∈ D.erase d, b i ∈ S.erase v := by
        intro i hi
        have ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨(avoid i hm hne).2,hb i hm⟩
      obtain ⟨P,Pt,Pi,Pd⟩ := ih (S.erase v) (Finset.erase_ssubset hv) (D.erase d)
        (fun x hx y hy hne => clique x (Finset.mem_of_mem_erase hx)
          y (Finset.mem_of_mem_erase hy) hne) ha' hb' hsize'
      obtain ⟨p,hpt,hpin,hpv⟩ := oneRoute G S clique (a d) (b d) v (ha d hd) (hb d hd) hv
      let root : D := ⟨d,hd⟩
      have sub (i : D) (hi : i ≠ root) : i.val ∈ D.erase d :=
        Finset.mem_erase.mpr ⟨fun heq => hi (Subtype.ext heq),i.property⟩
      let paths : ∀ i : D, G.Walk (a i.val) (b i.val) := fun i =>
        if hi : i = root then by subst i; exact p
        else P ⟨i.val,sub i hi⟩
      have hroot : paths root = p := by simp [paths]
      have hsub (i : D) (hi : i ≠ root) : paths i = P ⟨i.val,sub i hi⟩ := by
        simp [paths,hi]
      refine ⟨paths, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = root
        · subst i
          rw [hroot]
          exact hpt
        · rw [hsub i hi]
          exact Pt _
      · intro i z hz
        by_cases hi : i = root
        · subst i
          rw [hroot] at hz
          exact hpin z hz
        · rw [hsub i hi] at hz
          exact Finset.mem_of_mem_erase (Pi _ z hz)
      · intro i j hij e he hf
        by_cases hi : i = root
        · subst i
          rw [hroot] at he
          rw [hsub j (Ne.symm hij)] at hf
          have hmem := Pi _ v (Walk.mem_support_of_mem_edges hf (hpv e he))
          exact (Finset.notMem_erase v S) hmem
        · by_cases hj : j = root
          · subst j
            rw [hroot] at hf
            rw [hsub i hij] at he
            have hmem := Pi _ v (Walk.mem_support_of_mem_edges he (hpv e hf))
            exact (Finset.notMem_erase v S) hmem
          · rw [hsub i hi] at he
            rw [hsub j hj] at hf
            exact Pd _ _ (fun h => hij (Subtype.ext (congrArg (fun z : D.erase d => z.val) h))) e he hf
    · have he : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      subst D
      refine ⟨fun i => False.elim (Finset.notMem_empty _ i.property), ?_, ?_, ?_⟩ <;>
        intro i <;> exact False.elim (Finset.notMem_empty _ i.property)

omit [DecidableEq V] in
private theorem edgeHasVertex (e : Sym2 V) : ∃ v, v ∈ e :=
  e.ind (fun x y => ⟨x, Sym2.mem_mk_left x y⟩)

omit [DecidableEq V] in
private theorem disjointBlocks {A B : Finset V} (hd : Disjoint A B)
    {x y u v : V} (p : G.Walk x y) (q : G.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ A) (hq : ∀ z ∈ q.support, z ∈ B) :
    p.edges.Disjoint q.edges := by
  rw [List.disjoint_left]
  intro e he hf
  obtain ⟨z,hz⟩ := edgeHasVertex e
  exact (Finset.disjoint_left.mp hd)
    (hp z (Walk.mem_support_of_mem_edges he hz))
    (hq z (Walk.mem_support_of_mem_edges hf hz))

private theorem stitch {A B : Finset V} (hd : Disjoint A B)
    {x y u v : V} (p : G.Walk x y) (q : G.Walk u v)
    (hp : p.IsTrail) (hq : q.IsTrail)
    (hsP : ∀ z ∈ p.support, z ∈ A) (hsQ : ∀ z ∈ q.support, z ∈ B)
    (hy : y ∈ A) (hu : u ∈ B) (hyu : G.Adj y u) :
    ∃ r : G.Walk x v, r.IsTrail ∧
      ∀ e ∈ r.edges, e ∈ p.edges ∨ e ∈ q.edges ∨ e = s(y,u) := by
  refine ⟨p.append (.cons hyu q), ?_, ?_⟩
  · rw [Walk.isTrail_append]
    refine ⟨hp, hq.cons hyu ?_, ?_⟩
    · intro he
      exact (Finset.disjoint_left.mp hd) hy
        (hsQ y (q.fst_mem_support_of_mem_edges he))
    · rw [List.disjoint_left]
      intro e he hf
      simp only [Walk.edges_cons,List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact (Finset.disjoint_left.mp hd)
          (hsP u (p.snd_mem_support_of_mem_edges he)) hu
      · exact List.disjoint_left.mp (disjointBlocks G hd p q hsP hsQ) he hf
  · intro e he
    simp only [Walk.edges_append,Walk.edges_cons,List.mem_append,List.mem_cons] at he
    rcases he with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

variable [Fintype I]

/-- Route a whole family of demands in two cliques, using a distinct crossing
edge for each demand that crosses the partition. -/
theorem twoCliqueRoutes (A B : Finset V) (disj : Disjoint A B)
    (part : ∀ x : V, x ∈ A ∨ x ∈ B)
    (cliqueA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (cliqueB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (hsizeA : Fintype.card I < A.card) (hsizeB : Fintype.card I < B.card)
    (a b ca cb : I → V) (hca : ∀ i, ca i ∈ A) (hcb : ∀ i, cb i ∈ B)
    (cross : ∀ i, G.Adj (ca i) (cb i))
    (cinj : Function.Injective (fun i => s(ca i,cb i))) :
    ∃ p : ∀ i, G.Walk (a i) (b i),
      (∀ i, (p i).IsTrail) ∧
      ∀ i j, i ≠ j → ∀ e, e ∈ (p i).edges → e ∉ (p j).edges := by
  classical
  let aA : I → V := fun i => if a i ∈ A then a i else ca i
  let bA : I → V := fun i => if b i ∈ A then b i else ca i
  let aB : I → V := fun i => if a i ∈ A then cb i else a i
  let bB : I → V := fun i => if b i ∈ A then cb i else b i
  have haA : ∀ i ∈ (Finset.univ : Finset I), aA i ∈ A := by
    intro i _
    dsimp only [aA]
    split_ifs with h
    · exact h
    · exact hca i
  have hbA : ∀ i ∈ (Finset.univ : Finset I), bA i ∈ A := by
    intro i _
    dsimp only [bA]
    split_ifs with h
    · exact h
    · exact hca i
  have haB : ∀ i ∈ (Finset.univ : Finset I), aB i ∈ B := by
    intro i _
    dsimp only [aB]
    split_ifs with h
    · exact hcb i
    · exact (part _).resolve_left h
  have hbB : ∀ i ∈ (Finset.univ : Finset I), bB i ∈ B := by
    intro i _
    dsimp only [bB]
    split_ifs with h
    · exact hcb i
    · exact (part _).resolve_left h
  obtain ⟨RA,RAt,RAi,RAd⟩ := cliqueRouting G A Finset.univ aA bA cliqueA haA hbA (by simpa using hsizeA)
  obtain ⟨RB,RBt,RBi,RBd⟩ := cliqueRouting G B Finset.univ aB bB cliqueB haB hbB (by simpa using hsizeB)
  let pa : ∀ i, G.Walk (aA i) (bA i) := fun i => RA ⟨i,Finset.mem_univ i⟩
  let pb : ∀ i, G.Walk (aB i) (bB i) := fun i => RB ⟨i,Finset.mem_univ i⟩
  have ta (i : I) : (pa i).IsTrail := RAt _
  have tb (i : I) : (pb i).IsTrail := RBt _
  have ina (i : I) : ∀ z ∈ (pa i).support, z ∈ A := RAi _
  have inb (i : I) : ∀ z ∈ (pb i).support, z ∈ B := RBi _
  have build (i : I) : ∃ r : G.Walk (a i) (b i), r.IsTrail ∧
      ∀ e ∈ r.edges, e ∈ (pa i).edges ∨ e ∈ (pb i).edges ∨ e = s(ca i,cb i) := by
    by_cases hx : a i ∈ A
    · by_cases hy : b i ∈ A
      · let r := (pa i).copy (show aA i = a i by simp [aA,hx])
          (show bA i = b i by simp [bA,hy])
        refine ⟨r, by simpa [r] using ta i, ?_⟩
        intro e he
        exact Or.inl (by simpa [r] using he)
      · let p := (pa i).copy (show aA i = a i by simp [aA,hx])
          (show bA i = ca i by simp [bA,hy])
        let q := (pb i).copy (show aB i = cb i by simp [aB,hx])
          (show bB i = b i by simp [bB,hy])
        obtain ⟨r,hrt,hre⟩ := stitch G disj p q
          (by simpa [p] using ta i) (by simpa [q] using tb i)
          (by simpa [p] using ina i) (by simpa [q] using inb i)
          (hca i) (hcb i) (cross i)
        exact ⟨r,hrt,by simpa [p,q] using hre⟩
    · by_cases hy : b i ∈ A
      · let p := (pb i).copy (show aB i = a i by simp [aB,hx])
          (show bB i = cb i by simp [bB,hy])
        let q := (pa i).copy (show aA i = ca i by simp [aA,hx])
          (show bA i = b i by simp [bA,hy])
        obtain ⟨r,hrt,hre⟩ := stitch G disj.symm p q
          (by simpa [p] using tb i) (by simpa [q] using ta i)
          (by simpa [p] using inb i) (by simpa [q] using ina i)
          (hcb i) (hca i) (cross i).symm
        refine ⟨r,hrt,?_⟩
        intro e he
        rcases hre e he with hb | ha | hcross
        · exact Or.inr (Or.inl (by simpa [p] using hb))
        · exact Or.inl (by simpa [q] using ha)
        · exact Or.inr (Or.inr (hcross.trans Sym2.eq_swap))
      · let r := (pb i).copy (show aB i = a i by simp [aB,hx])
          (show bB i = b i by simp [bB,hy])
        refine ⟨r, by simpa [r] using tb i, ?_⟩
        intro e he
        exact Or.inr (Or.inl (by simpa [r] using he))
  choose p hp using build
  refine ⟨p,fun i => (hp i).1,?_⟩
  have noA (i j : I) : s(ca j,cb j) ∉ (pa i).edges := by
    intro he
    exact (Finset.disjoint_left.mp disj)
      (ina i _ ((pa i).snd_mem_support_of_mem_edges he)) (hcb j)
  have noB (i j : I) : s(ca j,cb j) ∉ (pb i).edges := by
    intro he
    exact (Finset.disjoint_left.mp disj) (hca j)
      (inb i _ ((pb i).fst_mem_support_of_mem_edges he))
  intro i j hij e he hf
  rcases (hp i).2 e he with hiA | hiB | hiC <;> rcases (hp j).2 e hf with hjA | hjB | hjC
  · exact RAd _ _ (fun h => hij (congrArg (fun x : (Finset.univ : Finset I) => x.val) h)) e hiA hjA
  · exact List.disjoint_left.mp (disjointBlocks G disj (pa i) (pb j) (ina i) (inb j)) hiA hjB
  · exact noA i j (hjC ▸ hiA)
  · exact List.disjoint_left.mp (disjointBlocks G disj.symm (pb i) (pa j) (inb i) (ina j)) hiB hjA
  · exact RBd _ _ (fun h => hij (congrArg (fun x : (Finset.univ : Finset I) => x.val) h)) e hiB hjB
  · exact noB i j (hjC ▸ hiB)
  · exact noA j i (hiC ▸ hjA)
  · exact noB j i (hiC ▸ hjB)
  · exact hij (cinj (hiC.symm.trans hjC))

omit [DecidableEq I] [Fintype I] in
private theorem joinRoutes (k : ℕ) (t : Fin (k+1) → V) (ht : Function.Injective t)
    (p : ∀ i : Fin k, G.Walk (t i.castSucc) (t i.succ))
    (htrail : ∀ i, (p i).IsTrail)
    (hdis : ∀ i j, i ≠ j → ∀ e, e ∈ (p i).edges → e ∉ (p j).edges) :
    ∃ r : G.Walk (t 0) (t (Fin.last k)), r.IsTrail ∧ (List.ofFn t).Sublist r.support ∧
      ∀ e ∈ r.edges, ∃ i, e ∈ (p i).edges := by
  induction k with
  | zero => exact ⟨.nil, by simp, by simp, by simp⟩
  | succ k ih =>
    let tail : Fin (k+1) → V := fun i => t i.succ
    have htail : Function.Injective tail := fun _ _ h => Fin.succ_injective _ (ht h)
    let pt : ∀ i : Fin k, G.Walk (tail i.castSucc) (tail i.succ) := fun i => p i.succ
    obtain ⟨q,hqt,hql,hqe⟩ := ih tail htail pt (fun i => htrail i.succ)
      (fun i j hne e hi hj => hdis i.succ j.succ
        (fun h => hne (Fin.succ_injective _ h)) e hi hj)
    have hza : t ((0 : Fin (k+1)).castSucc) = t 0 := congrArg t (Fin.ext rfl)
    have hzb : t ((0 : Fin (k+1)).succ) = tail 0 := rfl
    let pzero : G.Walk (t 0) (tail 0) := (p 0).copy hza hzb
    let qq : G.Walk (tail 0) (t (Fin.last (k+1))) :=
      q.copy rfl (congrArg t (Fin.ext rfl))
    let r : G.Walk (t 0) (t (Fin.last (k+1))) := pzero.append qq
    refine ⟨r, ?_, ?_, ?_⟩
    · change (pzero.append qq).IsTrail
      apply (Walk.isTrail_append pzero qq).mpr
      refine ⟨(Walk.isTrail_copy (p 0) hza hzb).mpr (htrail 0),by simpa [qq] using hqt,?_⟩
      rw [List.disjoint_left]
      intro e he hf
      have he0 : e ∈ (p 0).edges := by
        have hcopy : pzero.edges = (p 0).edges := Walk.edges_copy (p 0) hza hzb
        rwa [hcopy] at he
      have hfq : e ∈ q.edges := by simpa [qq] using hf
      obtain ⟨i,hi⟩ := hqe e hfq
      exact hdis 0 i.succ (fun h => Fin.succ_ne_zero i h.symm) e he0 hi
    · change (List.ofFn t).Sublist (pzero.append qq).support
      rw [Walk.support_append_eq_support_dropLast_append]
      have hnn : ¬ pzero.Nil := by
        intro h
        have he := ht h.eq
        have he' := congrArg Fin.val he
        simp at he'
      have hstart : List.Sublist [t 0] pzero.support.dropLast := by
        rw [← Walk.support_dropLast hnn]
        exact List.singleton_sublist.mpr (Walk.start_mem_support _)
      have hql' : (List.ofFn tail).Sublist qq.support := by simpa [qq] using hql
      rw [List.ofFn_succ]
      exact hstart.append hql'
    · intro e he
      simp only [r,Walk.edges_append,List.mem_append,pzero,qq,Walk.edges_copy] at he
      rcases he with he | he
      · exact ⟨0,he⟩
      · obtain ⟨i,hi⟩ := hqe e he
        exact ⟨i.succ,hi⟩

/-- In two cliques of size at least k+1, joined by k distinct available
crossing edges, every k-transition terminal order is realizable. -/
theorem twoCliqueOrdered (k : ℕ) (A B : Finset V) (disj : Disjoint A B)
    (part : ∀ x : V, x ∈ A ∨ x ∈ B)
    (cliqueA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (cliqueB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (hsizeA : k < A.card) (hsizeB : k < B.card)
    (ca cb : Fin k → V) (hca : ∀ i, ca i ∈ A) (hcb : ∀ i, cb i ∈ B)
    (cross : ∀ i, G.Adj (ca i) (cb i))
    (cinj : Function.Injective (fun i => s(ca i,cb i)))
    (t : Fin (k+1) ↪ V) :
    ∃ (a b : V) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support := by
  obtain ⟨p,hp,hd⟩ := twoCliqueRoutes G A B disj part cliqueA cliqueB
    (I := Fin k) (by simpa using hsizeA) (by simpa using hsizeB)
    (fun i => t i.castSucc) (fun i => t i.succ) ca cb hca hcb cross cinj
  obtain ⟨r,hr,hs,_⟩ := joinRoutes G k t t.injective p hp hd
  exact ⟨_,_,r,hr,hs⟩

omit [DecidableEq I] [Fintype I] in
theorem crossFromConnectivity (k : ℕ) (A B : Finset V)
    (part : ∀ x : V, x ∈ A ∨ x ∈ B) (disj : Disjoint A B)
    (hnA : A.Nonempty) (hnB : B.Nonempty) (hc : G.IsEdgeConnected k) :
    ∃ ca cb : Fin k → V, (∀ i, ca i ∈ A) ∧ (∀ i, cb i ∈ B) ∧
      (∀ i, G.Adj (ca i) (cb i)) ∧ Function.Injective (fun i => s(ca i,cb i)) := by
  classical
  let E := (A.product B).filter (fun z => G.Adj z.1 z.2)
  have hcard : k ≤ E.card := by
    by_contra! hlt
    let C : Finset (Sym2 V) := E.image (fun z => s(z.1,z.2))
    have hcle : C.card ≤ E.card := Finset.card_image_le
    have hC : (C : Set (Sym2 V)).encard < k := by
      have hn : C.card < k := hcle.trans_lt hlt
      simpa using (show (C.card : ℕ∞) < (k : ℕ∞) by exact_mod_cast hn)
    obtain ⟨u,hu⟩ := hnA
    obtain ⟨v,hv⟩ := hnB
    obtain ⟨p⟩ := hc u v hC
    have stays : ∀ {x y : V}, (G.deleteEdges (C : Set (Sym2 V))).Walk x y → x ∈ A → y ∈ A := by
      intro x y w
      induction w with
      | nil => exact id
      | @cons x y z h w ih =>
        intro hx
        apply ih
        by_contra hy
        have hyB := (part y).resolve_left hy
        have hh : G.Adj x y ∧ s(x,y) ∉ (C : Set (Sym2 V)) :=
          (SimpleGraph.deleteEdges_adj.mp h)
        apply hh.2
        change s(x,y) ∈ C
        exact Finset.mem_image.mpr ⟨(x,y),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hyB⟩,hh.1⟩,rfl⟩
    exact (Finset.disjoint_left.mp disj) (stays p hu) hv
  let e := Fintype.equivFin E
  let f : Fin k ↪ E := ⟨fun i => e.symm (Fin.castLE (by simpa using hcard) i),
    fun _ _ h => Fin.castLE_injective _ (e.symm.injective h)⟩
  let ca : Fin k → V := fun i => (f i).val.1
  let cb : Fin k → V := fun i => (f i).val.2
  have hca (i : Fin k) : ca i ∈ A :=
    (Finset.mem_product.mp (Finset.mem_filter.mp (f i).property).1).1
  have hcb (i : Fin k) : cb i ∈ B :=
    (Finset.mem_product.mp (Finset.mem_filter.mp (f i).property).1).2
  have hadj (i : Fin k) : G.Adj (ca i) (cb i) :=
    (Finset.mem_filter.mp (f i).property).2
  refine ⟨ca,cb,hca,hcb,hadj,?_⟩
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact f.injective (Subtype.ext (Prod.ext ha hb))
  · exact False.elim ((Finset.disjoint_left.mp disj) (ha ▸ hca i) (hcb j))

/-- The two-clique family is fully ordered, with no parity or distance restrictions. -/
def H1 : Prop :=
  ∀ k n : ℕ, ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k →
    (∃ A B : Finset (Fin n), Disjoint A B ∧
        (∀ x : Fin n, x ∈ A ∨ x ∈ B) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧ k < A.card ∧ k < B.card) → ∀ t : Fin (k+1) ↪ Fin n,
      ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

theorem twoCliqueCase : H1 := by
  classical
  intro k n G hc hp t
  obtain ⟨A,B,hd,hpart,hA,hB,hsA,hsB⟩ := hp
  obtain ⟨ca,cb,hca,hcb,hcross,hinj⟩ :=
    crossFromConnectivity G k A B hpart hd
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hc
  exact twoCliqueOrdered G k A B hd hpart hA hB hsA hsB ca cb hca hcb hcross hinj t

/-- The open odd case outside the solved two-clique family. -/
def H2 : Prop :=
  ∀ (k n : ℕ), (hk : 7 ≤ k) → k % 2 = 1 → 2*k+2 ≤ n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected k → ¬G.IsEdgeConnected (k+1) →
      ∀ t : Fin (k+1) ↪ Fin n,
        (∀ i : Fin 2,
          ¬ (G.Adj (t ⟨i.val, by omega⟩) (t ⟨i.val+1, by omega⟩) ∨
            ∃ c, G.Adj (t ⟨i.val, by omega⟩) c ∧ G.Adj c (t ⟨i.val+1, by omega⟩))) →
        (∀ i : Fin 2,
          ¬ (G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev)
              (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev) ∨
            ∃ c, G.Adj (t (⟨i.val, by omega⟩ : Fin (k+1)).rev) c ∧
              G.Adj c (t (⟨i.val+1, by omega⟩ : Fin (k+1)).rev))) →
        ¬ (∃ A B : Finset (Fin n), Disjoint A B ∧
        (∀ x : Fin n, x ∈ A ∨ x ∈ B) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧ k < A.card ∧ k < B.card) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

theorem main : H1 → H2 → OMA.R_mo_26890_R1.H4 := by
  intro h1 h2 k n hk hp hn G hc hexact t hf hb
  by_cases h : (∃ A B : Finset (Fin n), Disjoint A B ∧
        (∀ x : Fin n, x ∈ A ∨ x ∈ B) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧ k < A.card ∧ k < B.card)
  · exact h1 k n G hc h t
  · exact h2 k n hk hp hn G hc hexact t hf hb h

end OMA.R_mo_26890_R1_H4_R1

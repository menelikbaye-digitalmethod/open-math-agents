import OMAStatements.S_oeis_a383977
namespace FibonacciPositions
open OMA.S_oeis_a383977
private def Legal (w : ℕ) (l : List ℤ) := l≠[] ∧ l.Pairwise (fun a b => a+1<b) ∧
  ∀ i ∈ l, -(w:ℤ) ≤ i ∧ i < 0

private theorem mem_sets (w : ℕ) (l : List ℤ) : l∈legalSets w ↔ Legal w l := by
  simp only [legalSets,Finset.mem_filter,Finset.mem_image,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,hn,hp⟩
    refine ⟨hn,hp,?_⟩
    intro i hi
    have h := Finset.mem_Icc.mp (hs ((Finset.mem_sort _).mp hi))
    omega
  · rintro ⟨hn,hp,hb⟩
    have hlt : l.Pairwise (·<·) := hp.imp (by intros; omega)
    refine ⟨⟨l.toFinset,?_,?_⟩,hn,hp⟩
    · intro i hi
      have h := hb i (List.mem_toFinset.mp hi)
      exact Finset.mem_Icc.mpr ⟨h.1,by omega⟩
    · exact (List.toFinset_sort (·≤·) (hlt.imp (fun h => ne_of_lt h))).mpr
        (hlt.imp (fun h => le_of_lt h))

private def blocks : ℕ → List (List ℤ)
  | 0 => []
  | 1 => [[-1]]
  | n+2 => blocks (n+1) ++ (blocks n).map (List.cons (-((n:ℤ)+2))) ++ [[-((n:ℤ)+2)]]

private theorem headed (n : ℕ) (i : ℤ) (t : List ℤ) :
    Legal n (i::t) ↔ -(n:ℤ) ≤ i ∧ i < 0 ∧
    (∀ j ∈ t, i+1<j) ∧ t.Pairwise (fun a b => a+1<b) ∧
    ∀ j ∈ t, -(n:ℤ) ≤ j ∧ j < 0 := by
  simp [Legal,List.pairwise_cons]; tauto

private theorem membership (w : ℕ) (l : List ℤ) : l∈blocks w ↔ Legal w l := by
  induction w using Nat.twoStepInduction generalizing l with
  | zero =>
    cases l with
    | nil => simp [blocks,Legal]
    | cons i t => simp only [blocks,List.not_mem_nil,false_iff,headed]; omega
  | one =>
    cases l with
    | nil => simp [blocks,Legal]
    | cons i t =>
      simp only [blocks,List.mem_singleton,List.cons.injEq,headed]
      constructor
      · rintro ⟨rfl,rfl⟩; norm_num
      · rintro ⟨h,h',hg,_,hb⟩
        have e : i = -1 := by norm_num at h; omega
        refine ⟨e,?_⟩
        cases t with
        | nil => rfl
        | cons j v => have := hg j (by simp); have := hb j (by simp); omega
  | more n ih ih1 =>
    cases l with
    | nil => simp [blocks,ih1,Legal]
    | cons i t =>
      simp only [blocks,List.mem_append,List.mem_map,List.mem_singleton,List.cons.injEq,
        ih1,ih,headed]
      push_cast
      constructor
      · rintro ((⟨h,h',hg,hp,hb⟩|⟨hs,he,_⟩)|⟨he,rfl⟩)
        · exact ⟨by omega,h',hg,hp,fun j hj => ⟨by have := (hb j hj).1; omega,(hb j hj).2⟩⟩
        · subst i
          exact ⟨by omega,by omega,fun j hj => by have := (hs.2.2 j hj).1; omega,
            hs.2.1,fun j hj => ⟨by have := (hs.2.2 j hj).1; omega,(hs.2.2 j hj).2⟩⟩
        · subst i; simp; omega
      · rintro ⟨h,h',hg,hp,hb⟩
        by_cases hi : i = -((n:ℤ)+2)
        · subst i
          by_cases ht : t = []
          · exact Or.inr ⟨rfl,ht⟩
          · exact Or.inl (Or.inr ⟨⟨ht,hp,fun j hj => ⟨by have := hg j hj; omega,(hb j hj).2⟩⟩,
              rfl,rfl⟩)
        · exact Or.inl (Or.inl ⟨by omega,h',hg,hp,fun j hj => ⟨by have := hg j hj; omega,(hb j hj).2⟩⟩)

private theorem cross {n : ℕ} {l : List ℤ} (h : l∈blocks (n+1)) (v : List ℤ) :
    (-((n:ℤ)+2)::v) < l := by
  have H := (membership _ _).mp h
  cases l with
  | nil => exact (H.1 rfl).elim
  | cons i t =>
    have b := (headed _ _ _).mp H
    exact List.Lex.rel (by push_cast at b; omega)

private theorem ordered (n : ℕ) : (blocks n).Pairwise (·>·) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [blocks]
  | one => simp [blocks]
  | more n ih ih1 =>
    rw [blocks]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨ih1,?_,?_⟩,by simp,?_⟩
    · apply List.pairwise_map.mpr
      exact ih.imp (fun h => List.Lex.cons h)
    · intro l hl v hv
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
      exact cross hl _
    · intro l hl v hv
      obtain rfl := List.mem_singleton.mp hv
      rcases List.mem_append.mp hl with hl|hl
      · exact cross hl _
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
        exact List.Lex.cons ((List.lex_nil_or_eq_nil t).resolve_right ((membership _ _).mp ht).1)

private theorem enumeration (n : ℕ) : backwards n = blocks n :=
  ((legalSets n).sortedGT_sort).eq_of_mem_iff (ordered n).sortedGT (by
    intro t; rw [Finset.mem_sort,mem_sets,membership])

private theorem width (w : ℕ) : size (fibRun w)=Nat.fib (w+2) := by
  induction w using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih ih1 => rw [fibRun,size,ih1,ih,Nat.fib_add_two (n := n+2)]; exact Nat.add_comm _ _

private theorem traces (w : ℕ) : positions (fibRun w)=(blocks w).map value := by
  induction w using Nat.twoStepInduction with
  | zero => rfl
  | one => decide
  | more n ih ih1 =>
    rw [fibRun,positions,ih1,ih,width,blocks,List.map_append,List.map_append,List.map_map,List.map_map]
    simp only [List.map_cons,List.map_nil]
    have h (t : List ℤ) : value (-((n:ℤ)+2)::t) = Nat.fib (n+1+2)+value t := by
      change Nat.fib ((-((n+2:ℕ):ℤ)).natAbs+1)+value t = _
      rw [Int.natAbs_neg,Int.natAbs_natCast]
    simp only [Function.comp_def,h,show value []=0 from rfl,add_zero]

private theorem grows (w : ℕ) : (positions (fibRun w)).IsPrefix (positions (fibRun (w+1))) := by
  cases w with
  | zero => simp [fibRun,positions]
  | succ n =>
    change (positions (fibRun (n+1))).IsPrefix ((_ ++ _) ++ _)
    rw [List.append_assoc]
    exact ⟨_,rfl⟩

theorem result : Statement := by
  refine ⟨fun w => (enumeration w) ▸ traces w,grows,?_⟩
  intro m
  have length_pos (t : Run) : (positions t).length+1=size t := by
    induction t with
    | item => rfl
    | merge a b ha hb => simp only [positions,List.length_append,List.length_map,List.length_cons,
        List.length_nil,size]; omega
  refine ⟨m+3,?_⟩
  have h := length_pos (fibRun (m+3))
  rw [width] at h
  have := Nat.le_fib_self (n := m+3+2) (by omega)
  omega

end FibonacciPositions

theorem OMA.solution : type_of% @OMA.S_oeis_a383977.main := FibonacciPositions.result

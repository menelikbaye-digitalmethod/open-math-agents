import OMAStatements.S_arxiv_2402_16974

private lemma span_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : ConvexCone ℝ V) (h₀ : 0 ∈ F) {x : V} (hx : x ∈ Submodule.span ℝ (F : Set V)) :
    ∃ a ∈ F, ∃ b ∈ F, x = a - b := by
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨x,h,0,h₀,(sub_zero x).symm⟩
  | zero => exact ⟨0,h₀,0,h₀,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    obtain ⟨c,hc,d,hd,rfl⟩ := jh
    exact ⟨a+c,F.add_mem ha hc,b+d,F.add_mem hb hd,by abel⟩
  | smul r x _ ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    rcases lt_trichotomy r 0 with h | rfl | h
    · exact ⟨_,F.smul_mem (neg_pos.mpr h) hb,_,F.smul_mem (neg_pos.mpr h) ha, by rw [smul_sub, neg_smul, neg_smul]; abel⟩
    · exact ⟨0,h₀,0,h₀,by simp⟩
    · exact ⟨_,F.smul_mem h ha,_,F.smul_mem h hb,smul_sub ..⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_16974.main := by
  intro V _ _ _ C F hC ⟨f,hf⟩ sub face
  let W := Submodule.span ℝ (F : Set V)
  have hF := (face 0 hC f (sub hf) (by simpa using hf)).1
  rintro _ ⟨x,hx,rfl⟩ nonzero ⟨y,hy,he⟩
  have hxy : x+y ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (by change W.mkQ (x+y) = 0; rw [map_add,he,add_neg_cancel])
  obtain ⟨a,ha,b,hb,e⟩ := span_difference F hF hxy
  have h := (face x hx (y+b) (C.add_mem hy (sub hb)) (by rwa [← add_assoc,e,sub_add_cancel])).1
  exact nonzero ((Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span h))

import OMAStatements.S_mo_233317
import Mathlib

/-! Proof: Y is a comb in ℝ² (spine [0,1]×{1}, teeth {1/(n+1)}×[0,1]) plus the detached limit
segment {0}×[0,1/2]; Y is connected. U = Y minus the segment, V = points below height 3/4.
The segment is a whole component of V that misses U, so a ≡ true and b = false only on that
component agree on U ∩ V but cannot glue. Local connectedness would make the segment clopen. -/

open Set Topology Filter

namespace MO233317

noncomputable def tx (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma tx_pos (n : ℕ) : 0 < tx n := by unfold tx; positivity

lemma tx_lt_iff (a b : ℕ) : tx a < tx b ↔ b < a := by
  unfold tx
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  constructor
  · intro h; exact_mod_cast (by linarith : (b : ℝ) < a)
  · intro h; have : (b : ℝ) < a := by exact_mod_cast h
    linarith

def Lseg : Set (ℝ × ℝ) := {0} ×ˢ Icc 0 (1 / 2)
def spine : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {1}
def tooth (n : ℕ) : Set (ℝ × ℝ) := {tx n} ×ˢ Icc 0 1
def comb : Set (ℝ × ℝ) := ⋃ n, (spine ∪ tooth n)
def S : Set (ℝ × ℝ) := comb ∪ Lseg

lemma comb_conn : IsConnected comb := by
  refine ⟨⟨(0, 1), mem_iUnion.2 ⟨0, Or.inl ⟨⟨le_refl _, zero_le_one⟩, rfl⟩⟩⟩, ?_⟩
  apply isPreconnected_iUnion
  · exact ⟨(0, 1), mem_iInter.2 fun n => Or.inl ⟨⟨le_refl _, zero_le_one⟩, rfl⟩⟩
  · intro n
    apply IsPreconnected.union (tx n, 1)
    · exact ⟨⟨(tx_pos n).le, by unfold tx; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩, rfl⟩
    · exact ⟨rfl, ⟨zero_le_one, le_refl _⟩⟩
    · exact isPreconnected_Icc.prod isPreconnected_singleton
    · exact isPreconnected_singleton.prod isPreconnected_Icc

lemma Lseg_sub : Lseg ⊆ closure comb := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_singleton_iff] at hx
  subst hx
  have ht : Tendsto (fun n : ℕ => ((tx n, y) : ℝ × ℝ)) atTop (𝓝 (0, y)) := by
    apply Tendsto.prodMk_nhds
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact tendsto_const_nhds
  apply mem_closure_of_tendsto ht
  refine Eventually.of_forall fun n => mem_iUnion.2 ⟨n, Or.inr ⟨rfl, hy.1, ?_⟩⟩
  linarith [hy.2]

lemma S_conn : IsConnected S :=
  comb_conn.subset_closure subset_union_left (union_subset subset_closure Lseg_sub)

instance : ConnectedSpace S := isConnected_iff_connectedSpace.mp S_conn

lemma Lseg_closed : IsClosed Lseg := isClosed_singleton.prod isClosed_Icc

/-- Points of `S` below height `3/4` have first coordinate `0` or some `tx n`. -/
lemma low_x (p : ℝ × ℝ) (hp : p ∈ S) (h : p.2 < 3 / 4) : p.1 = 0 ∨ ∃ n, p.1 = tx n := by
  rcases hp with hp | hp
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hp
    rcases hn with hn | hn
    · exfalso; have := hn.2; simp only [mem_singleton_iff] at this; linarith
    · exact Or.inr ⟨n, hn.1⟩
  · exact Or.inl hp.1

def U : Set S := {p | p.1 ∉ Lseg}
def V : Set S := {p | p.1.2 < 3 / 4}

lemma U_open : IsOpen U := (Lseg_closed.isOpen_compl).preimage continuous_subtype_val
lemma V_open : IsOpen V :=
  isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const

noncomputable def p0 : S := ⟨(0, 0), Or.inr ⟨rfl, le_refl _, by norm_num⟩⟩
noncomputable def q0 : S := ⟨(0, 1), Or.inl (mem_iUnion.2 ⟨0, Or.inl ⟨⟨le_refl _, zero_le_one⟩, rfl⟩⟩)⟩

lemma p0V : p0 ∈ V := by show (0 : ℝ) < 3 / 4; norm_num
lemma q0U : q0 ∈ U := by
  intro h; have := h.2.2; simp [q0] at this; norm_num at this

/-- A preconnected set of `S` below height `3/4` through `p0` lies on the segment. -/
lemma pc_sub (s : Set S) (hs : IsPreconnected s) (hsV : s ⊆ V) (h0 : p0 ∈ s) :
    ∀ p ∈ s, p.1 ∈ Lseg := by
  have himg : IsPreconnected ((fun p : S => p.1.1) '' s) :=
    hs.image _ (continuous_fst.comp continuous_subtype_val).continuousOn
  have hx0 : ∀ p ∈ s, p.1.1 = 0 := by
    intro p hp
    rcases low_x p.1 p.2 (hsV hp) with h | ⟨n, hn⟩
    · exact h
    · exfalso
      have hI := himg.Icc_subset (a := 0) (b := tx n) ⟨p0, h0, rfl⟩ ⟨p, hp, hn⟩
      have hm : (tx (n + 1) + tx n) / 2 ∈ Icc 0 (tx n) := by
        have := (tx_lt_iff (n + 1) n).2 (by omega)
        constructor <;> linarith [tx_pos (n + 1)]
      obtain ⟨r, hr, hr'⟩ := hI hm
      have hlt := (tx_lt_iff (n + 1) n).2 (by omega)
      rcases low_x r.1 r.2 (hsV hr) with h | ⟨k, hk⟩
      · simp only at hr'; rw [h] at hr'; linarith [tx_pos (n + 1)]
      · simp only at hr'; rw [hk] at hr'
        have h1 : tx (n + 1) < tx k := by linarith
        have h2 : tx k < tx n := by linarith
        rw [tx_lt_iff] at h1 h2
        omega
  intro p hp
  have hx := hx0 p hp
  rcases p.2 with hc | hc
  · exfalso
    obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    rcases hn with hn | hn
    · have := hn.2; have h3 := hsV hp
      simp only [mem_singleton_iff] at this; simp only [V, Set.mem_ofPred_eq] at h3; linarith
    · have := hn.1; simp only [mem_singleton_iff] at this; linarith [tx_pos n]
  · exact hc

def W : Set S := {p | p.1 ∈ Lseg}

lemma W_pc : IsPreconnected W := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have : (Subtype.val '' W : Set (ℝ × ℝ)) = Lseg := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hq; exact ⟨⟨q, Or.inr hq⟩, hq, rfl⟩
  rw [this]
  exact isPreconnected_singleton.prod isPreconnected_Icc

lemma W_sub_V : W ⊆ V := by
  intro p hp; have := hp.2.2; show p.1.2 < 3 / 4; linarith

lemma p0W : p0 ∈ W := ⟨rfl, le_refl _, by simp [p0]⟩

theorem final :
    ∃ (Y : Type) (t : TopologicalSpace Y), letI := t
      ¬ LocallyConnectedSpace Y ∧ ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
        ∃ (a : ConnectedComponents U → Bool) (b : ConnectedComponents V → Bool),
          (∀ (y : Y) (hu : y ∈ U) (hv : y ∈ V),
            a (.mk ⟨y,hu⟩) = b (.mk ⟨y,hv⟩)) ∧
          ¬ ∃ h : ConnectedComponents Y → Bool,
            (∀ u : U, h (.mk u.val) = a (.mk u)) ∧
            (∀ v : V, h (.mk v.val) = b (.mk v)) := by
  classical
  refine ⟨S, inferInstance, ?_, U, V, U_open, V_open, ?_, fun _ => true,
    fun c => if c = ConnectedComponents.mk (⟨p0, p0V⟩ : V) then false else true, ?_, ?_⟩
  · intro hlc
    set C := connectedComponentIn V p0 with hC
    have hCopen : IsOpen C := V_open.connectedComponentIn
    have hCW : C = W := by
      apply Subset.antisymm
      · exact pc_sub C isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
          (mem_connectedComponentIn p0V)
      · exact W_pc.subset_connectedComponentIn p0W W_sub_V
    have hWclosed : IsClosed W := Lseg_closed.preimage continuous_subtype_val
    have hcl : IsClopen W := ⟨hWclosed, hCW ▸ hCopen⟩
    rcases isClopen_iff.1 hcl with h | h
    · have := p0W; rw [h] at this; exact this
    · have : q0 ∈ W := by rw [h]; trivial
      exact q0U this
  · ext p
    simp only [mem_union, mem_univ, iff_true]
    by_cases hp : p.1 ∈ Lseg
    · right; have := hp.2.2; show p.1.2 < 3 / 4; linarith
    · left; exact hp
  · intro y hu hv
    simp only
    rw [if_neg]
    intro heq
    rw [ConnectedComponents.coe_eq_coe'] at heq
    have hy : y ∈ connectedComponentIn V p0 := by
      rw [connectedComponentIn_eq_image p0V]
      exact ⟨_, heq, rfl⟩
    exact hu (pc_sub _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn p0V) y hy)
  · rintro ⟨h, ha, hb⟩
    have e1 := ha ⟨q0, q0U⟩
    have e2 := hb ⟨p0, p0V⟩
    simp only [if_pos] at e2
    have : (ConnectedComponents.mk q0 : ConnectedComponents S) = ConnectedComponents.mk p0 :=
      Subsingleton.elim _ _
    simp only at e1 e2
    rw [this, e2] at e1
    exact Bool.false_ne_true e1

end MO233317

theorem OMA.solution : type_of% @OMA.S_mo_233317.main := MO233317.final

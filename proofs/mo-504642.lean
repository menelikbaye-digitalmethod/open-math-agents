import OMAStatements.S_mo_504642
import Mathlib

open OMA.S_mo_504642

def OMA.dirs (b : Bool) : Fin 8 → ℤ × ℤ :=
  if b then ![(-4,-4), (-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0), (4,4)] else directions

def OMA.isD (v : ℤ × ℤ) : Bool := decide ((v.1 - v.2) % 5 = 0)

def OMA.nb (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i => v + OMA.dirs (OMA.isD v) i

def OMA.A0 : Finset (ℤ × ℤ) := {(4,0), (5,1), (3,2), (4,2), (5,2)}

theorem OMA.dirs_inj (b : Bool) : Function.Injective (OMA.dirs b) := by
  cases b <;> decide +kernel

theorem OMA.dirs_ne (b : Bool) (i : Fin 8) : OMA.dirs b i ≠ 0 := by
  revert i; cases b <;> decide +kernel

theorem OMA.dirs_rev (b c : Bool) (i : Fin 8) (h : b = c ∨ (i ≠ 0 ∧ i ≠ 7)) :
    OMA.dirs c i.rev = - OMA.dirs b i := by
  revert h; revert i; cases b <;> cases c <;> decide +kernel

theorem OMA.dirs_diag (b : Bool) :
    (OMA.dirs b 0).1 = (OMA.dirs b 0).2 ∧ (OMA.dirs b 7).1 = (OMA.dirs b 7).2 := by
  cases b <;> decide +kernel

theorem OMA.dirs_6 (b : Bool) : OMA.dirs b 6 = (1,0) := by cases b <;> decide +kernel

theorem OMA.dirs_4 (b : Bool) : OMA.dirs b 4 = (0,1) := by cases b <;> decide +kernel

theorem OMA.isD_add (v w : ℤ × ℤ) (hw : (w.1 - w.2) % 5 = 0) :
    OMA.isD (v + w) = OMA.isD v := by
  unfold OMA.isD
  rw [decide_eq_decide]
  simp only [Prod.fst_add, Prod.snd_add]
  constructor <;> intro h <;> omega

theorem OMA.mem_nb (u v : ℤ × ℤ) : v ∈ OMA.nb u ↔ ∃ i, u + OMA.dirs (OMA.isD u) i = v := by
  simp [OMA.nb]

theorem OMA.nb_card (v : ℤ × ℤ) : (OMA.nb v).card = 8 ∧ v ∉ OMA.nb v := by
  constructor
  · unfold OMA.nb
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact OMA.dirs_inj _ (add_left_cancel h)
  · rw [OMA.mem_nb]
    rintro ⟨i, hi⟩
    exact OMA.dirs_ne _ i (by simpa using hi)

theorem OMA.nb_symm (u v : ℤ × ℤ) (h : v ∈ OMA.nb u) : u ∈ OMA.nb v := by
  rw [OMA.mem_nb] at h ⊢
  obtain ⟨i, rfl⟩ := h
  refine ⟨i.rev, ?_⟩
  have key : OMA.isD u = OMA.isD (u + OMA.dirs (OMA.isD u) i) ∨ (i ≠ 0 ∧ i ≠ 7) := by
    by_cases h0 : i = 0
    · left
      subst h0
      rw [OMA.isD_add]
      have := (OMA.dirs_diag (OMA.isD u)).1
      omega
    by_cases h7 : i = 7
    · left
      subst h7
      rw [OMA.isD_add]
      have := (OMA.dirs_diag (OMA.isD u)).2
      omega
    exact Or.inr ⟨h0, h7⟩
  rw [OMA.dirs_rev _ _ i key]
  abel

theorem OMA.step (v : ℤ × ℤ) : v + (1,0) ∈ OMA.nb v ∧ v + (0,1) ∈ OMA.nb v := by
  rw [OMA.mem_nb, OMA.mem_nb]
  exact ⟨⟨6, by rw [OMA.dirs_6]⟩, ⟨4, by rw [OMA.dirs_4]⟩⟩

theorem OMA.conn0 (a b : ℤ) : Relation.EqvGen (fun x y => y ∈ OMA.nb x) (0,0) (a,b) := by
  have hx : ∀ a : ℤ, Relation.EqvGen (fun x y => y ∈ OMA.nb x) (0,0) (a,0) := by
    intro a
    refine Int.induction_on a (Relation.EqvGen.refl _) ?_ ?_
    · intro k ih
      refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
      have := (OMA.step ((k:ℤ),0)).1
      simpa using this
    · intro k ih
      refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_))
      have := (OMA.step (-(k:ℤ) - 1, 0)).1
      simpa using this
  have hy : ∀ b : ℤ, Relation.EqvGen (fun x y => y ∈ OMA.nb x) (a,0) (a,b) := by
    intro b
    refine Int.induction_on b (Relation.EqvGen.refl _) ?_ ?_
    · intro k ih
      refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
      have := (OMA.step (a,(k:ℤ))).2
      simpa using this
    · intro k ih
      refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_))
      have := (OMA.step (a, -(k:ℤ) - 1)).2
      simpa using this
  exact Relation.EqvGen.trans _ _ _ (hx a) (hy b)

theorem OMA.pres (w : ℤ × ℤ) (hw : (w.1 - w.2) % 5 = 0) :
    preserves OMA.nb (Equiv.addRight w) := by
  intro v
  have e : (Equiv.addRight w) v = v + w := rfl
  rw [e]
  unfold OMA.nb
  rw [Finset.map_eq_image, Finset.image_image, OMA.isD_add v w hw]
  congr 1
  funext i
  show v + OMA.dirs (OMA.isD v) i + w = v + w + OMA.dirs (OMA.isD v) i
  abel

theorem OMA.pow_apply (k : ℕ) (v : ℤ × ℤ) :
    ((Equiv.addRight ((1,1) : ℤ × ℤ)) ^ k) v = v + ((k:ℤ), (k:ℤ)) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    ext <;> simp <;> ring

theorem OMA.noper (k : ℕ) (hk : 0 < k) :
    OMA.A0.map ((Equiv.addRight ((1,1) : ℤ × ℤ)) ^ k).toEmbedding ≠ OMA.A0 := by
  intro h
  have hs := congrArg (fun s : Finset (ℤ × ℤ) => ∑ p ∈ s, p.1) h
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, OMA.pow_apply, Prod.fst_add] at hs
  rw [Finset.sum_add_distrib, Finset.sum_const] at hs
  have hc : OMA.A0.card = 5 := by decide
  rw [hc] at hs
  simp at hs
  omega

theorem OMA.glider_ok : supportsGlider OMA.nb (Equiv.addRight ((1,1) : ℤ × ℤ)) OMA.A0 := by
  unfold supportsGlider
  refine ⟨by decide, ?_, ?_, OMA.noper⟩
  · decide +kernel
  · decide +kernel

theorem OMA.vic_pts : ((2,2) : ℤ × ℤ) ∈ vicinity OMA.nb OMA.A0 ∧
    ((2,1) : ℤ × ℤ) ∈ vicinity OMA.nb OMA.A0 ∧ ((3,1) : ℤ × ℤ) ∈ vicinity OMA.nb OMA.A0 ∧
    ((3,0) : ℤ × ℤ) ∈ vicinity OMA.nb OMA.A0 ∧ ((3,-1) : ℤ × ℤ) ∈ vicinity OMA.nb OMA.A0 := by
  decide +kernel

theorem OMA.cover (v : ℤ × ℤ) : ∃ (B : Finset (ℤ × ℤ)) (S : (ℤ × ℤ) ≃ (ℤ × ℤ)),
    supportsGlider OMA.nb (Equiv.addRight ((1,1) : ℤ × ℤ)) B ∧ preserves OMA.nb S ∧
      v ∈ (vicinity OMA.nb B).map S.toEmbedding := by
  obtain ⟨p, hp, hpv⟩ : ∃ p ∈ vicinity OMA.nb OMA.A0, ((v - p).1 - (v - p).2) % 5 = 0 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := OMA.vic_pts
    have : (v.1 - v.2) % 5 = 0 ∨ (v.1 - v.2) % 5 = 1 ∨ (v.1 - v.2) % 5 = 2 ∨
        (v.1 - v.2) % 5 = 3 ∨ (v.1 - v.2) % 5 = 4 := by omega
    rcases this with h | h | h | h | h
    · exact ⟨_, h1, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
    · exact ⟨_, h2, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
    · exact ⟨_, h3, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
    · exact ⟨_, h4, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
    · exact ⟨_, h5, by simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
  refine ⟨OMA.A0, Equiv.addRight (v - p), OMA.glider_ok, OMA.pres _ hpv, ?_⟩
  rw [Finset.mem_map]
  exact ⟨p, hp, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_504642.main := by
  refine ⟨ℤ × ℤ, inferInstance, OMA.nb, Equiv.addRight ((1,1) : ℤ × ℤ), OMA.A0,
    OMA.nb_card, OMA.nb_symm, ?_, ⟨(0,0), (4,4), ?_⟩, OMA.pres _ (by decide), OMA.glider_ok,
    OMA.cover⟩
  · intro u v
    obtain ⟨a, b⟩ := u
    obtain ⟨c, d⟩ := v
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (OMA.conn0 a b)) (OMA.conn0 c d)
  · unfold obstructingEdge
    decide +kernel

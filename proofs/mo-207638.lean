import OMAStatements.S_mo_207638
import Mathlib
open OMA.S_mo_207638
namespace CubeProof
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
def coord (e : G ≃g H) : C n ≃ C n := e.toEquiv.prodCongr (Equiv.refl _)
lemma move (e : G ≃g H) {s} (h : enc G s) : enc H ((coord e).finsetCongr s) := by
  rcases h with ⟨i,rfl⟩ | ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
  · exact Or.inl ⟨e i, by simp [coord]⟩
  · exact Or.inr (Or.inl ⟨e i,j,h,by simp [coord]⟩)
  · exact Or.inr (Or.inr ⟨e i,e j,e.map_adj_iff.mpr h,by simp [coord]⟩)
def root (G : SimpleGraph (Fin n)) (i : Fin n) : Out G := ⟨{(i,0)},Or.inl ⟨i,rfl⟩⟩
def bud (G : SimpleGraph (Fin n)) (i : Fin n) (j : Fin 4) (h : j ≠ 0) : Out G := ⟨{(i,0),(i,j)},Or.inr (Or.inl ⟨i,j,h,rfl⟩)⟩
lemma shape (x : Out G) : (∃ i, x = root G i) ∨ x.val.card = 2 := by
  rcases x.property with ⟨i,hi⟩ | ⟨i,j,h,hi⟩ | ⟨i,j,h,hi⟩
  · exact Or.inl ⟨i,Subtype.ext hi⟩
  · right; rw [hi,Finset.card_pair]; grind
  · right; rw [hi,Finset.card_pair]; have := h.ne; grind
lemma high (x : Out G) : (∃ i, x = root G i) ↔ ∃ a b c : Out G, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ near x.val a.val ∧ near x.val b.val ∧ near x.val c.val := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨bud G i 1 (by decide),bud G i 2 (by decide),bud G i 3 (by decide), ?_⟩
    have diff (u v : Fin 4) (hu : u ≠ 0) (hv : v ≠ 0) (hh : u ≠ v) : bud G i u hu ≠ bud G i v hv := by
      intro eq
      have h : (i,u) ∈ (bud G i u hu).val := by simp [bud]
      rw [eq] at h
      simpa [bud,hu,hh] using h
    refine ⟨diff _ _ _ _ (by decide),diff _ _ _ _ (by decide),diff _ _ _ _ (by decide),?_⟩
    simp [bud,root,near,Finset.card_insert_of_notMem]
  · rintro ⟨a,b,c,ab,bc,ac,ha,hb,hc⟩
    rcases shape x with h | hx
    · exact h
    have aux (y : Out G) (hy : near x.val y.val) : ∃ i, y = root G i ∧ (i,0) ∈ x.val := by
      rcases shape y with ⟨i,rfl⟩ | hh
      · refine ⟨i,rfl,?_⟩; simpa [near,root,hx] using hy
      · simp [near,hx,hh] at hy
    obtain ⟨i,rfl,hi⟩ := aux a ha
    obtain ⟨j,rfl,hj⟩ := aux b hb
    obtain ⟨k,rfl,hk⟩ := aux c hc
    obtain ⟨u,v,_,hu⟩ := Finset.card_eq_two.mp hx
    simp [hu] at hi hj hk
    grind
lemma roots_inj : Function.Injective (root G) := by
  intro a b h; simpa [root,Subtype.ext_iff] using h
lemma common (i j : Fin n) : G.Adj i j ↔ i ≠ j ∧ ∃ x : Out G, near (root G i).val x.val ∧ near (root G j).val x.val := by
  constructor
  · intro h
    have hh := h.ne
    refine ⟨hh,⟨{(i,0),(j,0)},Or.inr (Or.inr ⟨i,j,h,rfl⟩)⟩,?_⟩
    simp [near,root,Finset.card_insert_of_notMem,hh]
  · rintro ⟨hh,x,ha,hb⟩
    rcases x.property with ⟨k,hk⟩ | ⟨k,l,hl,hk⟩ | ⟨k,l,hl,hk⟩
    · simp [near,root,hk] at ha
    · simp [near,root,hk,Finset.card_insert_of_notMem,Ne.symm hl] at ha hb; grind
    · have hkl := hl.ne
      simp [near,root,hk,Finset.card_insert_of_notMem,hkl] at ha hb; have := hl.symm; grind
lemma preserves (f : Out G ≃ Out H) (hf : ∀ a b, near a.val b.val ↔ near (f a).val (f b).val) (i : Fin n) : ∃ j, f (root G i) = root H j := by
  obtain ⟨a,b,c,ab,bc,ac,ha,hb,hc⟩ := (high (root G i)).mp ⟨i,rfl⟩
  exact (high _).mpr ⟨f a,f b,f c,f.injective.ne ab,f.injective.ne bc,f.injective.ne ac,(hf _ _).mp ha,(hf _ _).mp hb,(hf _ _).mp hc⟩
end CubeProof
open CubeProof
theorem OMA.solution : type_of% @OMA.S_mo_207638.main := by
  intro n G H
  constructor
  · rintro ⟨e⟩
    let d := (coord e).finsetCongr
    have he (s) : enc G s ↔ enc H (d s) := by
      refine ⟨move e,fun h => ?_⟩
      have hh := move e.symm h
      change enc G (d.symm (d s)) at hh
      simpa using hh
    refine ⟨d.subtypeEquiv he,?_⟩
    intro a b
    change near a.val b.val ↔ near (d a.val) (d b.val)
    simp [near,d,Equiv.finsetCongr_apply]
  · rintro ⟨f,hf⟩
    choose g hg using preserves f hf
    have inj : Function.Injective g := by
      intro i j hij
      apply roots_inj (G := G); apply f.injective; rw [hg,hg,hij]
    let e := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro i j
    change H.Adj (g i) (g j) ↔ G.Adj i j
    rw [common,common,inj.ne_iff]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨x,ha,hb⟩; refine ⟨f.symm x,(hf _ _).mpr ?_,(hf _ _).mpr ?_⟩ <;> simpa [hg] using (by assumption : near _ x.val)
    · rintro ⟨x,ha,hb⟩; exact ⟨f x,hg i ▸ (hf _ _).mp ha,hg j ▸ (hf _ _).mp hb⟩

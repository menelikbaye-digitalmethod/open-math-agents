import OMAStatements.S_oeis_a264337
import Mathlib

/-! STATUS: NEW

OEIS A264337, the Hardin strip-permutation recurrence and Barker formulas.
The boundary of a row is given by the two sets of columns carrying diagonal
edges across the cut. The following bijection with compatible row matchings
implements the transfer calculation on the original permutation definition.
The state space includes all pairs of three-bit masks, and zero counts handle
unreachable states. The kernel checks three finite vectors and their linear
relation before induction derives the three conjectures for every index.
The empirical recurrence is due to R. H. Hardin and the generating function
and radical formula are due to Colin Barker. The written proof and small
independent certificate are at
https://github.com/Mapika/open-math-agents/tree/181bfdbce9d73a73d9579db4920fe87310e29448/research/restricted-strip-permutations.
-/

namespace HardinStrip

abbrev State := (Fin 3 → Bool) × (Fin 3 → Bool)
def blank : State := (fun _ => false, fun _ => false)
abbrev Row := Fin 5 → Option (Fin 5)

def low (mask : Fin 3 → Bool) (c : Fin 5) : Bool :=
  if h : c.val < 3 then mask ⟨c.val,h⟩ else false
def high (mask : Fin 3 → Bool) (c : Fin 5) : Bool :=
  if h : 2 ≤ c.val then mask ⟨c.val-2,by omega⟩ else false

def TileOK (s t : State) (w : Row) : Prop :=
  (∀ c j, w c = some j → c.val ≤ j.val+1 ∧ j.val ≤ c.val+1) ∧
  (∀ c, (high s.2 c).toNat + (low t.1 c).toNat + (w c).isSome.toNat = 1) ∧
  (∀ j, (high s.1 j).toNat + (low t.2 j).toNat +
    (Finset.univ.filter (fun c => w c = some j)).card = 1)

abbrev Tile (s t : State) := {w : Row // TileOK s t w}

end HardinStrip

namespace HardinStrip
abbrev Cell (h : ℕ) := Fin h × Fin 5
abbrev Raw (h : ℕ) := (Fin (h+1) → State) × (Fin h → Row)
def Good {h : ℕ} (g : Raw h) : Prop :=
  g.1 0 = blank ∧ g.1 (Fin.last h) = blank ∧
  ∀ i, TileOK (g.1 i.castSucc) (g.1 i.succ) (g.2 i)
abbrev Config (h : ℕ) := {g : Raw h // Good g}

def Rel {h : ℕ} (g : Raw h) (p q : Cell h) : Prop :=
  (p.1 = q.1 ∧ g.2 p.1 p.2 = some q.2) ∨
  (p.1.val+1 = q.1.val ∧ p.2.val+2 = q.2.val ∧ low (g.1 p.1.succ).1 p.2 = true) ∨
  (q.1.val+1 = p.1.val ∧ q.2.val+2 = p.2.val ∧ high (g.1 p.1.castSucc).2 p.2 = true)

def Permitted {h : ℕ} (p q : Cell h) : Prop :=
  (p.1 = q.1 ∧ p.2.val ≤ q.2.val+1 ∧ q.2.val ≤ p.2.val+1) ∨
  (p.1.val+1 = q.1.val ∧ p.2.val+2 = q.2.val) ∨
  (q.1.val+1 = p.1.val ∧ q.2.val+2 = p.2.val)
abbrev Perms (h : ℕ) := {σ : Equiv.Perm (Cell h) // ∀ p, Permitted p (σ p)}

end HardinStrip

namespace HardinStrip
open Finset

private def near {h : ℕ} (p q : Cell h) (hor : Fin 5 → Prop) (up down : Bool) : Prop :=
  (q.1 = p.1 ∧ hor q.2) ∨
  (q.1.val+1 = p.1.val ∧ q.2.val+2 = p.2.val ∧ up = true) ∨
  (p.1.val+1 = q.1.val ∧ p.2.val+2 = q.2.val ∧ down = true)

private theorem near_card {h : ℕ} (p : Cell h) (hor : Fin 5 → Prop)
    (up down : Bool) (hu : up = true → 0 < p.1.val ∧ 2 ≤ p.2.val)
    (hd : down = true → p.1.val+1 < h ∧ p.2.val+2 < 5) :
    haveI := Classical.propDecidable
    (univ.filter (fun q => near p q hor up down)).card =
      up.toNat + down.toNat + (univ.filter hor).card := by
  classical
  let H : Cell h → Prop := fun q => q.1 = p.1 ∧ hor q.2
  let U : Cell h → Prop := fun q => q.1.val+1=p.1.val ∧ q.2.val+2=p.2.val ∧ up=true
  let D : Cell h → Prop := fun q => p.1.val+1=q.1.val ∧ p.2.val+2=q.2.val ∧ down=true
  have hdj : Disjoint (univ.filter H) (univ.filter U ∪ univ.filter D) := by
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, H, U, D]
    rintro q ⟨eq,_⟩ (⟨u,_⟩|⟨d,_⟩) <;> rw [eq] at * <;> omega
  have hud : Disjoint (univ.filter U) (univ.filter D) := by
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and, U, D]
    rintro q ⟨u,_⟩ ⟨d,_⟩; omega
  have ch : (univ.filter H).card = (univ.filter hor).card := by
    change (univ.filter (fun q : Fin h × Fin 5 => q.1 = p.1 ∧ hor q.2)).card = _
    rw [← Finset.univ_product_univ, Finset.filter_product (fun r => r = p.1) hor, Finset.card_product]
    simp [Finset.filter_eq']
  have cu : (univ.filter U).card = up.toNat := by
    rcases Bool.eq_false_or_eq_true up with b|b
    · obtain ⟨hr,hc⟩ := hu b
      let q : Cell h := (⟨p.1.val-1, by omega⟩,⟨p.2.val-2, by omega⟩)
      have e : univ.filter U = {q} := by
        ext j
        simp only [mem_filter,mem_univ,true_and,mem_singleton,U,b,and_true]
        constructor
        · rintro ⟨r,c⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp [q] <;> omega
        · rintro rfl; dsimp [q]; omega
      simp [e,b]
    ·
      have e : univ.filter U = ∅ := by ext q; simp [U,b]
      simp [e,b]
  have cd : (univ.filter D).card = down.toNat := by
    rcases Bool.eq_false_or_eq_true down with b|b
    · obtain ⟨hr,hc⟩ := hd b
      let q : Cell h := (⟨p.1.val+1,hr⟩,⟨p.2.val+2,hc⟩)
      have e : univ.filter D = {q} := by
        ext j
        simp only [mem_filter,mem_univ,true_and,mem_singleton,D,b,and_true]
        constructor
        · rintro ⟨r,c⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp [q] <;> omega
        · rintro rfl; exact ⟨rfl,rfl⟩
      simp [e,b]
    ·
      have e : univ.filter D = ∅ := by ext q; simp [D,b]
      simp [e,b]
  have ee : univ.filter (fun q => near p q hor up down) = univ.filter (fun q => H q ∨ U q ∨ D q) := by ext q; simp only [mem_filter,mem_univ,true_and]; rfl
  rw [ee]
  rw [Finset.filter_or, Finset.filter_or, card_union_of_disjoint hdj,
    card_union_of_disjoint hud, ch, cu, cd]
  omega

private theorem end_high {h : ℕ} (cuts : Fin (h+1) → State) (z : cuts 0 = blank)
    (k : State → (Fin 3 → Bool)) (kz : k blank = fun _ => false) (p : Cell h)
    (a : high (k (cuts p.1.castSucc)) p.2 = true) : 0 < p.1.val ∧ 2 ≤ p.2.val := by
  constructor
  · by_contra! e
    have eq : p.1.castSucc = 0 := Fin.ext (by simpa using e)
    rw [eq,z,kz] at a
    simp [high] at a
  · by_contra! e
    simp [high,show ¬ 2 ≤ p.2.val by omega] at a

private theorem end_low {h : ℕ} (cuts : Fin (h+1) → State) (z : cuts (Fin.last h) = blank)
    (k : State → (Fin 3 → Bool)) (kz : k blank = fun _ => false) (p : Cell h)
    (a : low (k (cuts p.1.succ)) p.2 = true) : p.1.val+1 < h ∧ p.2.val+2 < 5 := by
  constructor
  · by_contra! e
    have eq : p.1.succ = Fin.last h := Fin.ext (by simp; omega)
    rw [eq,z,kz] at a
    simp [low] at a
  · by_contra! e
    simp [low,show ¬ p.2.val < 3 by omega] at a

theorem row_card {h : ℕ} (g : Raw h) (hz : g.1 0=blank) (hl : g.1 (Fin.last h)=blank)
    (p : Cell h) :
    haveI := Classical.propDecidable
    (univ.filter (fun q => Rel g p q)).card =
      (high (g.1 p.1.castSucc).2 p.2).toNat + (low (g.1 p.1.succ).1 p.2).toNat +
      (g.2 p.1 p.2).isSome.toNat := by
  classical
  let hor := fun j => g.2 p.1 p.2 = some j
  have ex : ∀ q, Rel g p q ↔ near p q hor (high (g.1 p.1.castSucc).2 p.2) (low (g.1 p.1.succ).1 p.2) := by
    intro q; unfold Rel near hor; tauto
  rw [Finset.filter_congr (fun q _ => ex q),near_card _ _ _ _
    (end_high g.1 hz Prod.snd rfl p) (end_low g.1 hl Prod.fst rfl p)]
  congr 1
  cases eq : g.2 p.1 p.2 with
  | none => simp [hor,eq]
  | some j => simp [hor,eq,@eq_comm _ j, Finset.filter_eq']

private theorem swapped (f : Fin 3 → Bool) (c j : Fin 5) (e : c.val+2=j.val) :
    low f c = high f j := by
  simp only [low, high, dif_pos (show c.val < 3 by omega),dif_pos (show 2 ≤ j.val by omega)]
  congr 1; apply Fin.ext; simp; omega

theorem col_card {h : ℕ} (g : Raw h) (hz : g.1 0=blank) (hl : g.1 (Fin.last h)=blank)
    (p : Cell h) :
    (letI := Classical.propDecidable
     (univ.filter (fun q => Rel g q p)).card) =
      (high (g.1 p.1.castSucc).1 p.2).toNat + (low (g.1 p.1.succ).2 p.2).toNat +
      (univ.filter (fun c => g.2 p.1 c = some p.2)).card := by
  classical
  let hor := fun c => g.2 p.1 c = some p.2
  have ex : ∀ q, Rel g q p ↔ near p q hor (high (g.1 p.1.castSucc).1 p.2) (low (g.1 p.1.succ).2 p.2) := by
    intro q
    unfold Rel near hor
    constructor
    · rintro (⟨r,w⟩|⟨r,c,u⟩|⟨r,c,d⟩)
      · exact Or.inl ⟨r,r ▸ w⟩
      · have b : q.1.succ = p.1.castSucc := Fin.ext r
        exact Or.inr (Or.inl ⟨r,c,by rwa [b,swapped _ _ _ c] at u⟩)
      · have b : p.1.succ = q.1.castSucc := Fin.ext r
        exact Or.inr (Or.inr ⟨r,c,by rwa [← b,← swapped _ _ _ c] at d⟩)
    · rintro (⟨r,w⟩|⟨r,c,u⟩|⟨r,c,d⟩)
      · exact Or.inl ⟨r,r.symm ▸ w⟩
      · have b : q.1.succ = p.1.castSucc := Fin.ext r
        exact Or.inr (Or.inl ⟨r,c,by rwa [b,swapped _ _ _ c]⟩)
      · have b : p.1.succ = q.1.castSucc := Fin.ext r
        exact Or.inr (Or.inr ⟨r,c,by rwa [← b,← swapped _ _ _ c]⟩)
  rw [Finset.filter_congr (fun q _ => ex q),near_card _ _ _ _
    (end_high g.1 hz Prod.fst rfl p) (end_low g.1 hl Prod.snd rfl p)]
  congr 1
  congr 1
  ext c
  simp [hor]

end HardinStrip

namespace HardinStrip

private def lc (j : Fin 3) : Fin 5 := ⟨j,by omega⟩
private def hc (j : Fin 3) : Fin 5 := ⟨j.val+2,by omega⟩
private def prev {h : ℕ} (k : Fin (h+1)) (hk : 0 < k.val ∧ k.val < h) : Fin h :=
  ⟨k.val-1,by omega⟩
private def nextRow {h : ℕ} (k : Fin (h+1)) (hk : 0 < k.val ∧ k.val < h) : Fin h :=
  ⟨k.val,hk.2⟩

def extract {h : ℕ} (f : Cell h → Cell h) : Raw h :=
  (fun k => if hk : 0 < k.val ∧ k.val < h then
    (fun j => decide (f (prev k hk,lc j) = (nextRow k hk,hc j)),
     fun j => decide (f (nextRow k hk,hc j) = (prev k hk,lc j)))
    else blank,
   fun r c => if (f (r,c)).1 = r then some (f (r,c)).2 else none)

theorem extract_first {h : ℕ} (f : Cell h → Cell h) : (extract f).1 0 = blank := by simp [extract]
theorem extract_last {h : ℕ} (f : Cell h → Cell h) : (extract f).1 (Fin.last h) = blank := by simp [extract]

private theorem rel_same {h : ℕ} (g : Raw h) (r : Fin h) (c d : Fin 5) :
    Rel g (r,c) (r,d) ↔ g.2 r c = some d := by simp [Rel]
private theorem rel_down {h : ℕ} (g : Raw h) (r s : Fin h) (c d : Fin 5)
    (rr : r.val+1=s.val) (cc : c.val+2=d.val) :
    Rel g (r,c) (s,d) ↔ low (g.1 r.succ).1 c = true := by
  have ne : r ≠ s := by intro e; subst s; omega
  have no : ¬ s.val+1=r.val := by omega
  simp [Rel,ne,rr,cc,no]
private theorem rel_up {h : ℕ} (g : Raw h) (r s : Fin h) (c d : Fin 5)
    (rr : r.val+1=s.val) (cc : c.val+2=d.val) :
    Rel g (s,d) (r,c) ↔ high (g.1 s.castSucc).2 d = true := by
  have ne : s ≠ r := by intro e; subst s; omega
  have no : ¬ s.val+1=r.val := by omega
  simp [Rel,ne,rr,cc,no]

private theorem ex_same {h : ℕ} (f : Cell h → Cell h) (r : Fin h) (c d : Fin 5) :
    (extract f).2 r c = some d ↔ f (r,c) = (r,d) := by
  simp [extract, Prod.ext_iff,ite_eq_iff]

private theorem ex_down {h : ℕ} (f : Cell h → Cell h) (r s : Fin h) (c d : Fin 5)
    (rr : r.val+1=s.val) (cc : c.val+2=d.val) :
    low ((extract f).1 r.succ).1 c = true ↔ f (r,c) = (s,d) := by
  have kc : c.val < 3 := by omega
  have hk : 0 < r.succ.val ∧ r.succ.val < h := by simp only [Fin.val_succ]; omega
  have e₁ : prev r.succ hk = r := Fin.ext (by simp [prev])
  have e₂ : nextRow r.succ hk = s := Fin.ext rr
  have e₃ : hc ⟨c.val,kc⟩ = d := Fin.ext cc
  simp only [low, extract, dif_pos hk, dif_pos kc, e₁,e₂,e₃,decide_eq_true_eq]
  rfl

private theorem ex_up {h : ℕ} (f : Cell h → Cell h) (r s : Fin h) (c d : Fin 5)
    (rr : r.val+1=s.val) (cc : c.val+2=d.val) :
    high ((extract f).1 s.castSucc).2 d = true ↔ f (s,d) = (r,c) := by
  have kc : 2 ≤ d.val := by omega
  have hk : 0 < s.castSucc.val ∧ s.castSucc.val < h := by simp only [Fin.val_castSucc]; omega
  have e₁ : prev s.castSucc hk = r := Fin.ext (by simpa [prev,← rr])
  have e₂ : nextRow s.castSucc hk = s := rfl
  have e₃ : lc ⟨d.val-2,by omega⟩ = c := Fin.ext (by simp [lc,← cc])
  have e₄ : hc ⟨d.val-2,by omega⟩ = d := Fin.ext (by simp [hc,← cc])
  simp only [high,extract,dif_pos hk,dif_pos kc,e₁,e₂,e₃,e₄,decide_eq_true_eq]

theorem extract_rel {h : ℕ} (f : Cell h → Cell h) (ok : ∀ p, Permitted p (f p)) (p q : Cell h) :
    Rel (extract f) p q ↔ f p = q := by
  obtain ⟨r,c⟩ := p
  obtain ⟨s,d⟩ := q
  constructor
  · rintro (⟨e,w⟩ | ⟨rr,cc,a⟩ | ⟨rr,cc,a⟩)
    · dsimp at e; subst s; exact (ex_same ..).mp w
    · exact (ex_down f r s c d rr cc).mp a
    · exact (ex_up f s r d c rr cc).mp a
  · intro he
    have h := ok (r,c)
    rw [he] at h
    rcases h with ⟨e,_⟩ | ⟨rr,cc⟩ | ⟨rr,cc⟩
    · dsimp at e; subst s; exact (rel_same ..).2 ((ex_same ..).2 he)
    · exact (rel_down _ r s c d rr cc).2 ((ex_down f r s c d rr cc).2 he)
    · exact (rel_up _ s r d c rr cc).2 ((ex_up f s r d c rr cc).2 he)

theorem extract_horizontal {h : ℕ} (f : Cell h → Cell h) (ok : ∀ p, Permitted p (f p))
    (r : Fin h) (c d : Fin 5) (w : (extract f).2 r c = some d) :
    c.val ≤ d.val+1 ∧ d.val ≤ c.val+1 := by
  have hr := ok (r,c)
  rw [(ex_same ..).1 w] at hr
  simpa [Permitted] using hr

theorem extract_unique {h : ℕ} (f : Cell h → Cell h) (g : Raw h)
    (hzero : g.1 0 = blank) (hlast : g.1 (Fin.last h) = blank)
    (hg : ∀ p q, Rel g p q ↔ f p = q) : g = extract f := by
  apply Prod.ext
  · funext k
    by_cases hz : k.val = 0
    · have ek : k = 0 := Fin.ext hz; subst k; rw [hzero,extract_first]
    by_cases he : k.val = h
    · have ek : k = Fin.last h := Fin.ext he; subst k; rw [hlast,extract_last]
    have hk : 0 < k.val ∧ k.val < h := by omega
    let r := prev k hk
    let s := nextRow k hk
    have er : r.succ = k := Fin.ext (by simp [r, prev]; omega)
    have es : s.castSucc = k := rfl
    have rr : r.val+1=s.val := by simp [r,s,prev,nextRow]; omega
    apply Prod.ext
    · funext j
      have hr := (rel_down g r s (lc j) (hc j) rr rfl).symm.trans (hg (r,lc j) (s,hc j))
      apply Bool.eq_iff_iff.mpr
      simp only [extract, dif_pos hk, decide_eq_true_eq]
      rw [er] at hr
      have hl : low (g.1 k).1 (lc j) = (g.1 k).1 j := by
        unfold low
        rw [dif_pos (show (lc j).val < 3 from j.isLt)]
        rfl
      rw [hl] at hr
      exact hr
    · funext j
      have hr := (rel_up g r s (lc j) (hc j) rr rfl).symm.trans (hg (s,hc j) (r,lc j))
      apply Bool.eq_iff_iff.mpr
      simp only [extract, dif_pos hk, decide_eq_true_eq]
      rw [es] at hr
      simpa [high,hc] using hr
  · funext r c
    have he (d : Fin 5) := (rel_same g r c d).symm.trans ((hg (r,c) (r,d)).trans (ex_same f r c d).symm)
    cases u : g.2 r c with
    | none => cases v : (extract f).2 r c with
              | none => rfl
              | some d => simpa [u] using (he d).2 v
    | some d => exact ((he d).1 u).symm
end HardinStrip

namespace HardinStrip
open Finset

theorem config_of_perm {h : ℕ} (σ : Perms h) :
    ∃! g : Config h, ∀ p q, Rel g.1 p q ↔ σ.1 p = q := by
  classical
  let g := extract (σ.1 : Cell h → Cell h)
  have hz := extract_first (σ.1 : Cell h → Cell h)
  have hl := extract_last (σ.1 : Cell h → Cell h)
  have rel := extract_rel (σ.1 : Cell h → Cell h) σ.2
  have hg : Good g := by
    refine ⟨hz,hl,?_⟩
    intro r
    refine ⟨extract_horizontal _ σ.2 r,?_,?_⟩
    · intro c
      rw [← row_card g hz hl (r,c)]
      apply card_eq_one.mpr
      refine ⟨σ.1 (r,c),?_⟩
      ext p
      simp only [mem_filter,mem_univ,true_and,mem_singleton,g,rel]
      exact eq_comm
    · intro d
      refine (col_card g hz hl (r,d)).symm.trans ?_
      have hc (p : Cell h) : Rel g p (r,d) ↔ p = σ.1.symm (r,d) :=
        (rel p (r,d)).trans σ.1.eq_symm_apply.symm
      apply card_eq_one.mpr
      refine ⟨σ.1.symm (r,d),?_⟩
      ext p
      simp only [mem_filter,mem_univ,true_and,mem_singleton,hc]
  refine ⟨⟨g,hg⟩,rel,?_⟩
  intro y hy
  exact Subtype.ext (extract_unique _ _ y.2.1 y.2.2.1 hy)
end HardinStrip

namespace HardinStrip
open Finset

private theorem existsUnique_of_one {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    (card : (univ.filter P).card = 1) : ∃! x, P x := by
  classical
  obtain ⟨x,e⟩ := Finset.card_eq_one.mp card
  have iff : ∀ y, P y ↔ y = x := by
    intro y; simpa only [Finset.mem_filter, Finset.mem_univ, true_and,Finset.mem_singleton] using (show y ∈ univ.filter P ↔ y ∈ ({x} : Finset α) by rw [e])
  exact ⟨x,(iff x).mpr rfl, fun y a => (iff y).mp a⟩

private theorem perm_of_rel {α : Type*} (R : α → α → Prop)
    (row : ∀ p, ∃! q, R p q) (col : ∀ q, ∃! p, R p q) :
    ∃! σ : Equiv.Perm α, ∀ p q, R p q ↔ σ p = q := by
  classical
  let f := fun p => (row p).choose
  have spec (p q) : R p q ↔ f p = q :=
    ⟨fun h => ((row p).choose_spec.2 q h).symm,fun eq => eq ▸ (row p).choose_spec.1⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      exact (col (f a)).unique ((spec a _).mpr rfl) ((spec b _).mpr e.symm)
    · intro q; obtain ⟨p,hp,_⟩ := col q; exact ⟨p,(spec p q).mp hp⟩
  refine ⟨Equiv.ofBijective f bij,spec,?_⟩
  intro t ht; ext p
  exact (ht p (f p)).mp ((spec p _).mpr rfl)

theorem reconstruct {h : ℕ} (g : Config h) :
    ∃! σ : Perms h, ∀ p q, Rel g.val p q ↔ σ.val p = q := by
  classical
  obtain ⟨hz,hl,ht⟩ := g.property
  have row (p : Cell h) : ∃! q, Rel g.val p q :=
    existsUnique_of_one ((row_card g.val hz hl p).trans ((ht p.1).2.1 p.2))
  have col (q : Cell h) : ∃! p, Rel g.val p q :=
    existsUnique_of_one ((col_card g.val hz hl q).trans ((ht q.1).2.2 q.2))
  obtain ⟨σ, spec, uniq⟩ := perm_of_rel (Rel g.val) row col
  have bounded (p : Cell h) : Permitted p (σ p) := by
    rcases (spec p (σ p)).mpr rfl with ⟨r,w⟩|⟨r,c,_⟩|⟨r,c,_⟩
    · exact Or.inl ⟨r,(ht p.1).1 _ _ w⟩
    · exact Or.inr (Or.inl ⟨r,c⟩)
    · exact Or.inr (Or.inr ⟨r,c⟩)
  exact ⟨⟨σ,bounded⟩,spec,fun t H => Subtype.ext (uniq t.val H)⟩

private noncomputable def equivOfRelation {α β : Type*} (R : α → β → Prop)
    (a : ∀ x, ∃! y, R x y) (b : ∀ y, ∃! x, R x y) : α ≃ β where
  toFun x := (a x).choose
  invFun y := (b y).choose
  left_inv x := ((b _).choose_spec.2 x (a x).choose_spec.1).symm
  right_inv y := ((a _).choose_spec.2 y (b y).choose_spec.1).symm

theorem card_config (extract : ∀ {h} (σ : Perms h), ∃! g : Config h,
      ∀ p q, Rel g.val p q ↔ σ.val p = q) (n : ℕ) :
    OMA.S_oeis_a264337.a n = Nat.card (Config (n+1)) := by
  classical
  let e : {σ : Equiv.Perm (Cell (n+1)) // ∀ p, OMA.S_oeis_a264337.allowedStep p (σ p)}
      ≃ Perms (n+1) := Equiv.subtypeEquivRight (fun σ => by
    apply forall_congr'; intro p
    simp only [OMA.S_oeis_a264337.allowedStep,Permitted,Fin.ext_iff]
    omega)
  unfold OMA.S_oeis_a264337.a
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact e.trans (equivOfRelation (fun σ g => ∀ p q, Rel g.val p q ↔ σ.val p = q)
    extract reconstruct)

end HardinStrip

/- Propagation of a recurrence verified for whole boundary-count vectors. -/
namespace HardinVector

theorem propagate {ι : Type*} [Fintype ι] (M : ι → ι → ℕ) (V : ℕ → ι → ℕ)
    (step : ∀ h t, V (h+1) t = ∑ s, V h s * M s t)
    (seed : ∀ t, V 3 t = 19 * V 2 t + 16 * V 1 t) :
    ∀ n t, V (n+3) t = 19 * V (n+2) t + 16 * V (n+1) t := by
  intro n
  induction n with
  | zero => exact seed
  | succ n ih =>
    intro t
    rw [step (n+3),step (n+2),step (n+1)]
    simp only [ih,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
end HardinVector

namespace HardinStrip
open Finset

private def pick (s t : State) (c : Fin 5) : Finset (Option (Fin 5)) :=
  univ.filter fun v =>
    (∀ j : Fin 5, v = some j → c.val ≤ j.val+1 ∧ j.val ≤ c.val+1) ∧
    (high s.2 c).toNat + (low t.1 c).toNat + v.isSome.toNat = 1

private def lastOK (s t : State) (w : Row) :=
  ∀ j, (high s.1 j).toNat + (low t.2 j).toNat +
    (univ.filter (fun c => w c = some j)).card = 1

private instance (s t : State) (w : Row) : Decidable (lastOK s t w) :=
  inferInstanceAs (Decidable (∀ j, (high s.1 j).toNat + (low t.2 j).toNat +
    (univ.filter (fun c => w c = some j)).card = 1))

def rowSet (s t : State) : Finset Row :=
  (Fintype.piFinset (pick s t)).filter (lastOK s t)

theorem rowSet_spec (s t : State) (w : Row) : w ∈ rowSet s t ↔ TileOK s t w := by
  simp only [rowSet,mem_filter,Fintype.mem_piFinset,pick,mem_univ,true_and,lastOK,TileOK]
  aesop

theorem tile_count (s t : State) : Nat.card (Tile s t) = (rowSet s t).card := by
  let e : Tile s t ≃ ↥(rowSet s t) := Equiv.subtypeEquivRight (fun w => (rowSet_spec s t w).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,Fintype.card_coe]

private def bits (f : Fin 3 → Bool) := (f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat
def index (s : State) := 8*bits s.1 + bits s.2

private def data1 : Array ℕ := #[8, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 2, 0, 0, 0, 0, 3, 3, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2]
private def v1 (s : State) : ℕ := data1[index s]!

private def data2 : Array ℕ := #[181, 0, 0, 0, 0, 0, 0, 0, 0, 105, 76, 0, 29, 0, 0, 0, 0, 76, 76, 0, 29, 0, 0, 0, 0, 0, 0, 76, 0, 29, 0, 0, 0, 29, 29, 0, 58, 0, 0, 0, 0, 0, 0, 29, 0, 29, 29, 0, 0, 0, 0, 0, 0, 29, 29, 0, 0, 0, 0, 0, 0, 0, 0, 29]
private def v2 (s : State) : ℕ := data2[index s]!

private def data3 : Array ℕ := #[3567, 0, 0, 0, 0, 0, 0, 0, 0, 2075, 1492, 0, 583, 0, 0, 0, 0, 1492, 1492, 0, 583, 0, 0, 0, 0, 0, 0, 1492, 0, 583, 0, 0, 0, 583, 583, 0, 1166, 0, 0, 0, 0, 0, 0, 583, 0, 583, 583, 0, 0, 0, 0, 0, 0, 583, 583, 0, 0, 0, 0, 0, 0, 0, 0, 583]
private def v3 (s : State) : ℕ := data3[index s]!

noncomputable def iterate (v : State → ℕ) (t : State) := ∑ s : State, v s * Nat.card (Tile s t)

private def fastStep (v : State → ℕ) (t : State) :=
  ∑ s : State, if v s = 0 then 0 else v s * (rowSet s t).card

private theorem iterate_eq (v : State → ℕ) (t : State) : iterate v t = fastStep v t := by
  unfold iterate fastStep
  apply sum_congr rfl
  intro s _
  split_ifs with h
  · simp [h]
  · rw [tile_count]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem init_data : ∀ t : State, (rowSet blank t).card = v1 t := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem second_data : ∀ t : State, fastStep v1 t = v2 t := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem third_data : ∀ t : State, fastStep v2 t = v3 t := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem linear_data : ∀ t : State, v3 t = 19*v2 t + 16*v1 t := by decide +kernel

theorem vector_facts (V : ℕ → State → ℕ)
    (v0 : ∀ t, V 0 t = if t = blank then 1 else 0)
    (step : ∀ h t, V (h+1) t = ∑ s, V h s * Nat.card (Tile s t)) :
    V 1 blank = 8 ∧ V 2 blank = 181 ∧
    ∀ n, V (n+3) blank = 19*V (n+2) blank + 16*V (n+1) blank := by
  have h1 : V 1 = v1 := by
    funext t
    rw [step 0]
    simp only [v0,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact (tile_count blank t).trans (init_data t)
  have h2 : V 2 = v2 := by
    funext t
    rw [step 1,h1]
    exact (iterate_eq v1 t).trans (second_data t)
  have h3 : V 3 = v3 := by
    funext t
    rw [step 2,h2]
    exact (iterate_eq v2 t).trans (third_data t)
  refine ⟨h1 ▸ (by decide),h2 ▸ (by decide),?_⟩
  intro n
  apply HardinVector.propagate (fun s t => Nat.card (Tile s t)) V step
  simpa only [h1,h2,h3] using linear_data
end HardinStrip

/- Split a row chain at its final row, retaining its preceding cut state. -/
namespace HardinStrip

def EndGood {h : ℕ} (t : State) (g : Raw h) : Prop :=
  g.1 0 = blank ∧ g.1 (Fin.last h) = t ∧
  ∀ i, TileOK (g.1 i.castSucc) (g.1 i.succ) (g.2 i)
abbrev Prefix (h : ℕ) (t : State) := {g : Raw h // EndGood t g}

private def cut {h : ℕ} {t : State} (p : Prefix (h+1) t) :
    Σ s : State, Prefix h s × Tile s t := by
  let g := p.1
  let b : Fin (h+1) → State := fun i => g.1 i.castSucc
  let r : Fin h → Row := fun i => g.2 i.castSucc
  refine ⟨b (Fin.last h), ⟨(b,r), p.2.1,rfl, fun i => p.2.2.2 i.castSucc⟩,
    ⟨g.2 (Fin.last h), ?_⟩⟩
  have hl := p.2.2.2 (Fin.last h)
  simpa only [Fin.succ_last,p.2.2.1] using hl

private def extend {h : ℕ} {t : State} (q : Σ s : State, Prefix h s × Tile s t) :
    Prefix (h+1) t := by
  rcases q with ⟨s,⟨g,hg⟩,⟨w,hw⟩⟩
  let b : Fin (h+1+1) → State := Fin.snoc (α := fun _ => State) g.1 t
  let r : Fin (h+1) → Row := Fin.snoc (α := fun _ => Row) g.2 w
  refine ⟨(b,r), ?_, ?_, ?_⟩
  · change Fin.snoc (α := fun _ => State) g.1 t 0 = blank
    simpa only [Fin.snoc_apply_zero] using hg.1
  · change Fin.snoc (α := fun _ => State) g.1 t (Fin.last (h+1)) = t
    simp
  · intro i
    change TileOK (Fin.snoc (α := fun _ => State) g.1 t i.castSucc) (Fin.snoc (α := fun _ => State) g.1 t i.succ) (Fin.snoc (α := fun _ => Row) g.2 w i)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last,Fin.snoc_castSucc,Fin.succ_last,hg.2.1] using hw
    · simpa only [Fin.snoc_castSucc,Fin.succ_castSucc] using hg.2.2 j

private theorem pair_heq {h : ℕ} {s u t : State} (hs : s = u)
    {g : Prefix h s} {g' : Prefix h u} {w : Tile s t} {w' : Tile u t}
    (hg : g.1 = g'.1) (hw : w.1 = w'.1) : HEq (g,w) (g',w') := by
  subst u
  exact heq_of_eq (Prod.ext (Subtype.ext hg) (Subtype.ext hw))

private def chainEquiv (h : ℕ) (t : State) :
    Prefix (h+1) t ≃ Σ s : State, Prefix h s × Tile s t where
  toFun := cut
  invFun := extend
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      induction i using Fin.lastCases with
      | last => simpa [extend,cut] using p.2.2.1.symm
      | cast j => simp [extend,cut]
    · funext i
      induction i using Fin.lastCases <;> simp [extend,cut]
  right_inv q := by
    rcases q with ⟨s,⟨g,hg⟩,⟨w,hw⟩⟩
    obtain ⟨b,r⟩ := g
    rcases hg with ⟨first,last,tiles⟩
    dsimp at last
    subst s
    simp [extend,cut]
    apply pair_heq <;> simp

noncomputable def ways (h : ℕ) (t : State) := Nat.card (Prefix h t)

theorem ways_step (h : ℕ) (t : State) :
    ways (h+1) t = ∑ s, ways h s * Nat.card (Tile s t) := by
  classical
  unfold ways
  rw [Nat.card_congr (chainEquiv h t),Nat.card_sigma]
  simp only [Nat.card_prod]
theorem ways_zero (t : State) : ways 0 t = if t = blank then 1 else 0 := by
  classical
  by_cases he : t = blank
  · subst t
    rw [if_pos rfl]
    apply Nat.card_eq_one_iff_exists.mpr
    let empty : Prefix 0 blank := ⟨(fun _ => blank,Fin.elim0),rfl,rfl,fun i => i.elim0⟩
    refine ⟨empty,fun g => ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · funext i
      have : i = 0 := Fin.eq_zero _
      subst i
      exact g.2.1
    · funext i
      exact i.elim0
  · rw [if_neg he]
    let : IsEmpty (Prefix 0 t) := ⟨fun g => he (g.2.2.1.symm.trans g.2.1)⟩
    exact Nat.card_of_isEmpty
end HardinStrip

namespace HardinStrip
open OMA.S_oeis_a264337

theorem source_numbers
    (bridge : ∀ n, a n = Nat.card (Config (n+1))) :
    a 0 = 8 ∧ a 1 = 181 ∧ ∀ n, a (n+2) = 19*a (n+1) + 16*a n := by
  have same (n : ℕ) : a n = ways (n+1) blank := bridge n
  have h := vector_facts ways ways_zero ways_step
  exact ⟨(same 0).trans h.1,(same 1).trans h.2.1,fun n => by
    simpa only [same] using h.2.2 n⟩
end HardinStrip

namespace HardinFinish
open OMA.S_oeis_a264337 PowerSeries

private theorem series {f : ℕ → ℕ} (h0 : f 0 = 8) (h1 : f 1 = 181)
    (rec : ∀ n, f (n+2) = 19*f (n+1)+16*f n) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (f n : ℤ)) *
        (1 - 19 * (X : PowerSeries ℤ) - 16 * X^2) = X * (181 + 128*X) := by
  let F : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (f n : ℤ))
  change F * _ = _
  have lhs : F * (1 - 19*(X : PowerSeries ℤ) - 16*X^2) =
      F - C (19:ℤ)*(F*X^1) - C (16:ℤ)*(F*X^2) := by
    norm_num
    ring
  have rhs : (X : PowerSeries ℤ)*(181+128*X) = C (181:ℤ)*X^1 + C (128:ℤ)*X^2 := by
    norm_num
    ring
  rw [lhs,rhs]
  ext n
  rw [map_sub,map_sub,map_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  simp only [coeff_C_mul,coeff_mul_X_pow',F,coeff_mk]
  obtain _|_|_|k := n
  · norm_num
  · norm_num [h1]
  · have h2 := rec 0
    norm_num [h0,h1] at h2
    norm_num [h2,h1]
  · have hr := rec (k+1)
    push_cast [hr]
    simp at *

private noncomputable def rootPlus : ℝ := (19 + 5*Real.sqrt 17)/2
private noncomputable def rootMinus : ℝ := (19 - 5*Real.sqrt 17)/2
private noncomputable def closed (n : ℕ) : ℝ :=
  (rootMinus^n*(-21+4*Real.sqrt 17) + (21+4*Real.sqrt 17)*rootPlus^n) / Real.sqrt 17

theorem source_of_rec (h0 : a 0 = 8) (h1 : a 1 = 181)
    (rec : ∀ n, a (n+2) = 19*a (n+1)+16*a n) : type_of% @OMA.S_oeis_a264337.main := by
  have sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have nz : Real.sqrt 17 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hp : rootPlus^2 = 19*rootPlus+16 := by unfold rootPlus; linear_combination (25/4 : ℝ) * sq
  have hm : rootMinus^2 = 19*rootMinus+16 := by unfold rootMinus; linear_combination (25/4 : ℝ) * sq
  have hc (n : ℕ) : closed (n+2) = 19*closed (n+1)+16*closed n := by
    simp only [closed, pow_add, pow_one, hp,hm]
    ring
  have he (n : ℕ) : (a n : ℝ) = closed n := by
    induction n using Nat.twoStepInduction with
    | zero => rw [h0]; unfold closed; norm_num; field_simp; ring
    | one => rw [h1]; unfold closed rootPlus rootMinus; norm_num; field_simp; ring
    | more n ih ih' =>
      rw [rec,hc]
      push_cast
      rw [ih,ih']
  refine ⟨?_,series h0 h1 rec,?_⟩
  · intro n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    simpa [Nat.add_comm] using rec t
  · intro n _
    rw [he]
    simp only [closed,rootMinus,rootPlus,div_pow,zpow_neg,zpow_natCast]
    ring
end HardinFinish

theorem OMA.solution : type_of% @OMA.S_oeis_a264337.main := by
  obtain ⟨h0,h1,rec⟩ := HardinStrip.source_numbers (HardinStrip.card_config HardinStrip.config_of_perm)
  exact HardinFinish.source_of_rec h0 h1 rec

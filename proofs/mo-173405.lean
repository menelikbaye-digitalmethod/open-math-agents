import OMAStatements.S_mo_173405
import Mathlib
open OMA.S_mo_173405
private theorem inner {U : Type*} {e : U → U → Prop} {b y o n : U} (ho : ∀ k, ¬ e k o) (hn : ∀ k, e k n ↔ k = o) (h : Trans e b) (hy : e y b) : DefSub e b y := by
  classical
  have hs : ∀ k, e k n → k = o := fun k hk => (hn k).1 hk
  have ev (s v : U) : EvalAt e n s o v ↔ s = v := by
    unfold EvalAt
    rw [if_pos hs]
  have he : e o n := (hn o).2 rfl
  have nat : Natural e n := by
    unfold Natural OMA.S_mo_173405.Ord OMA.S_mo_173405.Trans OMA.S_mo_173405.Sub OMA.S_mo_173405.Succ
    grind
  refine ⟨n,o,b,y,nat,he,?_,h y hy,?_,?_⟩
  · intro s
    simp [show ∃ i, ∀ k, e k n ↔ k = i from ⟨o,hn⟩]
  · intro F hf
    apply hf.1 y
    refine ⟨o,he,Or.inr (Or.inr (Or.inr ⟨y,hy,?_⟩))⟩
    intro s
    simp only [ev, exists_eq_left']
    exact ⟨fun hs => ⟨h y hy s hs,hs⟩,And.right⟩
  · intro z
    simp [ev]
private theorem bound {U : Type*} {e : U → U → Prop} {m x : U} (hx : DefSub e m x) : Sub e x m := by
  classical
  obtain ⟨n,i,D,R,_,hi,hs,hr,_,hx⟩ := hx
  intro z hz
  obtain ⟨s,hR,hv⟩ := (hx z).1 hz
  have hd := (hs s).1 (hr s hR)
  unfold EvalAt at hv
  split at hv
  · rename_i h
    have H : ∃ j, ∀ k, e k n ↔ k = j := ⟨i, fun k => ⟨h k,fun eq => eq ▸ hi⟩⟩
    simpa [H,hv] using hd
  · rename_i h
    have H : ¬ ∃ j, ∀ k, e k n ↔ k = j := by grind
    simp only [if_neg H] at hd
    obtain ⟨p,hp,hpair⟩ := hv
    obtain ⟨j,w,hj,hw,hp'⟩ := hd.1 p hp
    unfold PairCode at hpair hp'
    obtain ⟨s,hs,hsi,⟨d,hd,hdi,hp⟩⟩ := hpair
    obtain ⟨s',hs',hsi',⟨d',hd',hdi',hp'⟩⟩ := hp'
    have H₁ := (hp _).1 hs'
    have H₂ := (hp _).1 hd'
    have H₃ := (hp' _).1 hs
    have H₄ := (hp' _).1 hd
    have A := (hsi i).2 rfl
    have B := (hsi' j).2 rfl
    have C := (hdi z).2 (Or.inr rfl)
    have D' := (hdi' w).2 (Or.inr rfl)
    have I := hdi j
    have J := hdi' z
    have K := hsi w
    have L := hsi' z
    have M := hsi j
    have N := hsi' i
    have O := hdi w
    grind
 theorem OMA.solution : type_of% @OMA.S_mo_173405.main := by
  classical
  intro U e extensionality ⟨o,n,ho,hn⟩ reg sep inter cut vl x
  obtain ⟨a,g,i,m,H,hi,hm,hx⟩ := vl x
  have allT : ∀ j b, e j a → At e g j b → Trans e b := by
    intro j b hj hb
    by_contra hbad
    obtain ⟨s,hs⟩ := sep a g
    obtain ⟨k,hk,minK⟩ := reg s ⟨j,(hs j).2 ⟨hj,b,hb,hbad⟩⟩
    obtain ⟨hka,d,hd,hn'⟩ := (hs k).1 hk
    have ih : ∀ l q, e l k → At e g l q → Trans e q := by
      intro l q hl hq
      by_contra h
      exact minK l hl ((hs l).2 ⟨H.1.1 k hka l hl,q,hq,h⟩)
    obtain ⟨step,lim⟩ := H.2.2 k d hka hd
    apply hn'
    intro y hy z hz
    by_cases h : ∃ l, e l k ∧ Succ e l k
    · obtain ⟨l,hl,sl⟩ := h
      obtain ⟨q,hq,_⟩ := H.2.1 l (H.1.1 k hka l hl)
      have eqn := step l q hl sl hq
      exact (eqn z).2 (inner ho hn (ih l q hl hq) (bound ((eqn y).1 hy) z hz))
    · obtain ⟨l,hl,q,hq,hyq⟩ := (lim h y).1 hy
      exact (lim h z).2 ⟨l,hl,q,hq,ih l q hl hq y hyq z hz⟩
  have ht := allT i m hi hm
  refine ⟨⟨m,hx,ht⟩,?_⟩
  obtain ⟨c,hc⟩ := cut m x
  refine ⟨c,?_,?_,?_⟩
  · intro y hy z hz
    obtain ⟨hym, hall⟩ := (hc y).1 hy
    exact (hc z).2 ⟨ht y hym z hz,fun b hb tb xb => tb y (hall b hb tb xb) z hz⟩
  · intro y hy
    exact (hc y).2 ⟨ht x hx y hy,fun b _ _ xb => xb y hy⟩
  · intro b tb xb y hy
    obtain ⟨d,hd⟩ := inter m b
    have dt : Trans e d := fun w hw z hz => (hd z).2 ⟨ht w ((hd w).1 hw).1 z hz, tb w ((hd w).1 hw).2 z hz⟩
    have xd : Sub e x d := fun z hz => (hd z).2 ⟨ht x hx z hz, xb z hz⟩
    exact ((hd y).1 (((hc y).1 hy).2 d (fun z hz => ((hd z).1 hz).1) dt xd)).2

import OMAReductions.R_Green14_W_3_13_R1_H1_R1
/-
158-site central-gap partition; this is a known finite Ramsey obstruction.
All144 directed nearest-red gap cases have independent complete native
certificates. H1 is the easy corner (12,13); the other hypotheses contain
nearly all of the verification workload. Individual kernel replays are
planned in bounded right-gap ranges. This is not a new van der Waerden value.
Credits: @ZedingZhang parent#5287; @NickLeko #3990; @dvolgyes #42842;
@PanPapag desk#34073 for the sharp158-site obstruction and the LRAT dead end.
All proof code and certificates here were written independently.
-/
namespace OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1
def H1 : Prop := ∀ c : Nat → Bool, (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c → (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c → (fun (c : Nat → Bool) (g h : Nat) => c (78-g)=true ∧ c 78=true ∧ c (78+h)=true ∧ (∀ p, 78-g<p → p<78 → c p=false) ∧ (∀ p, 78<p → p<78+h → c p=false)) c 12 13 → False
def H2 : Prop := ∀ (c : Nat → Bool) (g h : Nat), 0<g → g≤13 → 0<h → h≤4 → g≠h → h≠2 → (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c → (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c → c 80=false → (fun (c : Nat → Bool) (g h : Nat) => c (78-g)=true ∧ c 78=true ∧ c (78+h)=true ∧ (∀ p, 78-g<p → p<78 → c p=false) ∧ (∀ p, 78<p → p<78+h → c p=false)) c g h → False
def H3 : Prop := ∀ (c : Nat → Bool) (g h : Nat), 0<g → g≤13 → 0<h → 5≤h → h≤8 → g≠h → h≠2 → (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c → (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c → c 80=false → (fun (c : Nat → Bool) (g h : Nat) => c (78-g)=true ∧ c 78=true ∧ c (78+h)=true ∧ (∀ p, 78-g<p → p<78 → c p=false) ∧ (∀ p, 78<p → p<78+h → c p=false)) c g h → False
def H4 : Prop := ∀ (c : Nat → Bool) (g h : Nat), 0<g → g≤13 → 0<h → 9≤h → h≤13 → ¬(g=12 ∧ h=13) → g≠h → h≠2 → (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c → (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c → c 80=false → (fun (c : Nat → Bool) (g h : Nat) => c (78-g)=true ∧ c 78=true ∧ c (78+h)=true ∧ (∀ p, 78-g<p → p<78 → c p=false) ∧ (∀ p, 78<p → p<78+h → c p=false)) c g h → False
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_13_R1_H1_R1.H2 := by
  have center_of_gaps (atlas : (∀ (c : Nat → Bool) (g h : Nat), 0<g → g≤13 → 0<h → h≤13 → g≠h → h≠2 → (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c → (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c → c 80=false → (fun (c : Nat → Bool) (g h : Nat) => c (78-g)=true ∧ c 78=true ∧ c (78+h)=true ∧ (∀ p, 78-g<p → p<78 → c p=false) ∧ (∀ p, 78<p → p<78+h → c p=false)) c g h → False)) {c} (hf : (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c) (hh : (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c)
      (hc : c 78=true) (h80 : c 80=false) : False := by
    classical
    have leftExists : ∃ g : Nat, 0<g ∧ g≤13 ∧ c (78-g)=true := by
      obtain ⟨i,hi⟩ := hh 65 1 (by decide) (by decide)
      refine ⟨13-i.val,by omega,by omega,?_⟩
      simpa only [Nat.mul_one, show 78-(13-i.val)=65+i.val by omega] using hi
    have rightExists : ∃ h : Nat, 0<h ∧ h≤13 ∧ c (78+h)=true := by
      obtain ⟨i,hi⟩ := hh 79 1 (by decide) (by decide)
      refine ⟨i.val+1,by omega,by omega,?_⟩
      simpa only [Nat.mul_one, show 78+(i.val+1)=79+i.val by omega] using hi
    let g := Nat.find leftExists
    let h := Nat.find rightExists
    have hg : 0<g ∧ g≤13 ∧ c (78-g)=true := Nat.find_spec leftExists
    have hhg : 0<h ∧ h≤13 ∧ c (78+h)=true := Nat.find_spec rightExists
    have leftBlue (p : Nat) (hp : 78-g<p) (hq : p<78) : c p=false := by
      cases he : c p with
      | false => rfl
      | true =>
        have witness : 0<78-p ∧ 78-p≤13 ∧ c (78-(78-p))=true :=
          ⟨by omega,by omega,by simpa only [show 78-(78-p)=p by omega] using he⟩
        have := Nat.find_min' leftExists witness
        change g≤78-p at this
        omega
    have rightBlue (p : Nat) (hp : 78<p) (hq : p<78+h) : c p=false := by
      cases he : c p with
      | false => rfl
      | true =>
        have witness : 0<p-78 ∧ p-78≤13 ∧ c (78+(p-78))=true :=
          ⟨by omega,by omega,by simpa only [show 78+(p-78)=p by omega] using he⟩
        have := Nat.find_min' rightExists witness
        change h≤p-78 at this
        omega
    have different : g≠h := by
      intro eq
      have e := hf (78-g) 78 (78+h) (by omega) (by decide) (by omega)
        hg.2.2 hc hhg.2.2 (by omega)
      omega
    have nottwo : h≠2 := by
      intro eq
      have red80 : c 80=true := by simpa [eq] using hhg.2.2
      rw [h80] at red80
      cases red80
    exact atlas c g h hg.1 hg.2.1 hhg.1 hhg.2.1 different nottwo hf hh h80
      ⟨hg.2.2,hc,hhg.2.2,leftBlue,rightBlue⟩
  have center_to_leaf (atlas : (∀ (c : Nat → Bool) (g h : Nat), 0<g → g≤13 → 0<h → h≤13 → g≠h → h≠2 → (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c → (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c → c 80=false → (fun (c : Nat → Bool) (g h : Nat) => c (78-g)=true ∧ c 78=true ∧ c (78+h)=true ∧ (∀ p, 78-g<p → p<78 → c p=false) ∧ (∀ p, 78<p → p<78+h → c p=false)) c g h → False)) : OMA.R_Green14_W_3_13_R1_H1_R1.H2 := by
    classical
    intro L R _ _ hdisj hnot2
    let red (x : Nat) : Prop := x=78 ∨ (x<78 ∧ 78-x∈L) ∨ (78<x ∧ x-78∈R)
    change (∀ a d : Nat, 0<d → a+2*d≤157 → a+d≠78 →
      red a → red (a+d) → red (a+2*d) → False) →
      ∃ a d : Nat, 0<d ∧ a+12*d≤157 ∧ ∀ t : Fin 13, ¬red (a+t.val*d)
    intro hraw
    by_contra missing
    have noTriple (a d : Nat) (hd : 0<d) (he : a+2*d≤157)
        (h0 : red a) (h1 : red (a+d)) (h2 : red (a+2*d)) : False := by
      by_cases hm : a+d=78
      · have ha : a<78 := by omega
        have hz : 78<a+2*d := by omega
        have hl : 78-a∈L := by
          rcases h0 with h0 | ⟨h0,mem⟩ | ⟨h0,mem⟩
          · omega
          · exact mem
          · omega
        have hr : a+2*d-78∈R := by
          rcases h2 with h2 | ⟨h2,mem⟩ | ⟨h2,mem⟩
          · omega
          · omega
          · exact mem
        have eq : 78-a=a+2*d-78 := by omega
        exact Finset.disjoint_left.mp hdisj hl (eq.symm ▸ hr)
      · exact hraw a d hd he hm h0 h1 h2
    let c (x : Nat) : Bool := decide (red x)
    have h80 : c 80=false := by simp [c,red,hnot2]
    have hf : (fun c : Nat → Bool => ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z) c := by
      intro x y z hx hy hz hcx hcy hcz he
      have rx : red x := of_decide_eq_true hcx
      have ry : red y := of_decide_eq_true hcy
      have rz : red z := of_decide_eq_true hcz
      by_contra neq
      rcases lt_or_gt_of_ne neq with hlt | hgt
      · exact noTriple x (y-x) (by omega) (by omega) rx
          (by simpa only [show x+(y-x)=y by omega] using ry)
          (by simpa only [show x+2*(y-x)=z by omega] using rz)
      · exact noTriple z (y-z) (by omega) (by omega) rz
          (by simpa only [show z+(y-z)=y by omega] using ry)
          (by simpa only [show z+2*(y-z)=x by omega] using rx)
    have hh : (fun c : Nat → Bool => ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true) c := by
      intro a d hd he
      by_contra noPoint
      apply missing
      refine ⟨a,d,hd,by omega,?_⟩
      intro i hred
      apply noPoint
      refine ⟨i,?_⟩
      simpa only [c,decide_eq_true_eq] using hred
    exact center_of_gaps atlas hf hh (by change decide (red 78)=true; simp [red]) h80
  intro corner low middle high
  apply center_to_leaf
  intro c g h hg hg13 hh hh13 different nottwo hf hhit h80 hc
  by_cases eq : g=12 ∧ h=13
  · rcases eq with ⟨rfl,rfl⟩
    exact corner c hf hhit hc
  · by_cases hlo : h≤4
    · exact low c g h hg hg13 hh hlo different nottwo hf hhit h80 hc
    · by_cases hmid : h≤8
      · exact middle c g h hg hg13 hh (by omega) hmid different nottwo hf hhit h80 hc
      · exact high c g h hg hg13 hh (by omega) hh13 eq different nottwo hf hhit h80 hc
end OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1

import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1

/-!
# Affordable four- and five-state images on seven through twelve states

Credit: @wzcxykcywl233. The short fiber-collision, Pin compression and
singleton synchronization proofs are adapted from @neiam00 (#174417).
The five-label and four-label coloring argument is from section 50 of
cerny-proof-notes. The parent reduction is due to @NicholasWierenga (#141382).
-/
namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H1_R1

open Finset

/-- A short word makes the composite from a set of representatives to the fibers
of a surjection noninjective. The representatives may be any states. -/
theorem short_fiber_collision {α Q : Type*} [Fintype Q] {I : Type*} [Fintype I] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → I) (hf : Function.Surjective f) (e : I → Q) (hi : 2 ≤ Fintype.card I) :
    ∃ v : List α, v.length ≤ Fintype.card Q - Fintype.card I + 1 ∧
      ¬ Function.Injective (fun i => f (M.evalFrom (e i) v)) := by
  classical
  let Z : (I → ℚ) →ₗ[ℚ] ℚ := ∑ i : I, LinearMap.proj i
  have Z_apply (g : I → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : I, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let lift : Z.ker →ₗ[ℚ] (Q → ℚ) := (LinearMap.funLeft ℚ ℚ f).comp Z.ker.subtype
  let orbit (v : List α) (g : Z.ker) : Q → ℚ := fun q => g.val (f (M.evalFrom q v))
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (g : Z.ker), w.length ≤ k ∧ x = orbit w g}
  have gen (w : List α) (g : Z.ker) {k} (hw : w.length ≤ k) : orbit w g ∈ V k :=
    Submodule.subset_span ⟨w, g, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, g, hl, rfl⟩
    exact ⟨w, g, hl.trans h, rfl⟩
  have lift_inj : Function.Injective lift :=
    (LinearMap.funLeft_injective_of_surjective ℚ ℚ f hf).comp Subtype.val_injective
  have lift_le : LinearMap.range lift ≤ V 0 := by
    rintro _ ⟨g, rfl⟩
    exact gen [] g le_rfl
  have dim0 : Fintype.card I ≤ Module.finrank ℚ (V 0) + 1 := by
    have h1 := Submodule.finrank_mono lift_le
    rw [LinearMap.finrank_range_of_inj lift_inj] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker Z
    rw [Module.finrank_pi] at h2
    have h3 := Submodule.finrank_le (LinearMap.range Z)
    rw [Module.finrank_self] at h3
    omega
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp at hzero
    omega
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  let s := f z
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne s
  let g₀ : I → ℚ := fun i => (if i = s then 1 else 0) - (if i = t then 1 else 0)
  have hg₀ : g₀ ∈ Z.ker := by
    rw [LinearMap.mem_ker, Z_apply]
    simp [g₀, Finset.sum_sub_distrib]
  have escape : orbit r ⟨g₀, hg₀⟩ ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit, hz, g₀, s, Ne.symm ht] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r _ le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, g, hl, rfl⟩
        exact gen (a :: w) g (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) (g : Z.ker) : orbit w g ∈ V j := by
      induction w with
      | nil => exact gen [] g (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r _))
  have dim (j : ℕ) (hj : j ≤ d) : Fintype.card I + j ≤ Module.finrank ℚ (V j) + 1 := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q - Fintype.card I + 1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α) (g : Z.ker), w.length ≤ d ∧ orbit w g ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, g, hl, rfl⟩
    exact h w g hl
  obtain ⟨w, g, hw, hbad⟩ := witness
  refine ⟨w, hw.trans dlen, fun hinj => hbad ((memH _).mpr ?_)⟩
  let p : I ≃ I := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hinj)
  calc
    ∑ i, orbit w g (e i) = ∑ i, g.val (p i) := rfl
    _ = ∑ i, g.val i := p.sum_comp _
    _ = 0 := (Z_apply _).symm.trans g.property

/-- Pin's 1978 compression estimate. A word reaching k states can be replaced by
a lower-rank word whose length is at most twice its length plus n - k + 1. -/
theorem pin_image_compression {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hsync : M.IsSynchronizing) (u : List α)
    (hu : 2 ≤ (Finset.univ.image (fun q => M.evalFrom q u)).card) :
    ∃ w : List α, (Finset.univ.image (fun q => M.evalFrom q w)).card < (Finset.univ.image (fun q => M.evalFrom q u)).card ∧
      w.length ≤ 2 * u.length + (Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card) + 1 := by
  classical
  let R := Finset.univ.image (fun q => M.evalFrom q u)
  let f (q : Q) : R := ⟨M.evalFrom q u, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨v, hv, hcoll⟩ := short_fiber_collision M hsync f hsurj Subtype.val (by simpa only [Fintype.card_coe, R] using hu)
  let step (q : Q) := M.evalFrom (M.evalFrom q v) u
  have hnot : ¬ Set.InjOn step R := by
    intro hinj
    apply hcoll
    intro i j h
    exact Subtype.ext (hinj i.property j.property (congrArg Subtype.val h))
  have heq : Finset.univ.image (fun q => M.evalFrom q (u ++ v ++ u)) = R.image step := by
    ext q
    simp [R, step, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]
  refine ⟨u ++ v ++ u, ?_, ?_⟩
  · rw [heq]
    exact lt_of_le_of_ne Finset.card_image_le (fun h => hnot (Finset.injOn_of_card_image_eq h))
  · simp only [Fintype.card_coe] at hv
    simp only [List.length_append]
    change v.length ≤ Fintype.card Q - (Finset.univ.image (fun q => M.evalFrom q u)).card + 1 at hv
    omega

theorem sync_of_one {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q) {w : List α}
    (h : (Finset.univ.image (fun q => M.evalFrom q w)).card ≤ 1) : M.IsSynchronizingWord w := by
  refine ⟨M.evalFrom M.start w, fun q => ?_⟩
  apply Finset.card_le_one.mp h
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨M.start, Finset.mem_univ _, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem one_ok :
  let mate (a b i j : Fin 5) : Prop :=
    (i=a ∧ j=b) ∨ (i=b ∧ j=a)
  let one (a b i : Fin 5) : Fin 5 :=
    if i=b then a else i
  ∀ (a b : Fin 5), a≠b → (univ.image (one a b)).card=4 ∧ ∀ i j,one a b i=one a b j → i=j ∨ mate a b i j := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem two_ok :
  let mate (a b i j : Fin 5) : Prop :=
    (i=a ∧ j=b) ∨ (i=b ∧ j=a)
  let two (a b c d i : Fin 5) : Fin 5 :=
    if i=b then a else if i=d then c else i
  ∀ (a b c d : Fin 5), a≠b → a≠d → c≠b → c≠d → b≠d → (univ.image (two a b c d)).card=3 ∧ ∀ i j,two a b c d i=two a b c d j → i=j ∨ mate a b i j ∨ mate c d i j ∨ (a=c ∧ mate b d i j) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem paint :
  let edge4 (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
    if i=j then true else
    let lo := min i.val j.val
    let hi := max i.val j.val
    b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
       else if lo=1 then (if hi=2 then 3 else 4) else 5)
  ∀ b : Fin 6 → Bool, (∀ i j k : Fin 4,edge4 b i j=true ∨ edge4 b i k=true ∨ edge4 b j k=true) → ∃ p : Fin 4→Fin 2, ∀ i j,p i=p j → edge4 b i j=true := by
  decide +kernel

/- A five-state image gives three successive pair-compression budgets.
The last pair is colored on the actual four-state image reached by the word. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem five_word_cost {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 5 ≤ Fintype.card Q) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length ≤ 12*v.length+11*Fintype.card Q-34 := by
  classical
  let mate (a b i j : Fin 5) : Prop :=
    (i=a ∧ j=b) ∨ (i=b ∧ j=a)

  let one (a b i : Fin 5) : Fin 5 :=
    if i=b then a else i

  let two (a b c d i : Fin 5) : Fin 5 :=
    if i=b then a else if i=d then c else i

  let edge4 (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
    if i=j then true else
    let lo := min i.val j.val
    let hi := max i.val j.val
    b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
       else if lo=1 then (if hi=2 then 3 else 4) else 5)

  let Cheap (M : DFA α Q) (B : ℕ) (x y : Q) : Prop :=
    ∃ w : List α,w.length ≤ B ∧ M.evalFrom x w=M.evalFrom y w

  let PairIn (M : DFA α Q) (k B : ℕ) : Prop :=
    ∀ e : Fin k → Q,Function.Injective e → ∃ i j,i≠j ∧ Cheap M B (e i) (e j)

  have cheapRefl (M : DFA α Q) (B : ℕ) (x : Q) : Cheap M B x x := ⟨[],by simp,rfl⟩

  have cheapSymm {M : DFA α Q} {B : ℕ} {x y : Q} (h : Cheap M B x y) : Cheap M B y x := by
    obtain ⟨u,ul,eq⟩ := h
    exact ⟨u,ul,eq.symm⟩

  have pack (M : DFA α Q) (e : Fin 5 → Q) (p : Fin 5 → Fin 5) (k B : ℕ)
      (size : (univ.image p).card=k)
      (merge : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
      ∃ c : Fin 5 → Fin k,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
    classical
    let P := univ.image p
    let ix : P ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact size)
    let pick (i : Fin 5) : P := ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
    refine ⟨fun i => ix (pick i),?_,fun i j h => merge i j (congrArg Subtype.val (ix.injective h))⟩
    intro y
    obtain ⟨i,_,hi⟩ := mem_image.mp (ix.symm y).property
    have eq : pick i=ix.symm y := Subtype.ext hi
    exact ⟨i,by simp [eq]⟩

  have flip {M : DFA α Q} {B : ℕ} {e : Fin 5 → Q} {a b i j : Fin 5}
      (edge : Cheap M B (e a) (e b)) (matchEdge : mate a b i j) :
      Cheap M B (e i) (e j) := by
    rcases matchEdge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge
    · exact (cheapSymm edge)

  have colorFour (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
      (hit : PairIn M 5 B) :
      ∃ c : Fin 5 → Fin 4,Function.Surjective c ∧ ∀ i j,c i=c j → Cheap M B (e i) (e j) := by
    obtain ⟨a,b,ab,edge⟩ := hit e ei
    obtain ⟨card,classes⟩ := one_ok a b ab
    apply pack M e _ _ B card
    intro i j eq
    rcases classes i j eq with rfl|pair
    · exact cheapRefl _ _ _
    · exact flip edge pair

  have twoColors (M : DFA α Q) (e : Fin 5 → Q) (B : ℕ) (a b c d : Fin 5)
      (ab : a≠b) (ad : a≠d) (cb : c≠b) (cd : c≠d) (bd : b≠d)
      (first : Cheap M B (e a) (e b)) (second : Cheap M B (e c) (e d))
      (together : a=c → Cheap M B (e b) (e d)) :
      ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
    obtain ⟨card,classes⟩ := two_ok a b c d ab ad cb cd bd
    apply pack M e _ _ B card
    intro i j eq
    rcases classes i j eq with rfl|p|p|⟨same,p⟩
    · exact cheapRefl _ _ _
    · exact flip first p
    · exact flip second p
    · exact flip (together same) p

  have colorThree (M : DFA α Q) (e : Fin 5 → Q) (ei : Function.Injective e) (B : ℕ)
      (hit : PairIn M 4 B) :
      ∃ col : Fin 5 → Fin 3,Function.Surjective col ∧ ∀ i j,col i=col j → Cheap M B (e i) (e j) := by
    have away (x : Fin 5) : ∃ a b : Fin 5,a≠b ∧ a≠x ∧ b≠x ∧ Cheap M B (e a) (e b) := by
      obtain ⟨i,j,diff,edge⟩ := hit (e ∘ x.succAbove) (ei.comp Fin.succAbove_right_injective)
      exact ⟨_,_,fun eq => diff (Fin.succAbove_right_injective eq),Fin.succAbove_ne x i,
        Fin.succAbove_ne x j,edge⟩
    obtain ⟨a,b,ab,_,_,first⟩ := away 0
    obtain ⟨c,d,cd,ca,da,second⟩ := away a
    by_cases sep : c≠b ∧ d≠b
    · exact twoColors M e B a b c d ab da.symm sep.1 cd sep.2.symm first second (fun eq => (ca eq.symm).elim)
    have join (a b c d : Fin 5) (cd : c≠d) (ca : c≠a) (da : d≠a) (no : ¬(c≠b ∧ d≠b))
        (edge : Cheap M B (e c) (e d)) : ∃ u,u≠a ∧ u≠b ∧ Cheap M B (e b) (e u) := by
      by_cases eq : c=b
      · subst c;exact ⟨d,da,cd.symm,edge⟩
      · have v : d=b := by by_contra h;exact no ⟨eq,h⟩
        subst d;exact ⟨c,ca,eq,(cheapSymm edge)⟩
    obtain ⟨u,ua,ub,bu⟩ := join a b c d cd ca da sep second
    obtain ⟨s,t,st,sb,tb,third⟩ := away b
    by_cases sep2 : s≠a ∧ t≠a
    · exact twoColors M e B a b s t ab sep2.2.symm sb st tb.symm first third (fun eq => (sep2.1 eq.symm).elim)
    obtain ⟨v,vb,va,av⟩ := join b a s t st sb tb sep2 third
    by_cases uv : u=v
    · subst v
      exact twoColors M e B a b a u ab ua.symm ab ua.symm ub.symm first av (fun _ => bu)
    · exact twoColors M e B b u a v ub.symm vb.symm ua.symm va.symm uv bu av (fun eq => (ab eq.symm).elim)

  have drop (M : DFA α Q) (k B : ℕ) (hit : PairIn M k B)
      (T : Finset Q) (le : T.card ≤ k) : ∃ u : List α,u.length ≤ B ∧
        (T.image (fun x => M.evalFrom x u)).card ≤ k-1 := by
    classical
    by_cases small : T.card<k
    · exact ⟨[],by simp,by simpa using (show T.card ≤ k-1 by omega)⟩
    have sz : T.card=k := by omega
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,diff,u,ul,eq⟩ := hit (fun i => (ix.symm i).val)
      (fun _ _ h => ix.symm.injective (Subtype.ext h))
    refine ⟨u,ul,?_⟩
    let a (x : Q) := M.evalFrom x u
    have less : (T.image a).card<T.card := lt_of_le_of_ne card_image_le (fun h =>
      diff (ix.symm.injective (Subtype.ext ((card_image_iff.mp h) (ix.symm i).property (ix.symm j).property eq))))
    change (T.image a).card ≤ k-1
    omega

  have rankTwoOfTower (M : DFA α Q) (hn : 5 ≤ Fintype.card Q)
      (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5)
      (a : PairIn M 5 (v.length+Fintype.card Q-4))
      (b : PairIn M 4 (2*v.length+2*Fintype.card Q-7))
      (c : PairIn M 3 (3*v.length+3*Fintype.card Q-9)) :
      ∃ u : List α,(univ.image (fun q => M.evalFrom q u)).card ≤ 2 ∧
        u.length ≤ 7*v.length+6*Fintype.card Q-20 := by
    obtain ⟨u,ul,hu⟩ := drop M 5 _ a _ hv
    obtain ⟨w,wl,hw⟩ := drop M 4 _ b _ hu
    obtain ⟨z,zl,hz⟩ := drop M 3 _ c _ hw
    exact ⟨v++u++w++z,by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hz,
      by simp only [List.length_append];omega⟩

  have everyThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
      Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
    classical
    by_contra! bad
    obtain ⟨xy,xz,yz⟩ := bad
    have xy' : ¬ Cheap M B y x := fun a => xy (cheapSymm a)
    have xz' : ¬ Cheap M B z x := fun a => xz (cheapSymm a)
    have yz' : ¬ Cheap M B z y := fun a => yz (cheapSymm a)
    have nxy : x≠y := fun e => xy (e ▸ cheapRefl _ _ _)
    have nxz : x≠z := fun e => xz (e ▸ cheapRefl _ _ _)
    have nyz : y≠z := fun e => yz (e ▸ cheapRefl _ _ _)
    have nyx := nxy.symm
    have nzx := nxz.symm
    have nzy := nyz.symm
    let s : Fin 3→Q := ![x,y,z]
    have si : Function.Injective s := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all [s]
    obtain ⟨i,j,diff,ed⟩ := h s si
    fin_cases i <;> fin_cases j <;> simp_all [s]

  have color (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (e : Fin 4→Q) :
      ∃ p : Fin 4→Fin 2,∀ i j,p i=p j → Cheap M B (e i) (e j) := by
    classical
    let bit (i j : Fin 4) := decide (Cheap M B (e i) (e j))
    let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
    have sym (i j : Fin 4) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
      ⟨cheapSymm,cheapSymm⟩
    have eqv (i j : Fin 4) : edge4 b i j=true ↔ Cheap M B (e i) (e j) := by
      fin_cases i <;> fin_cases j <;>
        first | exact iff_of_true (by rfl) (cheapRefl _ _ _)
              | simpa [edge4,b,bit] using sym _ _

    have ok : ∀ i j k : Fin 4,edge4 b i j=true ∨ edge4 b i k=true ∨ edge4 b j k=true := by
      intro i j k
      simpa only [eqv] using everyThree M h (e i) (e j) (e k)
    obtain ⟨p,hp⟩ := paint b ok
    exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩

  have labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
      (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
      ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
    classical
    let S := univ.image (fun q => M.evalFrom q v)
    obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
    exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

  have step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
      (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
      (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
      PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
    classical
    intro s _
    have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
        ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
      by_cases full : Function.Surjective (p ∘ c)
      · simpa using short_fiber_collision M hs (p ∘ c) full s (by simpa)
      · refine ⟨[],by simp,?_⟩
        intro inj
        apply full
        intro y
        obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
        exact ⟨s x,by simpa using hx⟩
    obtain ⟨u,ul,bad⟩ := collision
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,diff⟩ := bad
    obtain ⟨z,zl,hit⟩ := easy _ _ eq
    exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
      by simpa only [DFA.evalFrom_of_append,ent] using hit⟩

  have reset (M : DFA α Q) (hs : M.IsSynchronizing)
      (hn : 5≤Fintype.card Q) (v : List α) (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 5) :
      ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤12*v.length+11*Fintype.card Q-34 := by
    classical
    obtain ⟨e,ei,c,ent⟩ := labels M v 5 hn hv
    have a := step M hs (k:=5) (by decide) e v c ent id 0
      (fun i j eq => by change i=j at eq;subst j;exact cheapRefl _ _ _)
    rw [show v.length+(Fintype.card Q-5+1)+0=v.length+Fintype.card Q-4 by omega] at a
    obtain ⟨p,_,cp⟩ := colorFour M e ei _ a
    have b := step M hs (k:=4) (by decide) e v c ent p _ cp
    rw [show v.length+(Fintype.card Q-4+1)+(v.length+Fintype.card Q-4)=2*v.length+2*Fintype.card Q-7 by omega] at b
    obtain ⟨q,_,cq⟩ := colorThree M e ei _ b
    have d := step M hs (k:=3) (by decide) e v c ent q _ cq
    rw [show v.length+(Fintype.card Q-3+1)+(2*v.length+2*Fintype.card Q-7)=3*v.length+3*Fintype.card Q-9 by omega] at d
    obtain ⟨u,ul,ru⟩ := drop M 5 _ a _ hv
    let z := v++u
    have rz : (univ.image (fun q => M.evalFrom q z)).card≤4 := by
      simpa [z,image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
    obtain ⟨f,_,g,ent4⟩ := labels M z 4 (by omega) rz
    obtain ⟨paint,easy⟩ := color M d f
    have pair := step M hs (k:=2) (by decide) f z g ent4 paint _ easy
    obtain ⟨w,rw2,wl⟩ := rankTwoOfTower M hn v hv a b d
    obtain ⟨fin,fl,stop⟩ := drop M 2 _ pair _ rw2
    have zl : z.length≤2*v.length+Fintype.card Q-4 := by
      simp only [z,List.length_append];omega
    refine ⟨w++fin,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using stop),?_⟩
    simp only [List.length_append]
    omega

  exact reset M hs hn v hv


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem four_word_cost {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)
    (hs : M.IsSynchronizing) (hn : 4 ≤ Fintype.card Q) (v : List α)
    (hv : (univ.image (fun q => M.evalFrom q v)).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 7*v.length+6*Fintype.card Q-14 := by
  classical
  let edge4 (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
    if i=j then true else
    let lo := min i.val j.val
    let hi := max i.val j.val
    b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
       else if lo=1 then (if hi=2 then 3 else 4) else 5)

  let Cheap (M : DFA α Q) (B : ℕ) (x y : Q) : Prop :=
    ∃ w : List α,w.length ≤ B ∧ M.evalFrom x w=M.evalFrom y w

  let PairIn (M : DFA α Q) (k B : ℕ) : Prop :=
    ∀ e : Fin k → Q,Function.Injective e → ∃ i j,i≠j ∧ Cheap M B (e i) (e j)

  have cheapRefl (M : DFA α Q) (B : ℕ) (x : Q) : Cheap M B x x := ⟨[],by simp,rfl⟩

  have cheapSymm {M : DFA α Q} {B : ℕ} {x y : Q} (h : Cheap M B x y) : Cheap M B y x := by
    obtain ⟨u,ul,eq⟩ := h
    exact ⟨u,ul,eq.symm⟩

  have drop (M : DFA α Q) (k B : ℕ) (hit : PairIn M k B)
      (T : Finset Q) (le : T.card ≤ k) : ∃ u : List α,u.length ≤ B ∧
        (T.image (fun x => M.evalFrom x u)).card ≤ k-1 := by
    classical
    by_cases small : T.card<k
    · exact ⟨[],by simp,by simpa using (show T.card ≤ k-1 by omega)⟩
    have sz : T.card=k := by omega
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,diff,u,ul,eq⟩ := hit (fun i => (ix.symm i).val)
      (fun _ _ h => ix.symm.injective (Subtype.ext h))
    refine ⟨u,ul,?_⟩
    let a (x : Q) := M.evalFrom x u
    have less : (T.image a).card<T.card := lt_of_le_of_ne card_image_le (fun h =>
      diff (ix.symm.injective (Subtype.ext ((card_image_iff.mp h) (ix.symm i).property (ix.symm j).property eq))))
    change (T.image a).card ≤ k-1
    omega

  have everyThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
      Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
    classical
    by_contra! bad
    obtain ⟨xy,xz,yz⟩ := bad
    have xy' : ¬ Cheap M B y x := fun a => xy (cheapSymm a)
    have xz' : ¬ Cheap M B z x := fun a => xz (cheapSymm a)
    have yz' : ¬ Cheap M B z y := fun a => yz (cheapSymm a)
    have nxy : x≠y := fun e => xy (e ▸ cheapRefl _ _ _)
    have nxz : x≠z := fun e => xz (e ▸ cheapRefl _ _ _)
    have nyz : y≠z := fun e => yz (e ▸ cheapRefl _ _ _)
    have nyx := nxy.symm
    have nzx := nxz.symm
    have nzy := nyz.symm
    let s : Fin 3→Q := ![x,y,z]
    have si : Function.Injective s := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all [s]
    obtain ⟨i,j,diff,ed⟩ := h s si
    fin_cases i <;> fin_cases j <;> simp_all [s]

  have color (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (e : Fin 4→Q) :
      ∃ p : Fin 4→Fin 2,∀ i j,p i=p j → Cheap M B (e i) (e j) := by
    classical
    let bit (i j : Fin 4) := decide (Cheap M B (e i) (e j))
    let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
    have sym (i j : Fin 4) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
      ⟨cheapSymm,cheapSymm⟩
    have eqv (i j : Fin 4) : edge4 b i j=true ↔ Cheap M B (e i) (e j) := by
      fin_cases i <;> fin_cases j <;>
        first | exact iff_of_true (by rfl) (cheapRefl _ _ _)
              | simpa [edge4,b,bit] using sym _ _

    have ok : ∀ i j k : Fin 4,edge4 b i j=true ∨ edge4 b i k=true ∨ edge4 b j k=true := by
      intro i j k
      simpa only [eqv] using everyThree M h (e i) (e j) (e k)
    obtain ⟨p,hp⟩ := paint b ok
    exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩

  have labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
      (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
      ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
    classical
    let S := univ.image (fun q => M.evalFrom q v)
    obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
    let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
    exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

  have step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
      (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
      (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
      PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
    classical
    intro s _
    have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
        ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
      by_cases full : Function.Surjective (p ∘ c)
      · simpa using short_fiber_collision M hs (p ∘ c) full s (by simpa)
      · refine ⟨[],by simp,?_⟩
        intro inj
        apply full
        intro y
        obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
        exact ⟨s x,by simpa using hx⟩
    obtain ⟨u,ul,bad⟩ := collision
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,diff⟩ := bad
    obtain ⟨z,zl,hit⟩ := easy _ _ eq
    exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
      by simpa only [DFA.evalFrom_of_append,ent] using hit⟩


  obtain ⟨e,ei,c,ent⟩ := labels M v 4 hn hv
  have a := step M hs (k:=4) (by decide) e v c ent id 0
    (fun i j eq => by change i=j at eq;subst j;exact cheapRefl _ _ _)
  rw [show v.length+(Fintype.card Q-4+1)+0=v.length+Fintype.card Q-3 by omega] at a
  obtain ⟨i,j,ij,edge⟩ := a e ei
  have threeTable : ∀ i j : Fin 4, i≠j → ∃ p : Fin 4→Fin 3,
      ∀ x y, p x=p y → x=y ∨ (x=i ∧ y=j) ∨ (x=j ∧ y=i) := by decide +kernel
  obtain ⟨p,hp⟩ := threeTable i j ij
  have easy (x y : Fin 4) (eq:p x=p y) : Cheap M (v.length+Fintype.card Q-3) (e x) (e y) := by
    rcases hp x y eq with h|⟨h,k⟩|⟨h,k⟩
    · rw [h];exact cheapRefl _ _ _
    · simpa only [h,k] using edge
    · simpa only [h,k] using cheapSymm edge
  have b := step M hs (k:=3) (by decide) e v c ent p _ easy
  rw [show v.length+(Fintype.card Q-3+1)+(v.length+Fintype.card Q-3)=2*v.length+2*Fintype.card Q-5 by omega] at b
  obtain ⟨col,hcol⟩ := color M b e
  have d := step M hs (k:=2) (by decide) e v c ent col _ hcol
  rw [show v.length+(Fintype.card Q-2+1)+(2*v.length+2*Fintype.card Q-5)=3*v.length+3*Fintype.card Q-6 by omega] at d
  obtain ⟨u,ul,hu⟩ := drop M 4 _ a _ hv
  obtain ⟨w,wl,hw⟩ := drop M 3 _ b _ hu
  obtain ⟨z,zl,hz⟩ := drop M 2 _ d _ hw
  refine ⟨v++u++w++z,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hz),?_⟩
  simp only [List.length_append]
  omega

def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → Fintype.card σ ≤ 12 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    Fintype.card σ ≤ 10 → (∃ a : α, (univ.image (fun q => M.step q a)).card = 5) →
    (∀ v : List α, 7*v.length + 6*Fintype.card σ - 14 ≤ (Fintype.card σ - 1)^2 →
      5 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] [DecidableEq σ] (M : DFA α σ),
    7 ≤ Fintype.card σ → Fintype.card σ ≤ 12 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧
      w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (∀ a : α, 6 ≤ (univ.image (fun q => M.step q a)).card) →
    (∀ v : List α, 7*v.length + 6*Fintype.card σ - 14 ≤ (Fintype.card σ - 1)^2 →
      5 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    (∀ v : List α, 12*v.length + 11*Fintype.card σ - 34 ≤ (Fintype.card σ - 1)^2 →
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro small high α Q inst M hn hn12 hs reach hard norank3
  classical
  by_cases has4 : ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card ≤ 4 ∧
      7*v.length + 6*Fintype.card Q - 14 ≤ (Fintype.card Q - 1)^2
  · obtain ⟨v,rank,paid⟩ := has4
    obtain ⟨w,hw,price⟩ := four_word_cost M hs (by omega) v rank
    exact ⟨w,hw,price.trans paid⟩
  have no4 (v : List α) (paid : 7*v.length + 6*Fintype.card Q - 14 ≤ (Fintype.card Q - 1)^2) :
      5 ≤ (univ.image (fun q => M.evalFrom q v)).card := by
    by_contra! bad
    exact has4 ⟨v,by omega,paid⟩
  by_cases has5 : ∃ v : List α, (univ.image (fun q => M.evalFrom q v)).card ≤ 5 ∧
      12*v.length + 11*Fintype.card Q - 34 ≤ (Fintype.card Q - 1)^2
  · obtain ⟨v,rank,paid⟩ := has5
    obtain ⟨w,hw,price⟩ := five_word_cost M hs (by omega) v rank
    exact ⟨w,hw,price.trans paid⟩
  have no5 (v : List α) (paid : 12*v.length + 11*Fintype.card Q - 34 ≤ (Fintype.card Q - 1)^2) :
      6 ≤ (univ.image (fun q => M.evalFrom q v)).card := by
    by_contra! bad
    exact has5 ⟨v,by omega,paid⟩
  have single (a : α) : 5 ≤ (univ.image (fun q => M.step q a)).card := by
    change 5 ≤ (univ.image (fun q => M.evalFrom q [a])).card
    apply no4
    simp only [List.length_singleton]
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
    rw [hj, show 7+j-1=j+6 by omega,show (j+6)^2=j*j+12*j+36 by ring]
    omega
  by_cases low : ∃ a : α, (univ.image (fun q => M.step q a)).card = 5
  · by_cases large : 11 ≤ Fintype.card Q
    · obtain ⟨a,ha⟩ := low
      apply False.elim (has5 ⟨[a],by change (univ.image (fun q => M.step q a)).card≤5;omega,?_⟩)
      simp only [List.length_singleton]
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le large
      rw [hj, show 11+j-1=j+10 by omega,show (j+10)^2=j*j+20*j+100 by ring]
      omega
    · exact small M hn hn12 hs reach hard norank3 (by omega) low no4 no5
  · apply high M hn hn12 hs reach hard norank3 _ no4 no5
    intro a
    have h := single a
    by_contra! bad
    exact low ⟨a,by omega⟩

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H1_R1

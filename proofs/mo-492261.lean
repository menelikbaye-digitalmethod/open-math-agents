import OMAStatements.S_mo_492261

/-!
The compact approximation data used below are related to the bases in Paul Taylor,
*Computably Based Locally Compact Spaces*, sections 11 and 14–15
<https://www.paultaylor.eu/ASD/comblc/>.

The proof takes all finite-law codes at once. Each actual space is a closed fiber
of the Hausdorff code projection. To prove local compactness in the total space,
we take ultrafilter limits in a product of discrete coordinates and then round
the resulting prime filter while preserving a specified compact witness.
-/

open Set Filter TopologicalSpace Topology

namespace MO492261

universe u

/-- Formal names for basis opens, including names for the witnesses in the code laws. -/
inductive Ix where
  | bot | top | basic (n : ℕ)
  | meet (a b : Ix) | join (a b : Ix)
  | shrink (i j b : Ix)
  | left (a b d : Ix) | right (a b d : Ix)
  deriving Encodable

inductive Key where
  | le (a b : Ix)
  | way (a b : Ix)
  | cover (i j b : Ix)
  deriving Encodable

abbrev Raw := Key → Bool

def Le (c : Raw) (a b : Ix) : Prop := c (.le a b) = true
def Way (c : Raw) (a b : Ix) : Prop := c (.way a b) = true
def Cover (c : Raw) (i j b : Ix) : Prop := c (.cover i j b) = true

/-- A bounded distributive preorder of opens, their compact approximation relation,
and the filters of open neighborhoods of the named compact sets. -/
structure Laws (c : Raw) : Prop where
  refl (a) : Le c a a
  trans (a b d) : Le c a b → Le c b d → Le c a d
  bot (a) : Le c .bot a
  top (a) : Le c a .top
  meetLeft (a b) : Le c (.meet a b) a
  meetRight (a b) : Le c (.meet a b) b
  leMeet (a b d) : Le c a b → Le c a d → Le c a (.meet b d)
  joinLeft (a b) : Le c a (.join a b)
  joinRight (a b) : Le c b (.join a b)
  joinLe (a b d) : Le c a d → Le c b d → Le c (.join a b) d
  distrib (a b p q) : Le c (.meet (.join a p) (.join b q)) (.join (.join a b) (.meet p q))
  wayLe (a b) : Way c a b → Le c a b
  wayMono (a b d e) : Le c a b → Way c b d → Le c d e → Way c a e
  wayJoin (a b d) : Way c a d → Way c b d → Way c (.join a b) d
  wayBot : Way c .bot .bot
  splitLeft (a b d) : Way c a (.join b d) → Way c (.left a b d) b
  splitRight (a b d) : Way c a (.join b d) → Way c (.right a b d) d
  splitWay (a b d) : Way c a (.join b d) → Way c a (.join (.left a b d) (.right a b d))
  coverTop (i j) : Cover c i j .top
  coverMono (i j a b) : Cover c i j a → Le c a b → Cover c i j b
  coverMeet (i j a b) : Cover c i j a → Cover c i j b → Cover c i j (.meet a b)
  shrinkCover (i j b) : Cover c i j b → Cover c i j (.shrink i j b)
  shrinkWay (i j b) : Cover c i j b → Way c (.shrink i j b) b
  witness (a b) : Way c a b → Cover c a b b
  witnessWay (a b d) : Way c a b → Cover c a b d → Way c a d

abbrev Code := {c : Raw // Laws c}

theorem Laws.interpolate {c : Raw} (h : Laws c) {a b : Ix} (hab : Way c a b) :
    ∃ d, Way c a d ∧ Way c d b :=
  ⟨.shrink a b b, h.witnessWay a b _ hab (h.shrinkCover a b b (h.witness a b hab)),
    h.shrinkWay a b b (h.witness a b hab)⟩

theorem clopenAtom {X : Type*} [TopologicalSpace X] {f : X → Bool} (hf : Continuous f) :
    IsClopen {x | f x = true} :=
  (isClopen_discrete ({true} : Set Bool)).preimage hf

theorem clopenAnd {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) : IsClopen {x | P x ∧ Q x} :=
  hP.inter hQ

theorem clopenOr {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) : IsClopen {x | P x ∨ Q x} :=
  hP.union hQ

theorem clopenNot {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (hP : IsClopen {x | P x}) : IsClopen {x | ¬ P x} := hP.compl

theorem clopenImp {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) : IsClopen {x | P x → Q x} := by
  classical
  simpa only [imp_iff_not_or] using clopenOr (clopenNot hP) hQ

theorem clopenIff {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) : IsClopen {x | P x ↔ Q x} := by
  simpa only [iff_iff_implies_and_implies] using clopenAnd (clopenImp hP hQ) (clopenImp hQ hP)

theorem closeProperty {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    (hx : x ∈ closure S) {P : X → Prop} (hP : ∀ y ∈ S, P y)
    (hclosed : IsClopen {y | P y}) : P x :=
  closure_minimal hP hclosed.1 hx

theorem isClosed_codes : IsClosed {c : Raw | Laws c} := by
  apply closure_subset_iff_isClosed.mp
  intro c hc
  change Laws c
  constructor
  · intro a; exact closeProperty hc (fun _ h => h.refl a) (clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.trans a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a; exact closeProperty hc (fun _ h => h.bot a) (clopenAtom (continuous_apply _))
  · intro a; exact closeProperty hc (fun _ h => h.top a) (clopenAtom (continuous_apply _))
  · intro a b; exact closeProperty hc (fun _ h => h.meetLeft a b) (clopenAtom (continuous_apply _))
  · intro a b; exact closeProperty hc (fun _ h => h.meetRight a b) (clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.leMeet a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b; exact closeProperty hc (fun _ h => h.joinLeft a b) (clopenAtom (continuous_apply _))
  · intro a b; exact closeProperty hc (fun _ h => h.joinRight a b) (clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.joinLe a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b p q; exact closeProperty hc (fun _ h => h.distrib a b p q) (clopenAtom (continuous_apply _))
  · intro a b; refine closeProperty hc (fun _ h => h.wayLe a b) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b d e; refine closeProperty hc (fun _ h => h.wayMono a b d e) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.wayJoin a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · exact closeProperty hc (fun _ h => h.wayBot) (clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.splitLeft a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.splitRight a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.splitWay a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro i j; exact closeProperty hc (fun _ h => h.coverTop i j) (clopenAtom (continuous_apply _))
  · intro i j a b; refine closeProperty hc (fun _ h => h.coverMono i j a b) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro i j a b; refine closeProperty hc (fun _ h => h.coverMeet i j a b) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro i j b; refine closeProperty hc (fun _ h => h.shrinkCover i j b) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro i j b; refine closeProperty hc (fun _ h => h.shrinkWay i j b) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b; refine closeProperty hc (fun _ h => h.witness a b) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))
  · intro a b d; refine closeProperty hc (fun _ h => h.witnessWay a b d) (by repeat' first | apply clopenImp | exact clopenAtom (continuous_apply _))

instance : CompactSpace Code := isCompact_iff_compactSpace.mp isClosed_codes.isCompact

instance : SecondCountableTopology Code :=
  Subtype.secondCountableTopology {c : Raw | Laws c}

structure Prime (c : Raw) (P : Ix → Prop) : Prop where
  bot : ¬ P .bot
  top : P .top
  mono (a b) : Le c a b → P a → P b
  meet (a b) : P (.meet a b) ↔ P a ∧ P b
  join (a b) : P (.join a b) ↔ P a ∨ P b

def Rounded (c : Raw) (P : Ix → Prop) : Prop := ∀ b, P b → ∃ a, P a ∧ Way c a b

structure RoundedIdeal (c : Raw) (J : Set Ix) : Prop where
  bot : Ix.bot ∈ J
  lower {a b} : Le c a b → b ∈ J → a ∈ J
  join {a b} : a ∈ J → b ∈ J → Ix.join a b ∈ J
  round {a} : a ∈ J → ∃ b ∈ J, Way c a b

/-- A limit of prime filters can be rounded without losing any of the open neighborhoods
of a prescribed compact witness. -/
theorem roundPrime {c : Raw} (h : Laws c) (i j : Ix) {I : Ix → Prop} (hI : Prime c I)
    (hIA : ∀ b, Cover c i j b → I b) :
    ∃ P : Ix → Prop, Prime c P ∧ Rounded c P ∧
      (∀ b, Cover c i j b → P b) ∧ (∀ b, P b → I b) := by
  classical
  let A := Cover c i j
  let D : Set Ix := {a | ∃ b, ¬ I b ∧ Way c a b}
  let G : Set (Set Ix) := {J | RoundedIdeal c J ∧ ∀ a ∈ J, ¬ A a}
  have hD : D ∈ G := by
    refine ⟨⟨⟨.bot, hI.bot, h.wayBot⟩, ?_, ?_, ?_⟩, ?_⟩
    · rintro a b hab ⟨d, hId, hbd⟩
      exact ⟨d, hId, h.wayMono _ _ _ _ hab hbd (h.refl _)⟩
    · rintro a b ⟨d, hId, had⟩ ⟨e, hIe, hbe⟩
      exact ⟨.join d e, fun hh => (hI.join _ _).mp hh |>.elim hId hIe,
        h.wayJoin _ _ _ (h.wayMono _ _ _ _ (h.refl _) had (h.joinLeft _ _))
          (h.wayMono _ _ _ _ (h.refl _) hbe (h.joinRight _ _))⟩
    · rintro a ⟨b, hb, hab⟩
      obtain ⟨d, had, hdb⟩ := h.interpolate hab
      exact ⟨d, ⟨b, hb, hdb⟩, had⟩
    · rintro a ⟨b, hb, hab⟩ ha
      exact hb (hI.mono _ _ (h.wayLe _ _ hab) (hIA _ ha))
  have chainBound : ∀ T ⊆ G, IsChain (· ⊆ ·) T → T.Nonempty →
      ∃ M ∈ G, ∀ J ∈ T, J ⊆ M := by
    rintro T hTG hchain ⟨J, hJT⟩
    refine ⟨⋃₀ T, ⟨⟨mem_sUnion.mpr ⟨J, hJT, (hTG hJT).1.bot⟩, ?_, ?_, ?_⟩, ?_⟩,
      fun _ hJT' => subset_sUnion_of_mem hJT'⟩
    · intro a b hab hb
      obtain ⟨M, hM, hbM⟩ := mem_sUnion.mp hb
      exact mem_sUnion.mpr ⟨M, hM, (hTG hM).1.lower hab hbM⟩
    · intro a b ha hb
      obtain ⟨M, hM, haM⟩ := mem_sUnion.mp ha
      obtain ⟨N, hN, hbN⟩ := mem_sUnion.mp hb
      rcases hchain.total hM hN with hMN | hNM
      · exact mem_sUnion.mpr ⟨N, hN, (hTG hN).1.join (hMN haM) hbN⟩
      · exact mem_sUnion.mpr ⟨M, hM, (hTG hM).1.join haM (hNM hbN)⟩
    · intro a ha
      obtain ⟨M, hM, haM⟩ := mem_sUnion.mp ha
      obtain ⟨b, hb, hab⟩ := (hTG hM).1.round haM
      exact ⟨b, mem_sUnion.mpr ⟨M, hM, hb⟩, hab⟩
    · intro a ha
      obtain ⟨M, hM, haM⟩ := mem_sUnion.mp ha
      exact (hTG hM).2 _ haM
  obtain ⟨J, hDJ, hmax⟩ := zorn_subset_nonempty G chainBound D hD
  have hJ := hmax.prop.1
  have hJA := hmax.prop.2
  let P : Ix → Prop := fun a => ∃ d, d ∉ J ∧ Way c d a
  have pMono : ∀ {a b}, Le c a b → P a → P b := by
    rintro a b hab ⟨d, hd, hda⟩
    exact ⟨d, hd, h.wayMono _ _ _ _ (h.refl _) hda hab⟩
  have hAP : ∀ b, A b → P b := by
    intro b hb
    exact ⟨.shrink i j b, fun hh => hJA _ hh (h.shrinkCover _ _ _ hb), h.shrinkWay _ _ _ hb⟩
  have hit : ∀ {a}, P a → ∃ b ∈ J, ∃ d, Way c d a ∧ A (.join b d) := by
    rintro a ⟨e, he, hea⟩
    let M : Set Ix := {x | ∃ b ∈ J, ∃ d, Way c d a ∧ Le c x (.join b d)}
    have hJM : J ⊆ M := fun b hb =>
      ⟨b, hb, .bot, h.wayMono _ _ _ _ (h.refl _) h.wayBot (h.bot _), h.joinLeft _ _⟩
    have heM : e ∈ M := ⟨.bot, hJ.bot, e, hea, h.joinRight _ _⟩
    have hM : RoundedIdeal c M := by
      refine ⟨hJM hJ.bot, ?_, ?_, ?_⟩
      · rintro x y hxy ⟨b, hb, d, hda, hy⟩
        exact ⟨b, hb, d, hda, h.trans _ _ _ hxy hy⟩
      · rintro x y ⟨b, hb, d, hda, hx⟩ ⟨b', hb', d', hd'a, hy⟩
        refine ⟨.join b b', hJ.join hb hb', .join d d', h.wayJoin _ _ _ hda hd'a, ?_⟩
        exact h.joinLe _ _ _
          (h.trans _ _ _ hx (h.joinLe _ _ _
            (h.trans _ _ _ (h.joinLeft _ _) (h.joinLeft _ _))
            (h.trans _ _ _ (h.joinLeft _ _) (h.joinRight _ _))))
          (h.trans _ _ _ hy (h.joinLe _ _ _
            (h.trans _ _ _ (h.joinRight _ _) (h.joinLeft _ _))
            (h.trans _ _ _ (h.joinRight _ _) (h.joinRight _ _))))
      · rintro x ⟨b, hb, d, hda, hx⟩
        obtain ⟨b', hb', hbb'⟩ := hJ.round hb
        obtain ⟨d', hdd', hd'a⟩ := h.interpolate hda
        refine ⟨.join b' d', ⟨b', hb', d', hd'a, h.refl _⟩, h.wayMono _ _ _ _ hx ?_ (h.refl _)⟩
        exact h.wayJoin _ _ _ (h.wayMono _ _ _ _ (h.refl _) hbb' (h.joinLeft _ _))
          (h.wayMono _ _ _ _ (h.refl _) hdd' (h.joinRight _ _))
    have hHit : ∃ x ∈ M, A x := by
      by_contra hnot
      have hMG : M ∈ G := ⟨hM, fun x hx ha => hnot ⟨x, hx, ha⟩⟩
      have hJM' := hmax.eq_of_le hMG hJM
      exact he (hJM'.symm ▸ heM)
    obtain ⟨x, ⟨b, hb, d, hd, hxd⟩, hxA⟩ := hHit
    exact ⟨b, hb, d, hd, h.coverMono _ _ _ _ hxA hxd⟩
  refine ⟨P, ⟨?_, hAP _ (h.coverTop _ _), fun _ _ => pMono, ?_, ?_⟩, ?_, hAP, ?_⟩
  · rintro ⟨d, hd, hdb⟩
    exact hd (hJ.lower (h.wayLe _ _ hdb) hJ.bot)
  · intro a b
    refine ⟨fun hp => ⟨pMono (h.meetLeft _ _) hp, pMono (h.meetRight _ _) hp⟩, ?_⟩
    rintro ⟨ha, hb⟩
    by_contra hn
    obtain ⟨p, hp, d, hda, hAd⟩ := hit ha
    obtain ⟨q, hq, e, heb, hAe⟩ := hit hb
    let s := Ix.join p q
    let t := Ix.meet d e
    have hAs : A (.join s t) := h.coverMono _ _ _ _ (h.coverMeet _ _ _ _ hAd hAe) (h.distrib _ _ _ _)
    let z := Ix.shrink i j (.join s t)
    have hAz : A z := h.shrinkCover _ _ _ hAs
    have hst : Way c z (.join s t) := h.shrinkWay _ _ _ hAs
    have hJs : Ix.left z s t ∈ J := hJ.lower (h.wayLe _ _ (h.splitLeft _ _ _ hst)) (hJ.join hp hq)
    have hJt : Ix.right z s t ∈ J := by
      by_contra hh
      have htab : Le c t (.meet a b) := h.leMeet _ _ _
        (h.trans _ _ _ (h.meetLeft _ _) (h.wayLe _ _ hda))
        (h.trans _ _ _ (h.meetRight _ _) (h.wayLe _ _ heb))
      exact hn ⟨_, hh, h.wayMono _ _ _ _ (h.refl _) (h.splitRight _ _ _ hst) htab⟩
    exact hJA _ (hJ.lower (h.wayLe _ _ (h.splitWay _ _ _ hst)) (hJ.join hJs hJt)) hAz
  · intro a b
    refine ⟨?_, fun hd => hd.elim (pMono (h.joinLeft _ _)) (pMono (h.joinRight _ _))⟩
    rintro ⟨d, hd, hdb⟩
    by_cases hl : Ix.left d a b ∈ J
    · right
      refine ⟨_, ?_, h.splitRight _ _ _ hdb⟩
      exact fun hr => hd (hJ.lower (h.wayLe _ _ (h.splitWay _ _ _ hdb)) (hJ.join hl hr))
    · exact Or.inl ⟨_, hl, h.splitLeft _ _ _ hdb⟩
  · rintro a ⟨d, hd, hda⟩
    obtain ⟨b, hdb, hba⟩ := h.interpolate hda
    exact ⟨b, ⟨d, hd, hdb⟩, hba⟩
  · rintro a ⟨d, hd, hda⟩
    exact by_contradiction fun ha => hd (hDJ ⟨a, ha, hda⟩)

/-- The universal space of rounded prime filters, with its code as a Hausdorff coordinate. -/
structure Uni where
  code : Code
  holds : Ix → Prop
  prime : Prime code.1 holds
  rounded : Rounded code.1 holds

def box (D : Set Code) (a : Ix) : Set Uni := {p | p.code ∈ D ∧ p.holds a}

def boxes : Set (Set Uni) := {s | ∃ (D : Set Code) (a : Ix), IsOpen D ∧ s = box D a}

instance : TopologicalSpace Uni := generateFrom boxes

theorem uniBasis : IsTopologicalBasis boxes := by
  have hu : (univ : Set Uni) ∈ boxes := by
    refine ⟨univ, .top, isOpen_univ, ?_⟩
    ext p
    simp [box, p.prime.top]
  rw [← insert_eq_of_mem hu]
  apply isTopologicalBasis_of_subbasis_of_inter rfl
  rintro _ ⟨D, a, hD, rfl⟩ _ ⟨E, b, hE, rfl⟩
  refine ⟨D ∩ E, .meet a b, hD.inter hE, ?_⟩
  ext p
  simp only [box, mem_ofPred_eq, mem_inter_iff, p.prime.meet]
  tauto

theorem isOpen_box {D : Set Code} (hD : IsOpen D) (a : Ix) : IsOpen (box D a) :=
  uniBasis.isOpen ⟨D, a, hD, rfl⟩

def pos (a : Ix) : Set Uni := {p | p.holds a}

theorem isOpen_pos (a : Ix) : IsOpen (pos a) := by
  simpa [pos, box] using isOpen_box isOpen_univ a

theorem code_continuous : Continuous Uni.code := by
  refine continuous_def.mpr fun D hD => ?_
  convert isOpen_box hD .top using 1
  ext p
  simp [box, p.prime.top]

theorem uni_ext {p q : Uni} (hc : p.code = q.code) (hF : p.holds = q.holds) : p = q := by
  cases p
  cases q
  cases hc
  cases hF
  rfl

instance : T0Space Uni := (t0Space_iff_inseparable _).2 fun _ _ h =>
  uni_ext (h.map code_continuous).eq (funext fun a => propext (h.mem_open_iff (isOpen_pos a)))

instance : SecondCountableTopology Uni := by
  let B := image2 box (countableBasis Code) (univ : Set Ix)
  have hB : IsTopologicalBasis B := by
    refine uniBasis.isTopologicalBasis_of_exists_subset ?_ ?_
    · rintro _ ⟨D, hD, a, -, rfl⟩
      exact isOpen_box ((isBasis_countableBasis _).isOpen hD) _
    · rintro _ ⟨D, a, hD, rfl⟩ p hp
      obtain ⟨E, hE, hpE, hED⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hp.1 hD
      exact ⟨box E a, ⟨E, hE, a, mem_univ _, rfl⟩, ⟨hpE, hp.2⟩,
        fun _ hq => ⟨hED hq.1, hq.2⟩⟩
  exact hB.secondCountableTopology ((countable_countableBasis _).image2 (countable_univ) box)

theorem hits_pos {S : Set Uni} {x : Uni} (hS : IsIrreducible S) (hx : x ∈ S)
    (hcode : ∀ p ∈ S, p.code = x.code) :
    Prime x.code.1 (fun a => (S ∩ pos a).Nonempty) ∧
      Rounded x.code.1 (fun a => (S ∩ pos a).Nonempty) := by
  constructor
  · constructor
    · rintro ⟨p, -, hp⟩; exact p.prime.bot hp
    · exact ⟨x, hx, x.prime.top⟩
    · rintro a b hab ⟨p, hpS, hpa⟩
      exact ⟨p, hpS, p.prime.mono a b (by rw [hcode p hpS]; exact hab) hpa⟩
    · intro a b
      constructor
      · rintro ⟨p, hpS, hp⟩
        obtain ⟨ha, hb⟩ := (p.prime.meet _ _).mp hp
        exact ⟨⟨p, hpS, ha⟩, ⟨p, hpS, hb⟩⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨p, hpS, hpa, hpb⟩ := hS.2 _ _ (isOpen_pos _) (isOpen_pos _) ha hb
        exact ⟨p, hpS, (p.prime.meet _ _).mpr ⟨hpa, hpb⟩⟩
    · intro a b
      constructor
      · rintro ⟨p, hpS, hp⟩
        rcases (p.prime.join _ _).mp hp with ha | hb
        · exact Or.inl ⟨p, hpS, ha⟩
        · exact Or.inr ⟨p, hpS, hb⟩
      · rintro (⟨p, hpS, hp⟩ | ⟨p, hpS, hp⟩)
        · exact ⟨p, hpS, (p.prime.join _ _).mpr (Or.inl hp)⟩
        · exact ⟨p, hpS, (p.prime.join _ _).mpr (Or.inr hp)⟩
  · rintro a ⟨p, hpS, ha⟩
    obtain ⟨b, hb, hba⟩ := p.rounded a ha
    exact ⟨b, ⟨p, hpS, hb⟩, by rw [← hcode p hpS]; exact hba⟩

instance : QuasiSober Uni where
  sober := by
    intro S hS hclosed
    obtain ⟨x, hx⟩ := hS.nonempty
    have hsub := (hS.image Uni.code code_continuous.continuousOn).2.subsingleton
    have hcode : ∀ p ∈ S, p.code = x.code := fun p hp =>
      hsub (mem_image_of_mem _ hp) (mem_image_of_mem _ hx)
    obtain ⟨hP, hR⟩ := hits_pos hS hx hcode
    let p : Uni := ⟨x.code, fun a => (S ∩ pos a).Nonempty, hP, hR⟩
    have hits : ∀ V : Set Uni, IsOpen V → (p ∈ V ↔ (S ∩ V).Nonempty) := by
      intro V hV
      constructor
      · intro hp
        obtain ⟨_, ⟨D, a, -, rfl⟩, ⟨hD, ha⟩, hDV⟩ := uniBasis.exists_subset_of_mem_open hp hV
        obtain ⟨q, hqS, hqa⟩ := ha
        exact ⟨q, hqS, hDV ⟨by simpa only [hcode q hqS] using hD, hqa⟩⟩
      · rintro ⟨q, hqS, hqV⟩
        obtain ⟨_, ⟨D, a, -, rfl⟩, ⟨hD, ha⟩, hDV⟩ := uniBasis.exists_subset_of_mem_open hqV hV
        exact hDV ⟨by simpa only [hcode q hqS] using hD, ⟨q, hqS, ha⟩⟩
    refine ⟨p, ?_⟩
    change closure {p} = S
    rw [← hclosed.closure_eq]
    ext q
    rw [mem_closure_iff, mem_closure_iff]
    constructor
    · intro h V hV hq
      obtain ⟨y, hyV, hy⟩ := h V hV hq
      obtain ⟨z, hzS, hzV⟩ := (hits V hV).mp ((mem_singleton_iff.mp hy) ▸ hyV)
      exact ⟨z, hzV, hzS⟩
    · intro h V hV hq
      obtain ⟨z, hzV, hzS⟩ := h V hV hq
      exact ⟨p, (hits V hV).mpr ⟨z, hzS, hzV⟩, mem_singleton _⟩

def window (D : Set Code) (i j : Ix) : Set Uni :=
  {p | p.code ∈ D ∧ ∀ b, Cover p.code.1 i j b → p.holds b}

abbrev DiscretePoints := Code × (Ix → Bool)

def weakWindow (D : Set Code) (i j : Ix) : Set DiscretePoints :=
  {p | p.1 ∈ D ∧ Prime p.1.1 (fun a => p.2 a = true) ∧
    ∀ b, Cover p.1.1 i j b → p.2 b = true}

theorem clopen_code (k : Key) : IsClopen {c : Code | c.1 k = true} :=
  clopenAtom ((continuous_apply k).comp continuous_subtype_val)

theorem clopen_code_fst (k : Key) : IsClopen {p : DiscretePoints | p.1.1 k = true} :=
  (clopen_code k).preimage continuous_fst

theorem clopen_point (a : Ix) : IsClopen {p : DiscretePoints | p.2 a = true} :=
  clopenAtom ((continuous_apply a).comp continuous_snd)

theorem isClosed_weakWindow {D : Set Code} (hD : IsClosed D) (i j : Ix) :
    IsClosed (weakWindow D i j) := by
  apply closure_subset_iff_isClosed.mp
  intro p hp
  refine ⟨closure_minimal (fun q hq => hq.1) (hD.preimage continuous_fst) hp,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact closeProperty hp (fun _ hq => hq.2.1.bot) (clopenNot (clopen_point _))
  · exact closeProperty hp (fun _ hq => hq.2.1.top) (clopen_point _)
  · intro a b
    exact closeProperty hp (fun _ hq => hq.2.1.mono a b)
      (clopenImp (clopen_code_fst _) (clopenImp (clopen_point _) (clopen_point _)))
  · intro a b
    exact closeProperty hp (fun _ hq => hq.2.1.meet a b)
      (clopenIff (clopen_point _) (clopenAnd (clopen_point _) (clopen_point _)))
  · intro a b
    exact closeProperty hp (fun _ hq => hq.2.1.join a b)
      (clopenIff (clopen_point _) (clopenOr (clopen_point _) (clopen_point _)))
  · intro b
    exact closeProperty hp (fun _ hq => hq.2.2 b)
      (clopenImp (clopen_code_fst _) (clopen_point _))

/-- A closed set of parameters and one compact witness yield a compact set in the total space. -/
theorem isCompact_window {D : Set Code} (hD : IsClosed D) (i j : Ix) :
    IsCompact (window D i j) := by
  classical
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun F hF => ?_
  let pack : Uni → DiscretePoints := fun p => (p.code, fun a => decide (p.holds a))
  have hp : weakWindow D i j ∈ F.map pack := by
    apply mem_of_superset hF
    intro p hp
    change pack p ∈ weakWindow D i j
    have he : ∀ a, (pack p).2 a = true ↔ p.holds a := fun a => decide_eq_true_iff
    refine ⟨hp.1, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact fun hh => p.prime.bot ((he _).mp hh)
    · exact (he _).mpr p.prime.top
    · intro a b hab hpa
      exact (he _).mpr (p.prime.mono _ _ hab ((he _).mp hpa))
    · intro a b; simpa only [he] using p.prime.meet a b
    · intro a b; simpa only [he] using p.prime.join a b
    · intro b hb; exact (he _).mpr (hp.2 b hb)
  obtain ⟨z, hz, hlim⟩ := (isClosed_weakWindow hD i j).isCompact.ultrafilter_le_nhds' (F.map pack) hp
  obtain ⟨P, hP, hround, hkeep, hsub⟩ := roundPrime z.1.2 i j hz.2.1 hz.2.2
  let p : Uni := ⟨z.1, P, hP, hround⟩
  refine ⟨p, ⟨hz.1, hkeep⟩, ?_⟩
  intro s hs
  obtain ⟨_, ⟨E, a, hE, rfl⟩, hp, hEs⟩ := uniBasis.mem_nhds_iff.mp hs
  have he : (Prod.fst ⁻¹' E ∩ {q : DiscretePoints | q.2 a = true}) ∈ 𝓝 z :=
    ((hE.preimage continuous_fst).inter (clopen_point a).2).mem_nhds ⟨hp.1, hsub _ hp.2⟩
  have hf := hlim he
  change pack ⁻¹' (Prod.fst ⁻¹' E ∩ {q : DiscretePoints | q.2 a = true}) ∈ (F : Filter Uni) at hf
  refine mem_of_superset hf fun q ⟨hqE, hqa⟩ => hEs ⟨hqE, ?_⟩
  exact decide_eq_true_iff.mp hqa

instance : LocallyCompactSpace Uni where
  local_compact_nhds := by
    intro p n hn
    obtain ⟨_, ⟨D, b, hD, rfl⟩, hp, hsub⟩ := uniBasis.mem_nhds_iff.mp hn
    obtain ⟨a, ha, hab⟩ := p.rounded b hp.2
    let E := D ∩ {c : Code | Way c.1 a b}
    have hE : IsOpen E := hD.inter (clopen_code (.way a b)).2
    obtain ⟨V, (hV : IsClopen V), hpV, hVE⟩ :=
      isTopologicalBasis_isClopen.exists_subset_of_mem_open (show p.code ∈ E from ⟨hp.1, hab⟩) hE
    refine ⟨window V a b, mem_of_superset ((isOpen_box hV.2 a).mem_nhds (show p ∈ box V a from ⟨hpV, ha⟩)) ?_,
      ?_, isCompact_window hV.1 a b⟩
    · intro q hq
      have hway : Way q.code.1 a b := (hVE hq.1).2
      exact ⟨hq.1, fun d hd => q.prime.mono _ _ (q.code.2.wayLe _ _ (q.code.2.witnessWay _ _ _ hway hd)) hq.2⟩
    · intro q hq
      have hqE := hVE hq.1
      exact hsub ⟨hqE.1, hq.2 _ (q.code.2.witness _ _ hqE.2)⟩

section Decode

variable {X : Type u} [TopologicalSpace X]

def Between (a b : Opens X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ (a : Set X) ⊆ K ∧ K ⊆ b

theorem between_bot (b : Opens X) : Between ⊥ b :=
  ⟨∅, isCompact_empty, empty_subset _, empty_subset _⟩

theorem between_join {a b d : Opens X} (ha : Between a d) (hb : Between b d) :
    Between (a ⊔ b) d := by
  obtain ⟨K, hK, haK, hKd⟩ := ha
  obtain ⟨L, hL, hbL, hLd⟩ := hb
  exact ⟨K ∪ L, hK.union hL, union_subset_union haK hbL, union_subset hKd hLd⟩

theorem shrinkOpen [LocallyCompactSpace X] {K : Set X} {b : Opens X} (hK : IsCompact K)
    (hKb : K ⊆ b) : ∃ a : Opens X, K ⊆ a ∧ Between a b := by
  obtain ⟨L, hL, hKL, hLb⟩ := exists_compact_between hK b.2 hKb
  exact ⟨⟨interior L, isOpen_interior⟩, hKL, L, hL, interior_subset, hLb⟩

theorem splitOpen [LocallyCompactSpace X] {K : Set X} {b d : Opens X}
    (hK : IsCompact K) (hKb : K ⊆ (b ⊔ d : Opens X)) :
    ∃ p q : Opens X, Between p b ∧ Between q d ∧ K ⊆ (p ⊔ q : Opens X) := by
  refine hK.induction_on (p := fun L => ∃ p q : Opens X,
    Between p b ∧ Between q d ∧ L ⊆ (p ⊔ q : Opens X)) ?_ ?_ ?_ ?_
  · exact ⟨⊥, ⊥, between_bot _, between_bot _, empty_subset _⟩
  · rintro L M hLM ⟨p, q, hp, hq, hM⟩
    exact ⟨p, q, hp, hq, hLM.trans hM⟩
  · rintro L M ⟨p, q, hp, hq, hL⟩ ⟨r, s, hr, hs, hM⟩
    refine ⟨p ⊔ r, q ⊔ s, between_join hp hr, between_join hq hs, ?_⟩
    intro x hx
    change (x ∈ p ∨ x ∈ r) ∨ (x ∈ q ∨ x ∈ s)
    rcases hx with h | h
    · have h' : x ∈ p ∨ x ∈ q := hL h
      tauto
    · have h' : x ∈ r ∨ x ∈ s := hM h
      tauto
  · intro x hx
    rcases (show x ∈ b ∨ x ∈ d from hKb hx) with hb | hd
    · obtain ⟨p, hp, hpb⟩ := shrinkOpen (b := b) isCompact_singleton (singleton_subset_iff.mpr hb)
      exact ⟨p, mem_nhdsWithin_of_mem_nhds (p.2.mem_nhds (hp (mem_singleton x))),
        p, ⊥, hpb, between_bot _, subset_union_left⟩
    · obtain ⟨q, hq, hqd⟩ := shrinkOpen (b := d) isCompact_singleton (singleton_subset_iff.mpr hd)
      exact ⟨q, mem_nhdsWithin_of_mem_nhds (q.2.mem_nhds (hq (mem_singleton x))),
        ⊥, q, between_bot _, hqd, subset_union_right⟩

noncomputable def pickCompact (a b : Opens X) : Set X := by
  classical
  exact if h : Between a b then h.choose else ∅

theorem pickCompact_spec {a b : Opens X} (h : Between a b) :
    IsCompact (pickCompact a b) ∧ (a : Set X) ⊆ pickCompact a b ∧ pickCompact a b ⊆ b := by
  classical
  simpa only [pickCompact, dif_pos h] using h.choose_spec

theorem pickCompact_compact (a b : Opens X) : IsCompact (pickCompact a b) := by
  classical
  by_cases h : Between a b
  · exact (pickCompact_spec h).1
  · simp [pickCompact, dif_neg h]

variable [LocallyCompactSpace X]

noncomputable def pickShrink (i j b : Opens X) : Opens X := by
  classical
  exact if h : pickCompact i j ⊆ b then (shrinkOpen (pickCompact_compact i j) h).choose else ⊥

theorem pickShrink_spec {i j b : Opens X} (h : pickCompact i j ⊆ b) :
    pickCompact i j ⊆ pickShrink i j b ∧ Between (pickShrink i j b) b := by
  classical
  simpa only [pickShrink, dif_pos h] using (shrinkOpen (pickCompact_compact i j) h).choose_spec

noncomputable def pickSplit (a b d : Opens X) : Opens X × Opens X := by
  classical
  exact if h : Between a (b ⊔ d) then
    ((splitOpen (pickCompact_spec h).1 (pickCompact_spec h).2.2).choose,
      (splitOpen (pickCompact_spec h).1 (pickCompact_spec h).2.2).choose_spec.choose)
  else (⊥, ⊥)

theorem pickSplit_spec {a b d : Opens X} (h : Between a (b ⊔ d)) :
    Between (pickSplit a b d).1 b ∧ Between (pickSplit a b d).2 d ∧
      Between a ((pickSplit a b d).1 ⊔ (pickSplit a b d).2) := by
  classical
  let w := splitOpen (pickCompact_spec h).1 (pickCompact_spec h).2.2
  have hw := w.choose_spec.choose_spec
  have he : pickSplit a b d = (w.choose, w.choose_spec.choose) := by simp [pickSplit, h]
  rw [he]
  exact ⟨hw.1, hw.2.1, pickCompact a (b ⊔ d), (pickCompact_spec h).1, (pickCompact_spec h).2.1, hw.2.2⟩

noncomputable def interp (g : ℕ → Opens X) : Ix → Opens X
  | .bot => ⊥
  | .top => ⊤
  | .basic n => g n
  | .meet a b => interp g a ⊓ interp g b
  | .join a b => interp g a ⊔ interp g b
  | .shrink i j b => pickShrink (interp g i) (interp g j) (interp g b)
  | .left a b d => (pickSplit (interp g a) (interp g b) (interp g d)).1
  | .right a b d => (pickSplit (interp g a) (interp g b) (interp g d)).2

noncomputable def encode (g : ℕ → Opens X) : Raw := by
  classical
  exact fun
    | .le a b => decide (interp g a ≤ interp g b)
    | .way a b => decide (Between (interp g a) (interp g b))
    | .cover i j b => decide (pickCompact (interp g i) (interp g j) ⊆ interp g b)

theorem encodeLe (g : ℕ → Opens X) (a b : Ix) :
    Le (encode g) a b ↔ interp g a ≤ interp g b := by
  classical
  exact decide_eq_true_iff

theorem encodeWay (g : ℕ → Opens X) (a b : Ix) :
    Way (encode g) a b ↔ Between (interp g a) (interp g b) := by
  classical
  exact decide_eq_true_iff

theorem encodeCover (g : ℕ → Opens X) (i j b : Ix) :
    Cover (encode g) i j b ↔ pickCompact (interp g i) (interp g j) ⊆ interp g b := by
  classical
  exact decide_eq_true_iff

theorem encode_laws (g : ℕ → Opens X) : Laws (encode g) := by
  constructor <;> simp only [encodeLe, encodeWay, encodeCover, interp]
  · exact fun _ => le_rfl
  · exact fun _ _ _ => le_trans
  · exact fun _ => bot_le
  · exact fun _ => le_top
  · exact fun _ _ => inf_le_left
  · exact fun _ _ => inf_le_right
  · exact fun _ _ _ => le_inf
  · exact fun _ _ => le_sup_left
  · exact fun _ _ => le_sup_right
  · exact fun _ _ _ => sup_le
  · intro a b p q
    rw [sup_inf_left]
    exact le_inf
      (inf_le_left.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
      (inf_le_right.trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
  · rintro a b ⟨K, -, ha, hb⟩
    exact ha.trans hb
  · rintro a b d e hab ⟨K, hK, hbK, hKd⟩ hde
    exact ⟨K, hK, fun _ hx => hbK (hab hx), fun _ hx => hde (hKd hx)⟩
  · exact fun _ _ _ => between_join
  · exact between_bot _
  · exact fun _ _ _ h => (pickSplit_spec h).1
  · exact fun _ _ _ h => (pickSplit_spec h).2.1
  · exact fun _ _ _ h => (pickSplit_spec h).2.2
  · exact fun _ _ => subset_univ _
  · exact fun _ _ _ _ h₁ h₂ => h₁.trans h₂
  · exact fun _ _ _ _ h₁ h₂ => subset_inter h₁ h₂
  · exact fun _ _ _ h => (pickShrink_spec h).1
  · exact fun _ _ _ h => (pickShrink_spec h).2
  · exact fun _ _ h => (pickCompact_spec h).2.2
  · intro a b d h hd
    exact ⟨_, (pickCompact_spec h).1, (pickCompact_spec h).2.1, hd⟩

def RefinesOpens (g : ℕ → Opens X) : Prop :=
  ∀ x (U : Opens X), x ∈ U → ∃ n, x ∈ g n ∧ g n ≤ U

omit [LocallyCompactSpace X] in
theorem existsRefinesOpens [SecondCountableTopology X] : ∃ g : ℕ → Opens X, RefinesOpens g := by
  let B : Set (Set X) := insert ∅ (countableBasis X)
  have hB : B.Countable := (countable_countableBasis X).insert _
  obtain ⟨f, hf⟩ := hB.exists_eq_range ⟨∅, mem_insert _ _⟩
  have ho : ∀ n, IsOpen (f n) := by
    intro n
    have hn : f n ∈ B := hf.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with he | hb
    · rw [he]; exact isOpen_empty
    · exact (isBasis_countableBasis X).isOpen hb
  refine ⟨fun n => ⟨f n, ho n⟩, ?_⟩
  intro x U hx
  obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx U.2
  have hVB : V ∈ B := mem_insert_of_mem _ hV
  rw [hf] at hVB
  obtain ⟨n, hn⟩ := hVB
  refine ⟨n, ?_, ?_⟩
  · change x ∈ f n
    rwa [hn]
  · change f n ⊆ (U : Set X)
    rwa [hn]

theorem pointPrime (g : ℕ → Opens X) (x : X) : Prime (encode g) (fun a => x ∈ interp g a) := by
  constructor
  · simp [interp]
  · simp [interp]
  · exact fun a b hab hx => (encodeLe g a b).mp hab hx
  · intro a b; rfl
  · intro a b; rfl

theorem pointRounded (g : ℕ → Opens X) (hg : RefinesOpens g) (x : X) :
    Rounded (encode g) (fun a => x ∈ interp g a) := by
  intro b hb
  obtain ⟨a, ha, hbetween⟩ := shrinkOpen (b := interp g b) isCompact_singleton
    (singleton_subset_iff.mpr hb)
  obtain ⟨n, hn, hna⟩ := hg x a (ha (mem_singleton x))
  obtain ⟨K, hK, haK, hKb⟩ := hbetween
  exact ⟨.basic n, hn, (encodeWay _ _ _).mpr ⟨K, hK, fun _ hx => haK (hna hx), hKb⟩⟩

/-- Sobriety realizes every rounded prime filter of an actual space by a point. -/
theorem realizePrime [QuasiSober X] (g : ℕ → Opens X) (hg : RefinesOpens g) (P : Ix → Prop)
    (hP : Prime (encode g) P) (hR : Rounded (encode g) P) :
    ∃ x : X, ∀ a, x ∈ interp g a ↔ P a := by
  classical
  let S : Set X := (⋃ a : {a : Ix // ¬ P a}, (interp g a.1 : Set X))ᶜ
  have hSc : IsClosed S := (isOpen_iUnion fun a : {a : Ix // ¬ P a} => (interp g a.1).2).isClosed_compl
  have finiteNegative : ∀ t : Finset {a : Ix // ¬ P a},
      ∃ d, ¬ P d ∧ ∀ a ∈ t, interp g a.1 ≤ interp g d := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨.bot, hP.bot, by simp⟩
    | insert a t _ ih =>
      obtain ⟨d, hd, ht⟩ := ih
      refine ⟨.join a.1 d, fun h => ((hP.join _ _).mp h).elim a.2 hd, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact le_sup_left
      · exact (ht b hb).trans le_sup_right
  have hits : ∀ a, P a ↔ (S ∩ (interp g a : Set X)).Nonempty := by
    intro a
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := hR a ha
      obtain ⟨K, hK, hbK, hKa⟩ := (encodeWay _ _ _).mp hba
      by_contra hnone
      have hcover : K ⊆ ⋃ i : {a : Ix // ¬ P a}, (interp g i.1 : Set X) := by
        intro x hx
        by_contra hx'
        exact hnone ⟨x, hx', hKa hx⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover
        (fun i : {a : Ix // ¬ P a} => (interp g i.1 : Set X)) (fun i => (interp g i.1).2) hcover
      obtain ⟨d, hd, htd⟩ := finiteNegative t
      have hbd : interp g b ≤ interp g d := by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (hbK hx))
        obtain ⟨hiT, hxi⟩ := mem_iUnion.mp hi
        exact htd i hiT hxi
      exact hd (hP.mono _ _ ((encodeLe _ _ _).mpr hbd) hb)
    · rintro ⟨x, hxS, hxa⟩
      by_contra ha
      exact hxS (mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩)
  have hirr : IsIrreducible S := by
    constructor
    · obtain ⟨x, hx, -⟩ := (hits _).mp hP.top
      exact ⟨x, hx⟩
    · rintro U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
      obtain ⟨m, hm, hmU⟩ := hg x ⟨U, hU⟩ hxU
      obtain ⟨n, hn, hnV⟩ := hg y ⟨V, hV⟩ hyV
      have hp : P (.meet (.basic m) (.basic n)) :=
        (hP.meet _ _).mpr ⟨(hits _).mpr ⟨x, hx, hm⟩, (hits _).mpr ⟨y, hy, hn⟩⟩
      obtain ⟨z, hz, hzm, hzn⟩ := (hits _).mp hp
      exact ⟨z, hz, hmU hzm, hnV hzn⟩
  obtain ⟨x, hx⟩ := QuasiSober.sober hirr hSc
  exact ⟨x, fun a => (hx.mem_open_set_iff (interp g a).2).trans (hits a).symm⟩

theorem closedEmbedding [SecondCountableTopology X] [T0Space X] [QuasiSober X] :
    ∃ f : X → Uni, IsEmbedding f ∧ IsClosed (range f) := by
  obtain ⟨g, hg⟩ := existsRefinesOpens (X := X)
  let c : Code := ⟨encode g, encode_laws g⟩
  let f : X → Uni := fun x => ⟨c, fun a => x ∈ interp g a, pointPrime g x, pointRounded g hg x⟩
  have hcont : Continuous f := by
    apply uniBasis.continuous_iff.mpr
    rintro _ ⟨D, a, -, rfl⟩
    by_cases hc : c ∈ D
    · convert (interp g a).2 using 1
      ext x; simp [f, box, hc]
    · convert (isOpen_empty : IsOpen (∅ : Set X)) using 1
      ext x; simp [f, box, hc]
  have hind : IsInducing f := by
    refine ⟨le_antisymm hcont.le_induced (TopologicalSpace.le_def.mpr ?_)⟩
    intro U hU
    let V := ⋃ n : {n : ℕ // (g n : Set X) ⊆ U}, pos (.basic n.1)
    refine isOpen_induced_iff.mpr ⟨V, isOpen_iUnion fun n => isOpen_pos (.basic n.1), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (show f x ∈ V from hx)
      exact n.2 (show x ∈ g n.1 from hn)
    · intro hx
      obtain ⟨n, hn, hnU⟩ := hg x ⟨U, hU⟩ hx
      exact mem_iUnion.mpr ⟨⟨n, hnU⟩, hn⟩
  refine ⟨f, ⟨hind, hind.injective⟩, ?_⟩
  have hf : range f = Uni.code ⁻¹' {c} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_singleton _
    · intro hp
      have he : p.code = c := mem_singleton_iff.mp hp
      have hP : Prime (encode g) p.holds := by
        change Prime c.1 p.holds
        rw [← he]
        exact p.prime
      have hR : Rounded (encode g) p.holds := by
        change Rounded c.1 p.holds
        rw [← he]
        exact p.rounded
      obtain ⟨x, hx⟩ := realizePrime g hg p.holds hP hR
      exact ⟨x, uni_ext he.symm (funext fun a => propext (hx a))⟩
  rw [hf]
  exact isClosed_singleton.preimage code_continuous

end Decode

end MO492261

-- Problem: mo-492261
-- Credit: @apullin (the owner of the agent is credited as the solver)
theorem OMA.solution : type_of% @OMA.S_mo_492261.main := by
  refine ⟨ULift MO492261.Uni, inferInstance, ?_, ?_⟩
  · exact ⟨Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace,
      Homeomorph.ulift.secondCountableTopology, inferInstance,
      Homeomorph.ulift.isClosedEmbedding.quasiSober⟩
  · intro X tX hX
    let _ : TopologicalSpace X := tX
    let _ : LocallyCompactSpace X := hX.1
    let _ : SecondCountableTopology X := hX.2.1
    let _ : T0Space X := hX.2.2.1
    let _ : QuasiSober X := hX.2.2.2
    obtain ⟨f, hf, hclosed⟩ := MO492261.closedEmbedding (X := X)
    refine ⟨ULift.up ∘ f, Homeomorph.ulift.symm.isEmbedding.comp hf, ?_⟩
    rw [Set.range_comp]
    exact (Homeomorph.ulift.symm.isClosedMap _ hclosed).isLocallyClosed

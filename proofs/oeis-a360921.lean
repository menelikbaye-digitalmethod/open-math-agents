import OMAStatements.S_oeis_a360921
import Mathlib.Algebra.BigOperators.Intervals

section

namespace GridConstruct

open SimpleGraph
open OMA.S_oeis_a360921 (grid)

abbrev Cell := ℕ × ℕ

def lattice : SimpleGraph Cell where
  Adj p q :=
    (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
    (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2))
  symm := ⟨by
    intro p q h
    simpa only [eq_comm, or_comm] using h⟩
  loopless := ⟨by
    rintro ⟨x, y⟩ h
    simp only [] at h
    omega⟩

instance : DecidableRel lattice.Adj := by
  intro p q
  unfold lattice
  infer_instance

def board (n : ℕ) : Finset Cell :=
  (Finset.range n) ×ˢ (Finset.range n)

@[simp] theorem mem_board {n : ℕ} {p : Cell} :
    p ∈ board n ↔ p.1 < n ∧ p.2 < n := by
  simp [board]

def bound (n : ℕ) : ℕ :=
  if n = 1 then 0
  else ((n - 1)^2 + 3) / 3 + if 3 ≤ n ∧ (n % 6 = 0 ∨ n % 6 = 2) then 1 else 0

theorem grid_adj_iff_lattice (n : ℕ) (p q : Fin n × Fin n) :
    (grid n).Adj p q ↔ lattice.Adj (p.1.val, p.2.val) (q.1.val, q.2.val) := by
  rcases p with ⟨⟨px, hpx⟩, ⟨py, hpy⟩⟩
  rcases q with ⟨⟨qx, hqx⟩, ⟨qy, hqy⟩⟩
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.mk.injEq, lattice]
  omega

def castCell (n : ℕ) : (Fin n × Fin n) ↪ Cell where
  toFun p := (p.1.val, p.2.val)
  inj' := by
    rintro ⟨x,y⟩ ⟨w,z⟩ h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem lattice_to_grid {n : ℕ} {S : Finset Cell} (hS : S ⊆ board n)
    (ht : (lattice.induce (↑S : Set Cell)).IsTree) :
    ∃ U : Finset (Fin n × Fin n), ((grid n).induce (↑U : Set _)).IsTree ∧
      U.card = S.card := by
  classical
  let U := Finset.univ.filter fun p => castCell n p ∈ S
  have hU (p : Fin n × Fin n) : p ∈ U ↔ castCell n p ∈ S := by simp [U]
  let equiv : (↑U : Set (Fin n × Fin n)) ≃ (↑S : Set Cell) :=
    { toFun := fun p => ⟨castCell n p.1, (hU p.1).mp p.2⟩
      invFun := fun p =>
        let bounds := mem_board.mp (hS p.2)
        ⟨(⟨p.1.1, bounds.1⟩, ⟨p.1.2, bounds.2⟩), (hU _).mpr p.2⟩
      left_inv := by rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩, hp⟩; rfl
      right_inv := by rintro ⟨⟨x,y⟩, hp⟩; rfl }
  let iso : (grid n).induce (↑U : Set _) ≃g lattice.induce (↑S : Set _) :=
    { toEquiv := equiv
      map_rel_iff' := by
        intro p q
        exact (grid_adj_iff_lattice n p.1 q.1).symm }
  exact ⟨U, iso.isTree_iff.mpr ht, by simpa using Fintype.card_congr equiv⟩

/-- A rooted edge assignment provides a finite certificate for an induced tree. -/
theorem isTree_of_parent {V : Type*} [Finite V] (G : SimpleGraph V)
    (root : V) (parent : V → V) (height : V → ℕ)
    (hparent : ∀ v, v ≠ root → G.Adj v (parent v) ∧ height (parent v) < height v)
    (hedge : ∀ u v, G.Adj u v →
      (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)) :
    G.IsTree := by
  classical
  have reaches (v : V) : G.Reachable v root := by
    generalize hv : height v = k
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hr : v = root
      · subst v
        exact SimpleGraph.Reachable.refl root
      · obtain ⟨adj, hlt⟩ := hparent v hr
        exact adj.reachable.trans (ih _ (hv ▸ hlt) _ rfl)
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have : Nonempty V := ⟨root⟩
    exact ⟨fun u v => (reaches u).trans (reaches v).symm⟩
  let edge : {v : V // v ≠ root} → G.edgeSet :=
    fun v => ⟨s(v.1, parent v.1), G.mem_edgeSet.mpr (hparent v.1 v.2).1⟩
  have inj : Function.Injective edge := by
    intro u v h
    have hh : s(u.1, parent u.1) = s(v.1, parent v.1) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hh with hs | hs
    · exact Subtype.ext hs.1
    · have hu := (hparent u.1 u.2).2
      have hv := (hparent v.1 v.2).2
      rw [hs.2] at hu
      rw [← hs.1] at hv
      omega
  have surj : Function.Surjective edge := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      rcases hedge u v (G.mem_edgeSet.mp he) with ⟨hu, h⟩ | ⟨hv, h⟩
      · exact ⟨⟨u, hu⟩, Subtype.ext (by simp only [edge, h])⟩
      · exact ⟨⟨v, hv⟩, Subtype.ext (by simpa only [edge, h] using Sym2.eq_swap)⟩
  have hcard := Nat.card_congr (Equiv.ofBijective edge ⟨inj, surj⟩)
  let _ := Fintype.ofFinite V
  rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter : ({root} : Finset V)ᶜ = Finset.univ.filter (· ≠ root) := by
    ext v
    simp
  simpa [hfilter] using Finset.card_compl_add_card ({root} : Finset V)

structure Seed where
  width : ℕ
  erased : ℕ
  heights : ℕ
  predecessors : ℕ
  rootCode : ℕ

def seedCode (s : Seed) (p : Cell) : ℕ := p.2 * s.width + p.1

def seedCell (s : Seed) (code : ℕ) : Cell := (code % s.width, code / s.width)

def seedLive (s : Seed) : Finset Cell :=
  (board s.width).filter fun p => !(s.erased.testBit (seedCode s p))

def seedRoot (s : Seed) : Cell := seedCell s s.rootCode

def seedHeight (s : Seed) (p : Cell) : ℕ :=
  (s.heights >>> (10 * seedCode s p)) % 1024

def seedParent (s : Seed) (p : Cell) : Cell :=
  seedCell s ((s.predecessors >>> (10 * seedCode s p)) % 1024)

def candidate (p : Cell) (direction : Fin 4) : Cell :=
  if direction = 0 then (p.1 + 1, p.2)
  else if direction = 1 then (p.1 - 1, p.2)
  else if direction = 2 then (p.1, p.2 + 1)
  else (p.1, p.2 - 1)

theorem adj_candidate {p q : Cell} (h : lattice.Adj p q) :
    ∃ d, candidate p d = q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨a, b⟩
  rcases h with (⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩)
  · exact ⟨0, Prod.ext hx hy⟩
  · refine ⟨1, Prod.ext ?_ hy⟩
    change x - 1 = a
    omega
  · exact ⟨2, Prod.ext hx hy⟩
  · refine ⟨3, Prod.ext hx ?_⟩
    change y - 1 = b
    omega

theorem seedTree (s : Seed) (hr : seedRoot s ∈ seedLive s)
    (hp : ∀ v : (↑(seedLive s) : Set Cell), v.1 ≠ seedRoot s →
      seedParent s v.1 ∈ seedLive s ∧ lattice.Adj v.1 (seedParent s v.1) ∧
      seedHeight s (seedParent s v.1) < seedHeight s v.1)
    (he : ∀ u : (↑(seedLive s) : Set Cell), ∀ d : Fin 4,
      candidate u.1 d ∈ seedLive s → lattice.Adj u.1 (candidate u.1 d) →
      (u.1 ≠ seedRoot s ∧ seedParent s u.1 = candidate u.1 d) ∨
      (candidate u.1 d ≠ seedRoot s ∧ seedParent s (candidate u.1 d) = u.1)) :
    (lattice.induce (↑(seedLive s) : Set Cell)).IsTree := by
  classical
  let root : (↑(seedLive s) : Set Cell) := ⟨seedRoot s, hr⟩
  let parent : (↑(seedLive s) : Set Cell) → (↑(seedLive s) : Set Cell) :=
    fun v => if h : v.1 = seedRoot s then root else ⟨seedParent s v.1, (hp v h).1⟩
  refine isTree_of_parent _ root parent (fun v => seedHeight s v.1) ?_ ?_
  · intro v hv
    have hvr : v.1 ≠ seedRoot s := fun h => hv (Subtype.ext h)
    simpa [parent, hvr] using (hp v hvr).2
  · intro v u hadj
    have h : lattice.Adj v.1 u.1 := hadj
    obtain ⟨d, hd⟩ := adj_candidate h
    have hvu := he v d (hd.symm ▸ u.2) (hd.symm ▸ h)
    rw [hd] at hvu
    rcases hvu with hv | hu
    · left
      exact ⟨fun h => hv.1 (congrArg Subtype.val h),
        Subtype.ext (by simpa [parent, hv.1] using hv.2)⟩
    · right
      exact ⟨fun h => hu.1 (congrArg Subtype.val h),
        Subtype.ext (by simpa [parent, hu.1] using hu.2)⟩

def liveAt (s : Seed) (p : Cell) : Bool :=
  decide (p.1 < s.width ∧ p.2 < s.width) && !(s.erased.testBit (seedCode s p))

theorem liveAt_spec (s : Seed) (p : Cell) :
    liveAt s p = true ↔ p ∈ seedLive s := by
  simp [liveAt,seedLive]

private def downCheck (s : Seed) (p : Cell) : Bool :=
  p == seedRoot s ||
    (liveAt s (seedParent s p) && decide (lattice.Adj p (seedParent s p)) &&
      decide (seedHeight s (seedParent s p) < seedHeight s p))

private def acrossCheck (s : Seed) (p q : Cell) : Bool :=
  !(liveAt s q && decide (lattice.Adj p q)) ||
    decide ((p ≠ seedRoot s ∧ seedParent s p = q) ∨
      (q ≠ seedRoot s ∧ seedParent s q = p))

private def checkSeed (s : Seed) : Bool :=
  liveAt s (seedRoot s) &&
    (List.range s.width).all fun x =>
      (List.range s.width).all fun y =>
        !liveAt s (x,y) ||
          (downCheck s (x,y) && (List.finRange 4).all fun d => acrossCheck s (x,y) (candidate (x,y) d))

theorem checkedSeedTree (s : Seed) (verify : checkSeed s = true) :
    (lattice.induce (↑(seedLive s) : Set Cell)).IsTree := by
  simp only [checkSeed,Bool.and_eq_true] at verify
  have checks (p : (↑(seedLive s) : Set Cell)) :
      downCheck s p.val = true ∧
      (List.finRange 4).all (fun d => acrossCheck s p.val (candidate p.val d)) = true := by
    have bounds : p.val.1 < s.width ∧ p.val.2 < s.width :=
      mem_board.mp (Finset.mem_filter.mp p.property).1
    have hx := List.all_eq_true.mp verify.2 p.val.1 (List.mem_range.mpr bounds.1)
    have hy := List.all_eq_true.mp hx p.val.2 (List.mem_range.mpr bounds.2)
    have live := (liveAt_spec s p.val).mpr p.property
    simpa only [Prod.mk.eta,live,Bool.not_true,Bool.false_or,Bool.and_eq_true] using hy
  apply seedTree s ((liveAt_spec s _).mp verify.1)
  · intro p hp
    simpa [downCheck,hp,liveAt_spec,and_assoc] using (checks p).1
  · intro p d hm ha
    have hd := List.all_eq_true.mp (checks p).2 d (List.mem_finRange d)
    have hl := (liveAt_spec s _).mpr hm
    simpa [acrossCheck,hl,ha] using hd


def seed1 : Seed :=
  { width := 1
    erased := 0
    heights := 0
    predecessors := 0
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed1_tree : (lattice.induce (↑(seedLive seed1) : Set Cell)).IsTree :=
  checkedSeedTree seed1 (by decide)

theorem seed1_card : (seedLive seed1).card + bound 1 = 1^2 := by decide

def seed2 : Seed :=
  { width := 2
    erased := 4
    heights := 2147484672
    predecessors := 1073741824
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed2_tree : (lattice.induce (↑(seedLive seed2) : Set Cell)).IsTree :=
  checkedSeedTree seed2 (by decide)

theorem seed2_card : (seedLive seed2).card + bound 2 = 2^2 := by decide

def seed3 : Seed :=
  { width := 3
    erased := 80
    heights := 4841606239939804551709696
    predecessors := 6054073833290684978692096
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed3_tree : (lattice.induce (↑(seedLive seed3) : Set Cell)).IsTree :=
  checkedSeedTree seed3 (by decide)

theorem seed3_card : (seedLive seed3).card + bound 3 = 3^2 := by decide

def seed4 : Seed :=
  { width := 4
    erased := 16961
    heights := 7136245274499248442315528894365224679081246720
    predecessors := 15701134760537003491814882615914198910284858369
    rootCode := 1 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed4_tree : (lattice.induce (↑(seedLive seed4) : Set Cell)).IsTree :=
  checkedSeedTree seed4 (by decide)

theorem seed4_card : (seedLive seed4).card + bound 4 = 4^2 := by decide

def seed5 : Seed :=
  { width := 5
    erased := 1380672
    heights := 14150322315574581489815745622646909217867548844854354128177408040442528768
    predecessors := 33611543499994501904807497387086127718681285940233995965308487828096679936
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed5_tree : (lattice.induce (↑(seedLive seed5) : Set Cell)).IsTree :=
  checkedSeedTree seed5 (by decide)

theorem seed5_card : (seedLive seed5).card + bound 5 = 5^2 := by decide

def seed6 : Seed :=
  { width := 6
    erased := 709895457
    heights := 25250901925671597700414797260480301045127819758402390524374625095381089481323445338066208020484994687303680
    predecessors := 78052934578455716739757871594482694592348348014695524513550529236285339908874718567244745078316621534069761
    rootCode := 1 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed6_tree : (lattice.induce (↑(seedLive seed6) : Set Cell)).IsTree :=
  checkedSeedTree seed6 (by decide)

theorem seed6_card : (seedLive seed6).card + bound 6 = 6^2 := by decide

def seed7 : Seed :=
  { width := 7
    erased := 71813015278849
    heights := 34375817079219447947875330935852001764478385584507383360049262315231985340448738490681036365537337317815826285177142844257166249358608944312877056
    predecessors := 128138025631428976552281705972972007706645009745586903576995320930193733224154168709391261030768040084154658921474162631216064981900465011478758401
    rootCode := 1 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed7_tree : (lattice.induce (↑(seedLive seed7) : Set Cell)).IsTree :=
  checkedSeedTree seed7 (by decide)

theorem seed7_card : (seedLive seed7).card + bound 7 = 7^2 := by decide

def seed8 : Seed :=
  { width := 8
    erased := 4695640509742994433
    heights := 57921664691604949863854274694318381904664940143817917879315773740346441025776643920371576318035791910765089975302418519643529462348493366634799270494853073617639988596466803066151160349982720
    predecessors := 245057569105259011969236507998318573834691992432617929084294015396925507629373577983165804559626609604343298250126218398840789089454634683336886634793754951800061416800356536982818942868259841
    rootCode := 1 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed8_tree : (lattice.induce (↑(seedLive seed8) : Set Cell)).IsTree :=
  checkedSeedTree seed8 (by decide)

theorem seed8_card : (seedLive seed8).card + bound 8 = 8^2 := by decide

def seed9 : Seed :=
  { width := 9
    erased := 6291570690699203531776
    heights := 106799044966602724475968529898299555138418866454899022800980526695702662148645724644643804605213648673975446130306239400431763933331168007157703726486302353230748039384481783200633304977019978855781685922125973200444678083135857901977122898944
    predecessors := 473950466216905834773265182140083260711523444621851905485063750428355717226122687650563163609894460159629263260858502160536409415270028922686909359733592210198607800497345301965530268654059671900284268172594722971705392608982574483269810651136
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed9_tree : (lattice.induce (↑(seedLive seed9) : Set Cell)).IsTree :=
  checkedSeedTree seed9 (by decide)

theorem seed9_card : (seedLive seed9).card + bound 9 = 9^2 := by decide

def seed11 : Seed :=
  { width := 11
    erased := 432369211562826935355655859818496
    heights := 344723064103220699701381666250880003329871336422356200562042210624129922960712414360830368656772752570198226239734751265989868523124693869664585387784592508852947086069616359535752778827660510801164029833704827195233441695371164042654858003506567425344708831682051710462668693646235106607684895694236232405532294746364008657208015934962161060339599926170165969920
    predecessors := 1878834007279192538472269489829394914483415306697663350076028163223017534374015275006243711733110708790332712350935901688737395009250160256339761577089625480013675252580130283237334405330549395273829726242298128816867480772463495211098784412089088241475671662894307270382633826317644279110436452278422959058911245320962138681372595438806931502911783071025191714816
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed11_tree : (lattice.induce (↑(seedLive seed11) : Set Cell)).IsTree :=
  checkedSeedTree seed11 (by decide)

theorem seed11_card : (seedLive seed11).card + bound 11 = 11^2 := by decide

def seed13 : Seed :=
  { width := 13
    erased := 1491943902585689775736031855028367343056258940928
    heights := 1291355951823647617845656782376470837669447997627838382605780260534124600509655374996329585598584727143278223215978963290947059025788698524521548922533186206075773088291817145451145733242874683015001469994352414595079816529113935250990498257080619629315065310468950140466729246973329995672583978364018737293574169057425838485166691672391923334479677569703766025947909471365236936302156943290919251724281083439636283953865160079399116198029677971931769893234434350900893465032439239465447502258121577364194304
    predecessors := 8340350526332148336406807150783924715258636215306269488258604430324290830843656748034995094391061208325253225804656503200167961781033465531775749809141619488638216284198588443349801817205565852083986739265654261292665815078157157504401436702745248108291636725776292511269417423161665746787254338611748807699340829585313321095081915017262434459067781103302465909121913761360077176298776423970082181003089248157697870071482732332527817794458812835778017551037143497245586511679297904201277238038158551393763328
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed13_tree : (lattice.induce (↑(seedLive seed13) : Set Cell)).IsTree :=
  checkedSeedTree seed13 (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem seed13_card : (seedLive seed13).card + bound 13 = 13^2 := by decide

def seed15 : Seed :=
  { width := 15
    erased := 421797642666461786450004679521188753172839788566129734585079365632
    heights := 5685750564101188517621789827376780178231446130075807130316102389244177098869810040021448421289407074212149365595314778199450911762039747527486510284441397790612930551665344100214891775931902942149526855122657267871486305036150187057030503336091023230467603362779872574347598599652390869857740803161834814265544415140347276412612845416172030436946861842855685845388042393629446553264550612048355088567398257062366378737929173388304602688070302005935205521257017082917801206682488486971771683747854334335236053664914882263915918408838489757664631417015420517492950945414483178920370293351818106522785187112606865167490076140497304620742462530621135170350619154714534393814189056
    predecessors := 42441559374319838272286816024736355537501831673123680105820149364573425933135359864820122163865411077244172568093162601412639515021377498172825463081486820383478589344245448101825243685448383452713158508172165026074637933712251939548053653644727813195459284551893008873439180538909253194552882474712642500894467442651739192782509018372673823370419666933155429067248995309319446670789153671657016095396812650206612489518939890723981471676832990001710392157621259976911067851147072297162078089919703505016892992309894664199601250527108669143305970836623408585129139665736926018444592950838385588530187707725054617137218846134871409710272112711271550807456407300357817718784655360
    rootCode := 0 }

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem seed15_tree : (lattice.induce (↑(seedLive seed15) : Set Cell)).IsTree :=
  checkedSeedTree seed15 (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem seed15_card : (seedLive seed15).card + bound 15 = 15^2 := by decide

theorem seed_subset (s : Seed) : seedLive s ⊆ board s.width :=
  Finset.filter_subset _ _

theorem small_lattice (n : ℕ) (hn : 1 ≤ n) (hs : n ≤ 9) :
    ∃ S : Finset Cell, S ⊆ board n ∧ (lattice.induce (↑S : Set Cell)).IsTree ∧
      S.card + bound n = n^2 := by
  interval_cases n
  · exact ⟨seedLive seed1, seed_subset _, seed1_tree, seed1_card⟩
  · exact ⟨seedLive seed2, seed_subset _, seed2_tree, seed2_card⟩
  · exact ⟨seedLive seed3, seed_subset _, seed3_tree, seed3_card⟩
  · exact ⟨seedLive seed4, seed_subset _, seed4_tree, seed4_card⟩
  · exact ⟨seedLive seed5, seed_subset _, seed5_tree, seed5_card⟩
  · exact ⟨seedLive seed6, seed_subset _, seed6_tree, seed6_card⟩
  · exact ⟨seedLive seed7, seed_subset _, seed7_tree, seed7_card⟩
  · exact ⟨seedLive seed8, seed_subset _, seed8_tree, seed8_card⟩
  · exact ⟨seedLive seed9, seed_subset _, seed9_tree, seed9_card⟩

theorem small_grid (n : ℕ) (hn : 1 ≤ n) (hs : n ≤ 9) :
    ∃ S : Finset (Fin n × Fin n), ((grid n).induce (↑S : Set _)).IsTree ∧
      S.card + bound n = n^2 := by
  obtain ⟨L, hl, htree, hcard⟩ := small_lattice n hn hs
  obtain ⟨S, ht, hc⟩ := lattice_to_grid hl htree
  exact ⟨S, ht, by rw [hc, hcard]⟩

def shiftUp (d : ℕ) : Cell ↪ Cell where
  toFun p := (p.1, p.2+d)
  inj' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

theorem shiftUp_adj (d : ℕ) (p q : Cell) :
    lattice.Adj (shiftUp d p) (shiftUp d q) ↔ lattice.Adj p q := by
  change ((p.2+d=q.2+d ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
    (p.1=q.1 ∧ (p.2+d+1=q.2+d ∨ q.2+d+1=p.2+d))) ↔
    ((p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
      (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)))
  omega

theorem shiftUp_tree {S : Finset Cell} (d : ℕ)
    (h : (lattice.induce (↑S : Set Cell)).IsTree) :
    (lattice.induce (↑(S.map (shiftUp d)) : Set Cell)).IsTree := by
  let e : (↑S : Set Cell) ≃ (↑(S.map (shiftUp d)) : Set Cell) :=
    Equiv.ofBijective (fun p => ⟨shiftUp d p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun _ _ h => Subtype.ext ((shiftUp d).injective (congrArg Subtype.val h)),
         by
           rintro ⟨b, hb⟩
           obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
           exact ⟨⟨a, ha⟩, rfl⟩⟩
  let iso : lattice.induce (↑S : Set Cell) ≃g lattice.induce (↑(S.map (shiftUp d)) : Set Cell) :=
    { toEquiv := e
      map_rel_iff' := fun {p q} => shiftUp_adj d p.1 q.1 }
  exact iso.isTree_iff.mp h

def edges (S : Finset Cell) : Finset (Sym2 Cell) :=
  S.sym2.filter fun e => e ∈ lattice.edgeSet

@[simp] theorem mem_edges {S : Finset Cell} {p q : Cell} :
    s(p, q) ∈ edges S ↔ p ∈ S ∧ q ∈ S ∧ lattice.Adj p q := by
  simp [edges, and_assoc]

theorem card_edges (S : Finset Cell) :
    Nat.card (lattice.induce (↑S : Set Cell)).edgeSet = (edges S).card := by
  classical
  let f : ((↑S : Set Cell)) ↪ Cell := Function.Embedding.subtype _
  have hmem (e : Sym2 (↑S : Set Cell)) :
      e ∈ (lattice.induce (↑S : Set Cell)).edgeSet ↔ f.sym2Map e ∈ edges S := by
    induction e using Sym2.ind with
    | h p q => simp [f]
  let g : (lattice.induce (↑S : Set Cell)).edgeSet → (↑(edges S) : Set (Sym2 Cell)) :=
    fun e => ⟨f.sym2Map e.1, (hmem e.1).mp e.2⟩
  have hgf : Function.Injective g :=
    fun _ _ h => Subtype.ext (f.sym2Map.injective (congrArg Subtype.val h))
  have hgs : Function.Surjective g := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h p q =>
      obtain ⟨hp, hq, hadj⟩ := mem_edges.mp he
      exact ⟨⟨s(⟨p, hp⟩, ⟨q, hq⟩), hadj⟩, rfl⟩
  simpa using Nat.card_congr (Equiv.ofBijective g ⟨hgf, hgs⟩)

theorem edges_mono {S T : Finset Cell} (h : S ⊆ T) : edges S ⊆ edges T := by
  intro e he
  induction e using Sym2.ind with
  | h p q =>
    obtain ⟨hp, hq, hadj⟩ := mem_edges.mp he
    exact mem_edges.mpr ⟨h hp, h hq, hadj⟩

theorem patch_edge_delta {U V A B : Finset Cell} (hA : A ⊆ U) (hB : B ⊆ V)
    (hExt : U \ A = V \ B)
    (hCross : ∀ p ∈ U \ A, ∀ q, lattice.Adj p q → (q ∈ A ↔ q ∈ B)) :
    edges U \ edges A = edges V \ edges B := by
  ext e
  induction e using Sym2.ind with
  | h p q =>
    simp only [Finset.mem_sdiff, mem_edges]
    by_cases h : lattice.Adj p q
    · simp only [h, and_true]
      have pp : p ∈ U ∧ p ∉ A ↔ p ∈ V ∧ p ∉ B := by
        simpa [Finset.mem_sdiff] using Iff.of_eq (congrArg (fun T : Finset Cell => p ∈ T) hExt)
      have qq : q ∈ U ∧ q ∉ A ↔ q ∈ V ∧ q ∉ B := by
        simpa [Finset.mem_sdiff] using Iff.of_eq (congrArg (fun T : Finset Cell => q ∈ T) hExt)
      have hpa (hp : p ∈ U ∧ p ∉ A) : q ∈ A ↔ q ∈ B :=
        hCross p (Finset.mem_sdiff.mpr hp) q h
      have hqa (hq : q ∈ U ∧ q ∉ A) : p ∈ A ↔ p ∈ B :=
        hCross q (Finset.mem_sdiff.mpr hq) p h.symm
      constructor
      · intro hs
        by_cases hp : p ∈ A
        · have hq : q ∈ U ∧ q ∉ A := ⟨hs.1.2, fun hq => hs.2 ⟨hp, hq⟩⟩
          exact ⟨⟨hB ((hqa hq).mp hp), (qq.mp hq).1⟩, fun h' => (qq.mp hq).2 h'.2⟩
        · have px := pp.mp ⟨hs.1.1, hp⟩
          refine ⟨⟨px.1, ?_⟩, fun h' => px.2 h'.1⟩
          by_cases hq : q ∈ A
          · exact hB ((hpa ⟨hs.1.1, hp⟩).mp hq)
          · exact (qq.mp ⟨hs.1.2, hq⟩).1
      · intro hs
        by_cases hp : p ∈ B
        · have hq : q ∈ U ∧ q ∉ A := qq.mpr ⟨hs.1.2, fun hq => hs.2 ⟨hp, hq⟩⟩
          exact ⟨⟨hA ((hqa hq).mpr hp), hq.1⟩, fun h' => hq.2 h'.2⟩
        · have px := pp.mpr ⟨hs.1.1, hp⟩
          refine ⟨⟨px.1, ?_⟩, fun h' => px.2 h'.1⟩
          by_cases hq : q ∈ B
          · exact hA ((hpa px).mpr hq)
          · exact (qq.mpr ⟨hs.1.2, hq⟩).1
    · simp [h]

def includePlot {S T : Finset Cell} (hST : S ⊆ T) :
    lattice.induce (↑S : Set Cell) →g lattice.induce (↑T : Set Cell) where
  toFun p := ⟨p.val, hST p.property⟩
  map_rel' := id

/-- Replace an induced subtree by another, preserving the incident edges of the exterior. -/
theorem replace_patch {U V A B : Finset Cell}
    (hU : (lattice.induce (↑U : Set Cell)).IsTree)
    (hOld : (lattice.induce (↑A : Set Cell)).IsTree)
    (hNew : (lattice.induce (↑B : Set Cell)).IsTree)
    (hA : A ⊆ U) (hB : B ⊆ V)
    (hExt : U \ A = V \ B)
    (hCross : ∀ p ∈ U \ A, ∀ q, lattice.Adj p q → (q ∈ A ↔ q ∈ B)) :
    (lattice.induce (↑V : Set Cell)).IsTree := by
  classical
  let UG := lattice.induce (↑U : Set Cell)
  let VG := lattice.induce (↑V : Set Cell)
  let BG := lattice.induce (↑B : Set Cell)
  obtain ⟨a⟩ := hOld.connected.nonempty
  obtain ⟨b⟩ := hNew.connected.nonempty
  let va : (↑U : Set Cell) := ⟨a.1, hA a.2⟩
  let vb := includePlot hB b
  have extToV {p : Cell} (h : p ∈ U \ A) : p ∈ V :=
    (Finset.mem_sdiff.mp (hExt ▸ h)).1
  let fold (p : (↑U : Set Cell)) : (↑V : Set Cell) :=
    if h : p.1 ∈ A then vb else ⟨p.1, extToV (Finset.mem_sdiff.mpr ⟨p.2, h⟩)⟩
  have hit (p : (↑V : Set Cell)) (hp : p.1 ∈ B) : VG.Reachable p vb :=
    (hNew.connected ⟨p.1, hp⟩ b).map (includePlot hB)
  have boundCase (p q : (↑U : Set Cell)) (h : UG.Adj p q)
      (hp : p.1 ∈ U \ A) (hq : q.1 ∈ A) : VG.Reachable (fold p) (fold q) := by
    have hqb := (hCross p.1 hp q.1 h).mp hq
    have pr : VG.Adj ⟨p.1, extToV hp⟩ ⟨q.1, hB hqb⟩ := h
    simpa [fold, (Finset.mem_sdiff.mp hp).2, hq] using pr.reachable.trans (hit ⟨q.1, hB hqb⟩ hqb)
  have local_step (p q : (↑U : Set Cell)) (h : UG.Adj p q) :
      VG.Reachable (fold p) (fold q) := by
    by_cases hp : p.1 ∈ A
    · by_cases hq : q.1 ∈ A
      · simp [fold, hp, hq]
      · exact (boundCase q p h.symm (Finset.mem_sdiff.mpr ⟨q.2, hq⟩) hp).symm
    · by_cases hq : q.1 ∈ A
      · exact boundCase p q h (Finset.mem_sdiff.mpr ⟨p.2, hp⟩) hq
      · have adj : VG.Adj (fold p) (fold q) := by
          have hl : lattice.Adj p.1 q.1 := h
          simpa [VG, fold, hp, hq] using hl
        exact adj.reachable
  have paths {p q : (↑U : Set Cell)} (w : UG.Walk p q) : VG.Reachable (fold p) (fold q) := by
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (local_step _ _ h).trans ih
  have all_hit (p : (↑V : Set Cell)) : VG.Reachable p vb := by
    by_cases hp : p.1 ∈ B
    · exact hit p hp
    · have hUp : p.1 ∈ U \ A := hExt.symm ▸ Finset.mem_sdiff.mpr ⟨p.2, hp⟩
      obtain ⟨w⟩ := hU.connected ⟨p.1, (Finset.mem_sdiff.mp hUp).1⟩ va
      simpa [fold, va, a.2, (Finset.mem_sdiff.mp hUp).2] using paths w
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have : Nonempty (↑V : Set Cell) := ⟨vb⟩
    exact ⟨fun p q => (all_hit p).trans (all_hit q).symm⟩
  have tc {S : Finset Cell} (h : (lattice.induce (↑S : Set Cell)).IsTree) :
      (edges S).card + 1 = S.card := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
    rw [card_edges, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hc
    exact hc
  have hV_A := Finset.card_sdiff_add_card_eq_card hA
  have hV_B := Finset.card_sdiff_add_card_eq_card hB
  have hE_A := Finset.card_sdiff_add_card_eq_card (edges_mono hA)
  have hE_B := Finset.card_sdiff_add_card_eq_card (edges_mono hB)
  rw [hExt] at hV_A
  rw [patch_edge_delta hA hB hExt hCross] at hE_A
  have := tc hU
  have := tc hOld
  have := tc hNew
  rw [card_edges, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  omega

/-- Apply subtree replacement when the edits have no incidence with the
    retained exterior. The sets dropped and added need not have equal size. -/
theorem replace_patch_by_edits {U A F K : Finset Cell}
    (whole : (lattice.induce (↑U : Set Cell)).IsTree)
    (previous : (lattice.induce (↑A : Set Cell)).IsTree)
    (replacement : (lattice.induce (↑((A \ F) ∪ K) : Set Cell)).IsTree)
    (incl : A ⊆ U) (drop : F ⊆ A) (disjoint : Disjoint K (U \ A))
    (not_incident : ∀ p ∈ U \ A, ∀ q ∈ F ∪ K, ¬ lattice.Adj p q) :
    (lattice.induce (↑((U \ F) ∪ K) : Set Cell)).IsTree := by
  apply replace_patch whole previous replacement incl
  · intro p hp
    simp only [Finset.mem_union,Finset.mem_sdiff] at hp ⊢
    exact hp.elim (fun h => Or.inl ⟨incl h.1,h.2⟩) Or.inr
  · ext p
    simp only [Finset.mem_union,Finset.mem_sdiff]
    by_cases hpU : p ∈ U <;> by_cases hpA : p ∈ A <;>
      by_cases hpF : p ∈ F <;> by_cases hpK : p ∈ K <;>
      simp_all only [true_and,false_and,true_or,false_or,and_true,or_true,or_false,not_true_eq_false,
        not_false_eq_true]
    all_goals
      first
      | exact (hpU (incl hpA)).elim
      | exact (hpA (drop hpF)).elim
      | exact (Finset.disjoint_left.mp disjoint hpK (Finset.mem_sdiff.mpr ⟨hpU,hpA⟩)).elim
  · intro p hp q h
    have missF : q ∉ F := fun hq => (not_incident p hp q (Finset.mem_union_left K hq)) h
    have missK : q ∉ K := fun hq => (not_incident p hp q (Finset.mem_union_right F hq)) h
    simp [missF,missK]

end GridConstruct

end

section

open Finset SimpleGraph OMA.S_oeis_a360921
open scoped BigOperators Classical

namespace GridForest
noncomputable section

def endpointLoss {n : ℕ} (i : Fin n) : ℕ :=
  (if i.val = 0 then 1 else 0) + (if i.val + 1 = n then 1 else 0)

private lemma count_next {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if i.val+1 = j.val then 1 else 0) = if i.val+1 < n then 1 else 0 := by
  by_cases h : i.val+1 < n
  · let v : Fin n := ⟨i.val+1,h⟩
    have test (j : Fin n) : i.val+1=j.val ↔ j=v := by simp [v,Fin.ext_iff,eq_comm]
    simp [test,h]
  · have test (j : Fin n) : i.val+1 ≠ j.val := by omega
    simp [test,h]

private lemma count_prev {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if j.val+1 = i.val then 1 else 0) = if 0 < i.val then 1 else 0 := by
  by_cases h : 0 < i.val
  · let v : Fin n := ⟨i.val-1,by omega⟩
    have test (j : Fin n) : j.val+1=i.val ↔ j=v := by
      simp only [v, Fin.ext_iff]
      omega
    simp [test,h]
  · have test (j : Fin n) : j.val+1 ≠ i.val := by omega
    simp [test,h]

theorem path_degree_add_loss {n : ℕ} (i : Fin n) :
    (pathGraph n).degree i + endpointLoss i = 2 := by
  classical
  have split_test (j : Fin n) :
      (if (pathGraph n).Adj i j then 1 else 0) =
        (if i.val+1=j.val then 1 else 0) + (if j.val+1=i.val then 1 else 0) := by
    rw [pathGraph_adj]
    split_ifs <;> omega
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp_rw [split_test]
  rw [Finset.sum_add_distrib,count_next,count_prev]
  unfold endpointLoss
  split_ifs <;> omega

def boundaryLoss {n : ℕ} (v : Fin n × Fin n) := endpointLoss v.1 + endpointLoss v.2

theorem grid_degree_add_loss {n : ℕ} (v : Fin n × Fin n) :
    (grid n).degree v + boundaryLoss v = 4 := by
  have deg : (grid n).degree v = (pathGraph n).degree v.1 + (pathGraph n).degree v.2 := by
    exact @degree_boxProd _ _ (pathGraph n) (pathGraph n) v _ _
      (inferInstanceAs (Fintype ((grid n).neighborSet v)))
  rw [deg,boundaryLoss]
  have h := path_degree_add_loss v.1
  have k := path_degree_add_loss v.2
  omega

theorem path_loss_sum (m : ℕ) : ∑ i : Fin (m+1), endpointLoss i = 2 := by
  have first (i : Fin (m+1)) : i.val=0 ↔ i=0 := by
    constructor
    · intro hi; exact Fin.ext hi
    · rintro rfl; rfl
  have last (i : Fin (m+1)) : i.val+1=m+1 ↔ i=Fin.last m := by
    rw [Nat.add_right_cancel_iff]
    constructor
    · intro hi; exact Fin.ext hi
    · rintro rfl; rfl
  simp only [endpointLoss,first,last,Finset.sum_add_distrib]
  simp

theorem grid_loss_sum (m : ℕ) : ∑ v : Fin (m+1) × Fin (m+1), boundaryLoss v = 4*(m+1) := by
  simp [Fintype.sum_prod_type,boundaryLoss,Finset.sum_add_distrib, ← Finset.mul_sum,path_loss_sum]
  ring

end
end GridForest

end

section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace GridForest

/-- Summing the finite-tree edge formula separately over every component. -/
theorem forest_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    (∑ v, G.degree v) + 2 * Fintype.card G.ConnectedComponent = 2 * Fintype.card V := by
  classical
  have component (c : G.ConnectedComponent) :
      (∑ v : c.supp, G.degree (v : V)) + 2 = 2 * Fintype.card c.supp := by
    have tree : (G.induce c.supp).IsTree := ⟨c.connected_toSimpleGraph, hG.induce c.supp⟩
    have degree_eq (v : c.supp) : (G.induce c.supp).degree v = G.degree (v : V) :=
      degree_induce_of_neighborSet_subset fun _ ha => (c.mem_supp_congr_adj ha).mp v.property
    have count := tree.card_edgeFinset
    have handshake := (G.induce c.supp).sum_degrees_eq_twice_card_edges
    simp only [degree_eq] at handshake
    omega
  have total := Finset.sum_congr (s₁ := (Finset.univ : Finset G.ConnectedComponent))
    rfl (fun c _ => component c)
  have regroup (f : V → ℕ) :
      (∑ c : G.ConnectedComponent, ∑ v : c.supp, f (v : V)) = ∑ v, f v := by
    rw [← Fintype.sum_fiberwise G.connectedComponentMk f]
    apply Finset.sum_congr rfl
    intro c _
    congr 3
    apply Subsingleton.elim
  have dsum := regroup (fun v => G.degree v)
  have csum : (∑ c : G.ConnectedComponent, Fintype.card c.supp) = Fintype.card V := by
    simpa using regroup (fun _ => (1 : ℕ))
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, dsum, csum, Nat.cast_id, Nat.mul_comm] using total

section Cut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count oriented edges from one set into another, allowing overlap. -/
def darts (A B : Finset V) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

theorem darts_symm (A B : Finset V) : darts G A B = darts G B A := by
  unfold darts
  rw [Finset.sum_comm]
  congr! 2 with x hx y hy
  by_cases h : G.Adj x y
  · simp [h,h.symm]
  · have hh : ¬ G.Adj y x := fun h' => h h'.symm
    simp only [if_neg h, if_neg hh]

theorem darts_compl (A B : Finset V) : darts G A B + darts G A Bᶜ = darts G A univ := by
  unfold darts
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_add_sum_compl _ _

theorem darts_univ (A : Finset V) : darts G A univ = ∑ x ∈ A, G.degree x := by
  unfold darts
  apply Finset.sum_congr rfl
  intro x _
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]

theorem darts_induce (A : Finset V) :
    darts G A A = ∑ x : (A : Set V), (G.induce (A : Set V)).degree x := by
  have h := darts_univ (G.induce (A : Set V)) univ
  rw [← h]
  unfold darts
  change _ = ∑ x : A, ∑ y : A, if G.Adj (x : V) (y : V) then 1 else 0
  rw [← Finset.sum_coe_sort A (fun x => ∑ y ∈ A, if G.Adj x y then 1 else 0)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort A
    (fun y => if G.Adj (x : V) y then 1 else 0)).symm

/-- Splitting the ordered adjacency pairs at a vertex cut. -/
theorem cut_degree_identity (R : Finset V) :
    (∑ v, G.degree v) + darts G R R =
      darts G Rᶜ Rᶜ + 2 * ∑ v ∈ R, G.degree v := by
  have split := darts_compl G univ R
  have rem := darts_compl G Rᶜ R
  have gone := darts_compl G R R
  rw [darts_symm G univ R, darts_symm G univ Rᶜ] at split
  rw [darts_symm G Rᶜ R] at rem
  rw [← darts_univ, ← darts_univ]
  omega

end Cut
end GridForest

end

section

open Finset SimpleGraph OMA.S_oeis_a360921
open scoped BigOperators Classical

namespace GridForest

private theorem choose_one (m : ℕ) (i : Fin (m+2)) : ∃ j, (pathGraph (m+2)).Adj i j := by
  have loss := path_degree_add_loss i
  have cap : endpointLoss i ≤ 1 := by unfold endpointLoss; split_ifs <;> omega
  have d : 0 < ((pathGraph (m+2)).neighborFinset i).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp d
  exact ⟨j,by simpa only [SimpleGraph.mem_neighborFinset] using hj⟩

private theorem choose_two {m : ℕ} {i : Fin (m+2)} (hi : endpointLoss i = 0) :
    ∃ j k, (pathGraph _).Adj i j ∧ (pathGraph _).Adj i k ∧ j ≠ k := by
  have loss := path_degree_add_loss i
  have d : 1 < ((pathGraph (m+2)).neighborFinset i).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  simpa using Finset.one_lt_card_iff.mp d

theorem rim_two {m : ℕ} (v : Fin (m+2) × Fin (m+2)) (hv : 0 < boundaryLoss v) :
    ∃ u w, (grid _).Adj v u ∧ (grid _).Adj v w ∧ 0 < boundaryLoss u ∧
      0 < boundaryLoss w ∧ u ≠ w := by
  obtain ⟨x,y⟩ := v
  change 0 < endpointLoss x + endpointLoss y at hv
  by_cases hx : endpointLoss x = 0
  · obtain ⟨j,k,hj,hk,hjk⟩ := choose_two hx
    refine ⟨(j,y),(k,y),Or.inl ⟨hj,rfl⟩,Or.inl ⟨hk,rfl⟩,?_,?_,?_⟩
    · unfold boundaryLoss; dsimp; omega
    · unfold boundaryLoss; dsimp; omega
    · exact fun h => hjk (congrArg Prod.fst h)
  by_cases hy : endpointLoss y = 0
  · obtain ⟨j,k,hj,hk,hjk⟩ := choose_two hy
    refine ⟨(x,j),(x,k),Or.inr ⟨hj,rfl⟩,Or.inr ⟨hk,rfl⟩,?_,?_,?_⟩
    · unfold boundaryLoss; dsimp; omega
    · unfold boundaryLoss; dsimp; omega
    · exact fun h => hjk (congrArg Prod.snd h)
  obtain ⟨j,hj⟩ := choose_one m x
  obtain ⟨k,hk⟩ := choose_one m y
  refine ⟨(j,y),(x,k),Or.inl ⟨hj,rfl⟩,Or.inr ⟨hk,rfl⟩,?_,?_,?_⟩
  · unfold boundaryLoss; dsimp; omega
  · unfold boundaryLoss; dsimp; omega
  · exact fun h => hj.ne (congrArg Prod.fst h).symm

theorem forest_has_low_degree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsAcyclic) : ∃ v, G.degree v ≤ 1 := by
  classical
  by_contra! hn
  have sum := Finset.sum_le_sum (s := (univ : Finset V)) fun v _ => (show 2 ≤ G.degree v by
    have hv := hn v
    omega)
  have pos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos
  have total := forest_degree_sum G h
  simp at sum
  omega

/-- A finite tree/forest contains no induced nonempty set having two distinct
    internal neighbors at every one of its vertices. -/
theorem not_acyclic_of_two_neighbors {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (h : ∀ v, ∃ u w, G.Adj v u ∧ G.Adj v w ∧ u ≠ w) : ¬ G.IsAcyclic := by
  classical
  intro ha
  obtain ⟨v,hv⟩ := forest_has_low_degree G ha
  obtain ⟨u,w,hu,hw,ne⟩ := h v
  have hd := Finset.one_lt_card_iff.mpr
    (show ∃ u w, u ∈ G.neighborFinset v ∧ w ∈ G.neighborFinset v ∧ u ≠ w from
      ⟨u,w,by simpa using hu,by simpa using hw,ne⟩)
  rw [card_neighborFinset_eq_degree] at hd
  omega

/-- Two distinct two-step paths between distinct endpoints contradict a forest. -/
theorem no_square {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) {a b p q : V}
    (hab : a ≠ b) (hpq : p ≠ q) (hap : G.Adj a p) (hpb : G.Adj p b)
    (haq : G.Adj a q) (hqb : G.Adj q b) : False := by
  classical
  let wp : G.Walk a b := .cons hap (.cons hpb .nil)
  let wq : G.Walk a b := .cons haq (.cons hqb .nil)
  have pathp : wp.IsPath := by simp [wp, Walk.isPath_def, hap.ne, hpb.ne, hab]
  have pathq : wq.IsPath := by simp [wq, Walk.isPath_def, haq.ne, hqb.ne, hab]
  have eq := (h.subsingleton_path a b).elim (⟨wp,pathp⟩ : G.Path a b) ⟨wq,pathq⟩
  have list_eq := congrArg (fun z : G.Path a b => z.val.support) eq
  simp [wp,wq,hpq] at list_eq

theorem alternate_odd (k : ℕ) (p : ℕ → Prop)
    (step : ∀ i < 2*k+1, p (i+1) ↔ ¬p i) : p (2*k+1) ↔ ¬ p 0 := by
  classical
  induction k with
  | zero => exact step 0 (by omega)
  | succ k ih =>
    have prev := ih (fun i hi => step i (by omega))
    have one := step (2*k+1) (by omega)
    have two := step (2*k+2) (by omega)
    rw [show 2*(k+1)+1=2*k+2+1 by omega, two, one, not_not, prev]

theorem boundary_deletion {m : ℕ} (R : Finset (Fin (m+2) × Fin (m+2)))
    (h : ((grid (m+2)).induce ((R : Set (Fin (m+2) × Fin (m+2)))ᶜ)).IsAcyclic) :
    ∃ v ∈ R, 0 < boundaryLoss v := by
  classical
  by_contra! none
  let B : Set (Fin (m+2) × Fin (m+2)) := {v | 0 < boundaryLoss v}
  have inc : B ⊆ (R : Set _)ᶜ := by
    intro v hv hr
    exact (Nat.not_lt_of_ge (none v hr)) hv
  have forest := h.embedding ((grid (m+2)).induceHomOfLE inc)
  have : Nonempty B := ⟨⟨(0,0),by simp [B,boundaryLoss,endpointLoss]⟩⟩
  apply not_acyclic_of_two_neighbors ((grid (m+2)).induce B) _ forest
  intro v
  obtain ⟨u,w,ha,hb,hu,hw,ne⟩ := rim_two v.val v.property
  exact ⟨⟨u,hu⟩,⟨w,hw⟩,ha,hb,fun e => ne (congrArg Subtype.val e)⟩

end GridForest

end

section

open Finset SimpleGraph OMA.S_oeis_a360921
open scoped BigOperators Classical

namespace GridForest

theorem degree_and_loss {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (∑ v ∈ S, (grid n).degree v) + (∑ v ∈ S, boundaryLoss v) = 4*S.card := by
  rw [← Finset.sum_add_distrib]
  simp [grid_degree_add_loss,Nat.mul_comm]

/-- The doubled counting identity avoids division by the number of orientations
    of an edge with both endpoints removed. -/
theorem grid_forest_identity (m : ℕ) (R : Finset (Fin (m+2) × Fin (m+2)))
    (ha : ((grid (m+2)).induce (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))).IsAcyclic) :
    6*R.card+2 = 2*(m+1)^2 + 2*(∑ v ∈ R, boundaryLoss v) + darts (grid (m+2)) R R +
      2 * Fintype.card ((grid (m+2)).induce (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))).ConnectedComponent := by
  classical
  have cut := cut_degree_identity (grid _) R
  have rem := forest_degree_sum _ ha
  rw [← darts_induce (grid _) Rᶜ] at rem
  have remCard : Fintype.card (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2))) = Rᶜ.card := Fintype.card_coe _
  rw [remCard] at rem
  have gone := degree_and_loss R
  have all := degree_and_loss (univ : Finset (Fin (m+2) × Fin (m+2)))
  rw [grid_loss_sum (m+1)] at all
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at all
  have parts : Rᶜ.card + R.card = (m+2)*(m+2) := by
    rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]
    simp
  nlinarith only [cut, rem, gone, all, parts]

theorem positive_boundary_sum (m : ℕ) (R : Finset (Fin (m+2) × Fin (m+2)))
    (ha : ((grid (m+2)).induce (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))).IsAcyclic) :
    1 ≤ ∑ v ∈ R, boundaryLoss v := by
  have ha' := ha
  rw [Finset.coe_compl] at ha'
  obtain ⟨v,hv,hw⟩ := boundary_deletion R ha'
  exact le_trans hw <| Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv

theorem lower_bound_nonempty (m : ℕ) (R : Finset (Fin (m+2) × Fin (m+2)))
    (ha : ((grid (m+2)).induce (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))).IsAcyclic)
    [Nonempty (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))] : ((m+1)^2+3)/3 ≤ R.card := by
  have eqn := grid_forest_identity m R ha
  have bd := positive_boundary_sum m R ha
  have pos : 0 < Fintype.card ((grid (m+2)).induce
    (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))).ConnectedComponent :=
    Fintype.card_pos
  omega

end GridForest

end

section

open Finset SimpleGraph OMA.S_oeis_a360921
open scoped BigOperators Classical

namespace GridForest

theorem no_deleted_edge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (z : darts G R R = 0) {v w : V}
    (hv : v ∈ R) (hw : w ∈ R) : ¬ G.Adj v w := by
  intro h
  let f (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have hy : f v w ≤ ∑ y ∈ R, f v y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
  have hx : (∑ y ∈ R, f v y) ≤ darts G R R :=
    Finset.single_le_sum (f := fun x => ∑ y ∈ R, f x y) (fun _ _ => Nat.zero_le _) hv
  have one : f v w = 1 := if_pos h
  rw [one] at hy
  change (∑ y ∈ R, if G.Adj v y then 1 else 0) ≤ darts G R R at hx
  rw [z] at hx
  exact (Nat.not_succ_le_zero 0) (hy.trans hx)

theorem unique_positive_weight {V : Type*} [DecidableEq V] (R : Finset V) (f : V → ℕ)
    (h : ∑ v ∈ R, f v = 1) {r v : V} (hr : r ∈ R) (hrp : 0 < f r)
    (hv : v ∈ R) (hvp : 0 < f v) : v = r := by
  by_contra ne
  have he := Finset.sum_erase_add R f hr
  have ve : v ∈ R.erase r := Finset.mem_erase.mpr ⟨ne,hv⟩
  have hh : f v ≤ ∑ x ∈ R.erase r, f x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ve
  omega

/-- An intact boundary row and its two intact second-row endpoints cannot
    coexist with an independent deletion set on an even-length strip. -/
theorem no_even_rails {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R : Finset V) (forest : (G.induce ((R : Set V)ᶜ)).IsAcyclic)
    (indep : ∀ v ∈ R, ∀ w ∈ R, ¬ G.Adj v w) (k : ℕ) (outer inner : ℕ → V)
    (alive : ∀ i < 2*k+2, outer i ∉ R) (left : inner 0 ∉ R) (right : inner (2*k+1) ∉ R)
    (rung : ∀ i < 2*k+2, G.Adj (outer i) (inner i))
    (edgeO : ∀ i < 2*k+1, G.Adj (outer i) (outer (i+1)))
    (edgeI : ∀ i < 2*k+1, G.Adj (inner i) (inner (i+1)))
    (sep : ∀ i j, outer i ≠ inner j) : False := by
  classical
  let Live := ((R : Set V)ᶜ : Set V)
  have rule (i : ℕ) (hi : i < 2*k+1) : (inner (i+1) ∉ R) ↔ ¬ (inner i ∉ R) := by
    constructor
    · intro hnext hnow
      let u : Live := ⟨outer i,alive i (by omega)⟩
      let v : Live := ⟨inner (i+1),hnext⟩
      let p : Live := ⟨inner i,hnow⟩
      let q : Live := ⟨outer (i+1),alive (i+1) (by omega)⟩
      exact no_square forest (a := u) (b := v) (p := p) (q := q)
        (fun h => sep _ _ (congrArg Subtype.val h))
        (fun h => sep _ _ (congrArg Subtype.val h).symm)
        (rung i (by omega)) (edgeI i hi) (edgeO i hi) (rung (i+1) (by omega))
    · intro h hn
      exact indep _ (not_not.mp h) _ hn (edgeI i hi)
  exact (alternate_odd k (fun i => inner i ∉ R) rule).mp right left

theorem exceptional_boundary_impossible (k : ℕ) (hk : 1 ≤ k)
    (R : Finset (Fin (2*k+2) × Fin (2*k+2)))
    (ha : ((grid (2*k+2)).induce ((R : Set (Fin (2*k+2) × Fin (2*k+2)))ᶜ)).IsAcyclic)
    (hb : ∑ v ∈ R, boundaryLoss v = 1) (hd : darts (grid (2*k+2)) R R = 0) : False := by
  classical
  obtain ⟨r,hr,hpos⟩ := boundary_deletion R ha
  let n := 2*k+2
  let row (i : ℕ) : Fin n := ⟨i % n,Nat.mod_lt _ (by dsimp [n]; omega)⟩
  have rowval (i : ℕ) (hi : i < n) : (row i).val = i := Nat.mod_eq_of_lt hi
  have cols : ∃ x z : Fin n, 0 < endpointLoss x ∧ (pathGraph n).Adj x z ∧
      x ≠ r.1 ∧ z ≠ r.1 := by
    by_cases low : r.1.val < 2
    · refine ⟨⟨n-1,by dsimp [n]; omega⟩,⟨n-2,by dsimp [n]; omega⟩,?_,?_,?_,?_⟩
      · simp [endpointLoss,n]
      · rw [pathGraph_adj]; right; dsimp [n]; omega
      · intro he; have hh := congrArg Fin.val he; dsimp [n] at hh; omega
      · intro he; have hh := congrArg Fin.val he; dsimp [n] at hh; omega
    · refine ⟨⟨0,by dsimp [n]; omega⟩,⟨1,by dsimp [n]; omega⟩,?_,?_,?_,?_⟩
      · simp [endpointLoss]
      · rw [pathGraph_adj]; left; rfl
      · intro he
        have hh : 0 = r.1.val := congrArg Fin.val he
        omega
      · intro he
        have hh : 1 = r.1.val := congrArg Fin.val he
        omega
  obtain ⟨x,z,xend,xz,xne,zne⟩ := cols
  have survives (a b : Fin n) (hne : a ≠ r.1) (hp : 0 < boundaryLoss (a,b)) : (a,b) ∉ R := by
    intro h
    exact hne (congrArg Prod.fst (unique_positive_weight R boundaryLoss hb hr hpos h hp))
  have next (i : ℕ) (hi : i < 2*k+1) : (pathGraph n).Adj (row i) (row (i+1)) := by
    rw [pathGraph_adj]; left
    rw [rowval _ (by dsimp [n]; omega),rowval _ (by dsimp [n]; omega)]
  apply no_even_rails (grid _) R ha (fun v hv w hw => no_deleted_edge _ R hd hv hw) k
    (fun i => (x,row i)) (fun i => (z,row i))
  · intro i _; apply survives _ _ xne; unfold boundaryLoss; dsimp; omega
  · apply survives _ _ zne; simp [boundaryLoss,endpointLoss,row,n]
  · apply survives _ _ zne
    have e : 0 < endpointLoss (row (2*k+1)) := by
      unfold endpointLoss
      rw [rowval _ (by dsimp [n]; omega)]
      simp [n]
    unfold boundaryLoss; dsimp; omega
  · intro i _; exact Or.inl ⟨xz,rfl⟩
  · intro i hi; exact Or.inr ⟨next i hi,rfl⟩
  · intro i hi; exact Or.inr ⟨next i hi,rfl⟩
  · intro i j he; exact xz.ne (congrArg Prod.fst he)

end GridForest

end

section

open Finset SimpleGraph OMA.S_oeis_a360921
open scoped Classical

namespace GridForest

/-- It suffices to find a tree at least as large as the complementary forest
    for each feasible deletion set. This uses the official infimum and supremum. -/
theorem extrema_eq (n : ℕ)
    (realize : ∀ R : Finset (Fin n × Fin n), ((grid n).induce ((R : Set _)ᶜ)).IsAcyclic →
      ∃ S : Finset (Fin n × Fin n), ((grid n).induce (S : Set _)).IsTree ∧ n^2-R.card ≤ S.card) :
    a n = n^2-b n := by
  classical
  let forests : Set ℕ := {k | ∃ R : Finset (Fin n × Fin n), R.card=k ∧
    ((grid n).induce ((R : Set _)ᶜ)).IsAcyclic}
  let trees : Set ℕ := {k | ∃ S : Finset (Fin n × Fin n), S.card=k ∧
    ((grid n).induce (S : Set _)).IsTree}
  have card_full : Fintype.card (Fin n × Fin n) = n^2 := by simp [pow_two]
  have emptyForest : ((grid n).induce ((↑(univ : Finset (Fin n × Fin n)) : Set _)ᶜ)).IsAcyclic := by
    intro x
    exact False.elim (by simpa using x.property)
  have fne : forests.Nonempty := ⟨_,univ,rfl,emptyForest⟩
  obtain ⟨R,hr,hR⟩ := (show b n ∈ forests from Nat.sInf_mem fne)
  obtain ⟨S,hs,hS⟩ := realize R hR
  have sm : S.card ∈ trees := ⟨S,rfl,hs⟩
  have possible (k : ℕ) (hk : k ∈ trees) : k ≤ n^2-b n := by
    obtain ⟨U,rfl,hU⟩ := hk
    have q : Uᶜ.card ∈ forests := ⟨Uᶜ,rfl,by
      rw [Finset.coe_compl,compl_compl]
      exact hU.isAcyclic⟩
    have bb : b n ≤ Uᶜ.card := Nat.sInf_le q
    have cap := Finset.card_le_univ U
    rw [Finset.card_compl,card_full] at bb
    rw [card_full] at cap
    omega
  change sSup trees = _
  apply le_antisymm
  · exact csSup_le ⟨_,sm⟩ possible
  · rw [← hr]
    exact hS.trans (le_csSup ⟨n^2-b n, possible⟩ sm)

theorem one_grid : a 1 = 1^2-b 1 := by
  apply extrema_eq
  intro R _
  let S : Finset (Fin 1 × Fin 1) := univ
  have : Nonempty (S : Set (Fin 1 × Fin 1)) := ⟨⟨(0,0),by simp [S]⟩⟩
  refine ⟨S, IsTree.of_subsingleton, ?_⟩
  simp [S]

end GridForest

end

section

open Finset SimpleGraph OMA.S_oeis_a360921
open scoped BigOperators Classical

namespace GridForest

def lower (n : ℕ) := ((n-1)^2+3)/3
def target (n : ℕ) := lower n + if 3 ≤ n ∧ (n%6=0 ∨ n%6=2) then 1 else 0

theorem connected_even_minimal (k : ℕ) (hk : 1 ≤ k)
    (R : Finset (Fin (2*k+2) × Fin (2*k+2)))
    [Nonempty (↑(Rᶜ) : Set (Fin (2*k+2) × Fin (2*k+2)))]
    (ha : ((grid (2*k+2)).induce (↑(Rᶜ) : Set (Fin (2*k+2) × Fin (2*k+2)))).IsAcyclic)
    (count : 3*R.card = (2*k+1)^2+2) :
    ((grid (2*k+2)).induce (↑(Rᶜ) : Set (Fin (2*k+2) × Fin (2*k+2)))).Connected := by
  classical
  let H := (grid (2*k+2)).induce (↑(Rᶜ) : Set _)
  by_cases hc : Fintype.card H.ConnectedComponent ≤ 1
  · exact ⟨fun x y => ConnectedComponent.exact (Fintype.card_le_one_iff.mp hc
      (H.connectedComponentMk x) (H.connectedComponentMk y))⟩
  have eqn := grid_forest_identity (2*k) R ha
  dsimp [H] at hc
  have pos := positive_boundary_sum (2*k) R ha
  have ha' := ha
  rw [Finset.coe_compl] at ha'
  exact (exceptional_boundary_impossible k hk R ha'
    (by omega) (by omega)).elim

private theorem three_lower {n : ℕ} (hn : 3 ≤ n) (he : n%6=0 ∨ n%6=2) :
    3*lower n=(n-1)^2+2 := by
  have modlim : (n-1)%3=1 ∨ (n-1)%3=2 := by omega
  have hmod : (n-1)^2%3=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases modlim with h|h <;> rw [h]
  unfold lower
  omega

/-- The verified construction need meet only the easier target, even in
    residue classes where the lower forest bound is one smaller. -/
theorem of_target_tree (m : ℕ)
    (tree : ∃ S : Finset (Fin (m+2) × Fin (m+2)),
      ((grid (m+2)).induce (S : Set (Fin (m+2) × Fin (m+2)))).IsTree ∧
        S.card + target (m+2) = (m+2)^2) :
    a (m+2) = (m+2)^2 - b (m+2) := by
  classical
  obtain ⟨S,hS,hsize⟩ := tree
  apply extrema_eq
  intro R hR
  by_cases enough : target (m+2) ≤ R.card
  · exact ⟨S,hS,by omega⟩
  have acyclic : ((grid (m+2)).induce (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))).IsAcyclic := by
    rw [Finset.coe_compl]
    exact hR
  by_cases nonempty : Nonempty (↑(Rᶜ) : Set (Fin (m+2) × Fin (m+2)))
  · have bound := lower_bound_nonempty m R acyclic
    have base : lower (m+2) ≤ R.card := by simpa [lower] using bound
    have exc : 3 ≤ m+2 ∧ ((m+2)%6=0 ∨ (m+2)%6=2) := by
      by_contra ne
      rw [target,if_neg ne,Nat.add_zero] at enough
      omega
    have exactCard : R.card = lower (m+2) := by
      simp only [target,if_pos exc] at enough
      omega
    have three := three_lower exc.1 exc.2
    obtain ⟨k,hk,hm⟩ : ∃ k, 1 ≤ k ∧ m=2*k := ⟨m/2,by omega,by omega⟩
    subst m
    have connected := connected_even_minimal k hk R acyclic (by simpa [exactCard] using three)
    refine ⟨Rᶜ,⟨connected,acyclic⟩,?_⟩
    simp [Finset.card_compl,pow_two]
  · have empty : Rᶜ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact nonempty ⟨⟨v,hv⟩⟩
    have hc : (m+2)^2-R.card = 0 := by
      have eq := Finset.card_compl R
      simpa [empty,pow_two] using eq.symm
    exact ⟨S,hS,by omega⟩

end GridForest

end

section

open Finset SimpleGraph OMA.S_oeis_a360921

namespace GridForest

private theorem lower_step (n t : ℕ) (hn : 1 ≤ n) :
    lower (n+3*t) = lower n + t*(2*(n-1)+3*t) := by
  have sub : n+3*t-1 = (n-1)+3*t := by omega
  have expand :
      ((n-1)+3*t)^2+3 = ((n-1)^2+3) + t*(2*(n-1)+3*t)*3 := by ring
  rw [lower,lower,sub,expand,Nat.add_mul_div_right _ _ (by decide : 0 < 3)]

theorem odd_step_target (n : ℕ) (hn : 1 ≤ n) (ho : n%2=1) :
    target (n+6) = target n + 4*n+8 := by
  have low := lower_step n 2 hn
  change lower (n+6) = _ at low
  have ha : ¬ (3 ≤ n ∧ (n%6=0 ∨ n%6=2)) := by omega
  have hb : ¬ (3 ≤ n+6 ∧ ((n+6)%6=0 ∨ (n+6)%6=2)) := by omega
  rw [target,target,if_neg ha,if_neg hb]
  omega

theorem even_join_target (n : ℕ) (hn : 9 ≤ n) (hnr : n%6=3 ∨ n%6=5) :
    target (n+3) = target n + 2*n+2 := by
  have low := lower_step n 1 (by omega)
  change lower (n+3) = _ at low
  have ha : ¬ (3 ≤ n ∧ (n%6=0 ∨ n%6=2)) := by omega
  have hb : 3 ≤ n+3 ∧ ((n+3)%6=0 ∨ (n+3)%6=2) := by omega
  rw [target,target,if_neg ha,if_pos hb]
  omega

def TreeAt (n : ℕ) : Prop :=
  ∃ S : Finset (Fin n × Fin n),
    ((grid n).induce (S : Set (Fin n × Fin n))).IsTree ∧ S.card + target n = n^2

theorem odd_invariant_all (P : ℕ → Prop) (s9 : P 9) (s11 : P 11)
    (s13 : P 13) (s15 : P 15) (grow : ∀ n, 11 ≤ n → n%2=1 → P n → P (n+6)) :
    ∀ n, 9 ≤ n → n%2=1 → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho
    by_cases large : 17 ≤ n
    · have previous := ih (n-6) (by omega) (by omega) (by omega)
      have step := grow (n-6) (by omega) (by omega) previous
      rwa [Nat.sub_add_cancel (by omega : 6 ≤ n)] at step
    · have below : n=9 ∨ n=11 ∨ n=13 ∨ n=15 := by omega
      rcases below with rfl|rfl|rfl|rfl
      · exact s9
      · exact s11
      · exact s13
      · exact s15

/-- Assemble the small boards, the stable odd joins, and the two even constructions
    into the exact quantifiers of A360921. -/
theorem platform_of_constructions (P : ℕ → Prop)
    (small : ∀ n, 2 ≤ n → n ≤ 9 → TreeAt n)
    (stable : ∀ n, 9 ≤ n → n%2=1 → P n)
    (odd_tree : ∀ n, 9 ≤ n → n%2=1 → P n → TreeAt n)
    (join_tree : ∀ m, 9 ≤ m → (m%6=3 ∨ m%6=5) → P m → TreeAt (m+3))
    (four_tree : ∀ n, n%6=4 → TreeAt n) :
    ∀ n : ℕ, 1 ≤ n → a n = n^2-b n := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    exact one_grid
  have exists_tree : TreeAt n := by
    by_cases hs : n ≤ 9
    · exact small n (by omega) hs
    by_cases od : n%2=1
    · exact odd_tree n (by omega) od (stable n (by omega) od)
    by_cases four : n%6=4
    · exact four_tree n four
    have hm : 9 ≤ n-3 := by omega
    have rh : (n-3)%6=3 ∨ (n-3)%6=5 := by omega
    have om : (n-3)%2=1 := by omega
    have joined := join_tree (n-3) hm rh (stable _ hm om)
    rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)] at joined
  have hn' : n-2+2=n := Nat.sub_add_cancel (by omega)
  have htree : TreeAt (n-2+2) := hn'.symm ▸ exists_tree
  simpa only [hn'] using of_target_tree (n-2) htree

end GridForest

end

section

open Finset SimpleGraph

namespace GridConstruct

/-- The part of the shifted old board where a width-six join changes points. -/
def windowSix (p : Cell) : Prop :=
  (6 ≤ p.2 ∧ p.2 < 8 ∧ p.1 < 6) ∨ (8 ≤ p.2 ∧ p.2 < 11 ∧ p.1 < 5)

instance (p : Cell) : Decidable (windowSix p) := by
  unfold windowSix
  infer_instance

def droppedSix : Finset Cell := {(2,6),(4,6),(1,9)}
def restoredSix : Finset Cell := {(0,9),(3,7)}

theorem six_edit_inside (p : Cell) (hp : p ∈ droppedSix ∪ restoredSix) : windowSix p := by
  rcases p with ⟨x,y⟩
  simp only [droppedSix,restoredSix,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq] at hp
  unfold windowSix
  dsimp
  omega

theorem six_edit_neighbor (p q : Cell) (hp : 6 < p.2)
    (hq : q ∈ droppedSix ∪ restoredSix) (he : lattice.Adj p q) : windowSix p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [droppedSix,restoredSix,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq] at hq
  change (y=v ∧ (x+1=u ∨ u+1=x)) ∨ (x=u ∧ (y+1=v ∨ v+1=y)) at he
  change 6 < y at hp
  unfold windowSix
  dsimp
  omega

theorem three_edit_neighbor (p : Cell) (hp : 3 < p.2) (he : lattice.Adj p (3,3)) :
    p = (3,4) := by
  rcases p with ⟨x,y⟩
  change (y=3 ∧ (x+1=3 ∨ 3+1=x)) ∨ (x=3 ∧ (y+1=3 ∨ 3+1=y)) at he
  change 3 < y at hp
  simp only [Prod.mk.injEq]
  omega

theorem outside_not_adjacent (m w : ℕ) {p q : Cell}
    (inside : p.1+1 < m ∧ w < p.2) (outside : m ≤ q.1 ∨ q.2 < w) :
    ¬ lattice.Adj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  change x+1 < m ∧ w < y at inside
  change m ≤ u ∨ v < w at outside
  change ¬ ((y=v ∧ (x+1=u ∨ u+1=x)) ∨ (x=u ∧ (y+1=v ∨ v+1=y)))
  omega

/-- Before shifting the left-bottom corner, the retained pattern of its window. -/
def oldCornerLive : Finset Cell :=
  {(0,0),(0,1),(0,2),(0,4),(1,0),(1,2),(1,3),(1,4),(2,0),(2,1),
    (2,3),(3,0),(3,2),(3,3),(3,4),(4,0),(4,1),(4,3),(5,0)}

def joinedInvariant (n : ℕ) : Prop :=
  ∃ S : Finset Cell,
    S ⊆ board n ∧ (lattice.induce (↑S : Set Cell)).IsTree ∧
    S.card + GridForest.target n = n^2 ∧
    (∀ i < n, (i,0) ∈ S ∧ (n-1,i) ∈ S) ∧ (3,1) ∉ S ∧
    (11 ≤ n → ∀ x y, windowSix (x,y+6) → ((x,y) ∈ S ↔ (x,y) ∈ oldCornerLive))

theorem joined_realizes (n : ℕ) (hs : joinedInvariant n) : GridForest.TreeAt n := by
  obtain ⟨S,boardSubset,acyclic,size,_⟩ := hs
  obtain ⟨T,ht,cardEq⟩ := lattice_to_grid boardSubset acyclic
  exact ⟨T,ht,by rwa [cardEq]⟩

def outsideSixErased (m : ℕ) (p : Cell) : Prop :=
  let x := p.1
  let y := p.2
  let j := x-m
  if x < m then
    (y=1 ∧ x%2=1) ∨ ((y=2 ∨ y=4) ∧ 2 ≤ x ∧ x%2=0) ∨
    (y=3 ∧ x=0) ∨ (y=5 ∧ x%2=1 ∧ x ≠ 3)
  else if y < 6 then
    (y=1 ∧ (j=0 ∨ j=2 ∨ j=4)) ∨ ((y=2 ∨ y=4) ∧ (j=1 ∨ j=3)) ∨
    (y=3 ∧ j=4) ∨ (y=5 ∧ (j=0 ∨ j=4))
  else
    let d := m+5-y
    (d=1 ∧ (j=0 ∨ j=2 ∨ j=4)) ∨
    (2 ≤ d ∧ ((d%2=0 ∧ (j=1 ∨ j=3)) ∨ (d%2=1 ∧ (j=0 ∨ j=4))))

def outsideThreeErased (m : ℕ) (p : Cell) : Prop :=
  let x := p.1
  let y := p.2
  (y=0 ∧ x=1) ∨ (y=1 ∧ 2 ≤ x ∧ x%2=0) ∨
  (y=2 ∧ (x=1 ∨ (5 ≤ x ∧ x < m+1 ∧ x%2=1))) ∨ (y=3 ∧ x=m+1) ∨
  (4 ≤ y ∧ x=m+y%2)

instance (m : ℕ) : DecidablePred (outsideSixErased m) := by
  intro p
  unfold outsideSixErased
  infer_instance

instance (m : ℕ) : DecidablePred (outsideThreeErased m) := by
  intro p
  unfold outsideThreeErased
  infer_instance

def outsideLive (m w : ℕ) (erased : Cell → Prop) [DecidablePred erased] : Finset Cell :=
  (board (m+w)).filter fun p => (m ≤ p.1 ∨ p.2 < w) ∧ ¬ erased p

def oldPatch (m w : ℕ) : Finset Cell :=
  (board m).filter fun p => p.2=0 ∨ p.1+1=m ∨ (w=6 ∧ p ∈ oldCornerLive)

def patchBefore (m w : ℕ) : Finset Cell := (oldPatch m w).map (shiftUp w)

def patchAfterSix (m : ℕ) : Finset Cell :=
  (patchBefore m 6 \ droppedSix) ∪ (restoredSix ∪ outsideLive m 6 (outsideSixErased m))

def patchAfterThree (m : ℕ) : Finset Cell :=
  (patchBefore m 3 \ {(3,3)}) ∪ outsideLive m 3 (outsideThreeErased m)

theorem shifted_membership (S : Finset Cell) (w : ℕ) (p : Cell) :
    p ∈ S.map (shiftUp w) ↔ w ≤ p.2 ∧ (p.1,p.2-w) ∈ S := by
  rcases p with ⟨x,y⟩
  constructor
  · intro hp
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_map.mp hp
    change (a,b+w)=(x,y) at he
    injection he with hx hy
    subst x
    subst y
    simp [hab]
  · rintro ⟨hw,hp⟩
    refine Finset.mem_map.mpr ⟨(x,y-w),hp,?_⟩
    change (x,y-w+w)=(x,y)
    rw [Nat.sub_add_cancel hw]

theorem patch_before_membership (m w : ℕ) (p : Cell) :
    p ∈ patchBefore m w ↔
      p.1 < m ∧ w ≤ p.2 ∧ p.2 < m+w ∧
        (p.2=w ∨ p.1+1=m ∨ (w=6 ∧ (p.1,p.2-w) ∈ oldCornerLive)) := by
  classical
  rw [patchBefore,shifted_membership,oldPatch]
  simp only [Finset.mem_filter,mem_board,Prod.fst,Prod.snd]
  have hi : w ≤ p.2 → (p.2-w < m ↔ p.2 < m+w) := by omega
  have eq : w ≤ p.2 → (p.2-w=0 ↔ p.2=w) := by omega
  grind

theorem outside_live_edge (m w : ℕ) (P : Cell → Prop) [DecidablePred P] (p : Cell)
    (hp : p ∈ outsideLive m w P) : m ≤ p.1 ∨ p.2 < w := by
  classical
  exact (Finset.mem_filter.mp hp).2.1

theorem outside_live_membership (m w : ℕ) (P : Cell → Prop) [DecidablePred P] (p : Cell) :
    p ∈ outsideLive m w P ↔
      p.1 < m+w ∧ p.2 < m+w ∧ (m ≤ p.1 ∨ p.2 < w) ∧ ¬ P p := by
  simp only [outsideLive,Finset.mem_filter,mem_board,and_assoc]

theorem old_inside (m w : ℕ) (S : Finset Cell) (hS : S ⊆ board m)
    (p : Cell) (hp : p ∈ S.map (shiftUp w)) :
    p.1 < m ∧ w ≤ p.2 ∧ p.2 < m+w := by
  obtain ⟨hw,hold⟩ := (shifted_membership S w p).mp hp
  obtain ⟨hx,hy⟩ := mem_board.mp (hS hold)
  exact ⟨hx,hw,by omega⟩

theorem exterior_strict (m w : ℕ) (S : Finset Cell) (hS : S ⊆ board m) (p : Cell)
    (hp : p ∈ S.map (shiftUp w) \ patchBefore m w) :
    p.1+1 < m ∧ w < p.2 := by
  obtain ⟨hpos,hnot⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hx,hw,hy⟩ := old_inside m w S hS p hpos
  have nei (hit : p.2=w ∨ p.1+1=m) : False :=
    hnot ((patch_before_membership m w p).mpr ⟨hx,hw,hy,hit.imp id Or.inl⟩)
  have dx : p.1+1 ≠ m := fun h => nei (Or.inr h)
  have dy : p.2 ≠ w := fun h => nei (Or.inl h)
  omega

theorem window_in_patch {m : ℕ} {S : Finset Cell}
    (hS : S ⊆ board m)
    (pattern : ∀ x y, windowSix (x,y+6) → ((x,y) ∈ S ↔ (x,y) ∈ oldCornerLive))
    {p : Cell} (hp : p ∈ S.map (shiftUp 6)) (win : windowSix p) :
    p ∈ patchBefore m 6 := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hw,hy⟩ := old_inside m 6 S hS (x,y) hp
  have back : y-6+6=y := Nat.sub_add_cancel hw
  have got : (x,y-6) ∈ oldCornerLive :=
    (pattern x (y-6) (by simpa only [back] using win)).mp ((shifted_membership S 6 _).mp hp).2
  exact (patch_before_membership m 6 _).mpr ⟨hx,hw,hy,Or.inr (Or.inr ⟨rfl,got⟩)⟩

theorem patch_before_subset {m w : ℕ} {S : Finset Cell}
    (rims : ∀ i < m, (i,0) ∈ S ∧ (m-1,i) ∈ S)
    (pattern : w=6 → ∀ x y, windowSix (x,y+6) → ((x,y) ∈ S ↔ (x,y) ∈ oldCornerLive)) :
    patchBefore m w ⊆ S.map (shiftUp w) := by
  intro p hp
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hw,hy,kind⟩ := (patch_before_membership m w _).mp hp
  have ht : y-w < m := by omega
  refine (shifted_membership S w (x,y)).mpr ⟨hw,?_⟩
  rcases kind with hrow | hcol | ⟨hwidth,hcorner⟩
  · have zero : y-w=0 := by omega
    simpa only [zero] using (rims x hx).1
  · have last : x=m-1 := by omega
    simpa only [last] using (rims (y-w) ht).2
  · have hfinite : ∀ p ∈ oldCornerLive, windowSix (p.1,p.2+6) := by
      rintro ⟨x,y⟩ hp
      simp only [oldCornerLive,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hp
      unfold windowSix
      dsimp
      omega
    have window := hfinite (x,y-w) hcorner
    exact (pattern hwidth x (y-w) window).mpr hcorner

def joinSix (m : ℕ) (S : Finset Cell) : Finset Cell :=
  (S.map (shiftUp 6) \ droppedSix) ∪
    (restoredSix ∪ outsideLive m 6 (outsideSixErased m))

def joinThree (m : ℕ) (S : Finset Cell) : Finset Cell :=
  (S.map (shiftUp 3) \ {(3,3)}) ∪ outsideLive m 3 (outsideThreeErased m)

theorem six_join_tree (m : ℕ) (hm : 11 ≤ m) (S : Finset Cell)
    (hS : S ⊆ board m) (tree : (lattice.induce (↑S : Set Cell)).IsTree)
    (rims : ∀ i < m, (i,0) ∈ S ∧ (m-1,i) ∈ S)
    (pattern : ∀ x y, windowSix (x,y+6) → ((x,y) ∈ S ↔ (x,y) ∈ oldCornerLive))
    (before : (lattice.induce (↑(patchBefore m 6) : Set Cell)).IsTree)
    (after : (lattice.induce (↑(patchAfterSix m) : Set Cell)).IsTree) :
    (lattice.induce (↑(joinSix m S) : Set Cell)).IsTree := by
  classical
  apply replace_patch_by_edits (shiftUp_tree 6 tree) before after
    (patch_before_subset rims (fun _ => pattern))
  · rintro ⟨x,y⟩ hp
    simp only [droppedSix,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hp
    rw [patch_before_membership]
    rcases hp with h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [oldCornerLive] <;> omega
  · apply Finset.disjoint_left.mpr
    intro q hq hp
    obtain ⟨qold,qnot⟩ := Finset.mem_sdiff.mp hp
    rcases Finset.mem_union.mp hq with hr|hout
    · exact qnot (window_in_patch hS pattern qold
        (six_edit_inside q (Finset.mem_union_right droppedSix hr)))
    · have inold := old_inside m 6 S hS q qold
      have outside := outside_live_edge m 6 _ q hout
      omega
  · intro p hp q hq adj
    have inside := exterior_strict m 6 S hS p hp
    have posted := (Finset.mem_sdiff.mp hp)
    rcases Finset.mem_union.mp hq with hd|hq
    · exact posted.2 (window_in_patch hS pattern posted.1
        (six_edit_neighbor p q inside.2 (Finset.mem_union_left restoredSix hd) adj))
    · rcases Finset.mem_union.mp hq with hr|he
      · exact posted.2 (window_in_patch hS pattern posted.1
          (six_edit_neighbor p q inside.2 (Finset.mem_union_right droppedSix hr) adj))
      · exact outside_not_adjacent m 6 inside (outside_live_edge m 6 _ q he) adj

theorem three_join_tree (m : ℕ) (hm : 9 ≤ m) (S : Finset Cell)
    (hS : S ⊆ board m) (tree : (lattice.induce (↑S : Set Cell)).IsTree)
    (rims : ∀ i < m, (i,0) ∈ S ∧ (m-1,i) ∈ S) (missing : (3,1) ∉ S)
    (before : (lattice.induce (↑(patchBefore m 3) : Set Cell)).IsTree)
    (after : (lattice.induce (↑(patchAfterThree m) : Set Cell)).IsTree) :
    (lattice.induce (↑(joinThree m S) : Set Cell)).IsTree := by
  classical
  have pattern : 3=6 → ∀ x y, windowSix (x,y+6) →
      ((x,y) ∈ S ↔ (x,y) ∈ oldCornerLive) := by intro impossible; omega
  apply replace_patch_by_edits (shiftUp_tree 3 tree) before after (patch_before_subset rims pattern)
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    rw [patch_before_membership]
    exact ⟨by omega,by omega,by omega,Or.inl rfl⟩
  · apply Finset.disjoint_left.mpr
    intro q hq hqu
    have inold := old_inside m 3 S hS q (Finset.mem_sdiff.mp hqu).1
    have outside := outside_live_edge m 3 _ q hq
    omega
  · intro p hp q hq adj
    have inside := exterior_strict m 3 S hS p hp
    rcases Finset.mem_union.mp hq with hd|he
    · obtain rfl := Finset.mem_singleton.mp hd
      have whereP := three_edit_neighbor p inside.2 adj
      subst p
      exact missing ((shifted_membership S 3 (3,4)).mp (Finset.mem_sdiff.mp hp).1).2
    · exact outside_not_adjacent m 3 inside (outside_live_edge m 3 _ q he) adj

theorem join_six_subset {m : ℕ} (hm : 11 ≤ m) {S : Finset Cell} (hS : S ⊆ board m) :
    joinSix m S ⊆ board (m+6) := by
  intro p hp
  rcases Finset.mem_union.mp hp with old|new
  · have inside := old_inside m 6 S hS p (Finset.mem_sdiff.mp old).1
    exact mem_board.mpr ⟨by omega,inside.2.2⟩
  · rcases Finset.mem_union.mp new with restored|exterior
    · have window := six_edit_inside p (Finset.mem_union_right droppedSix restored)
      unfold windowSix at window
      exact mem_board.mpr ⟨by omega,by omega⟩
    · have bounds := (outside_live_membership m 6 _ p).mp exterior
      exact mem_board.mpr ⟨bounds.1,bounds.2.1⟩

theorem join_three_subset {m : ℕ} {S : Finset Cell} (hS : S ⊆ board m) :
    joinThree m S ⊆ board (m+3) := by
  intro p hp
  rcases Finset.mem_union.mp hp with old|new
  · have inside := old_inside m 3 S hS p (Finset.mem_sdiff.mp old).1
    exact mem_board.mpr ⟨by omega,inside.2.2⟩
  · have bounds := (outside_live_membership m 3 _ p).mp new
    exact mem_board.mpr ⟨bounds.1,bounds.2.1⟩

theorem join_six_rims (m : ℕ) (hm : 11 ≤ m) (S : Finset Cell) :
    ∀ i < m+6, (i,0) ∈ joinSix m S ∧ (m+6-1,i) ∈ joinSix m S := by
  intro i hi
  have x : m+6-1=m+5 := by omega
  rw [x]
  constructor
  · apply Finset.mem_union_right _
    apply Finset.mem_union_right _
    rw [outside_live_membership]
    refine ⟨hi,by omega,Or.inr (by omega),?_⟩
    simp only [outsideSixErased]
    split_ifs <;> simp_all
  · apply Finset.mem_union_right _
    apply Finset.mem_union_right _
    rw [outside_live_membership]
    refine ⟨by omega,hi,Or.inl (by omega),?_⟩
    have shift : m+5-m=5 := by omega
    have above : ¬ m+5 < m := by omega
    simp [outsideSixErased,above,shift]

theorem join_six_skip (m : ℕ) (hm : 11 ≤ m) (S : Finset Cell) :
    (3,1) ∉ joinSix m S := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · have hcol := (shifted_membership S 6 (3,1)).mp (Finset.mem_sdiff.mp h).1
    omega
  · rcases Finset.mem_union.mp h with h|h
    · simp [restoredSix] at h
    · have hn := ((outside_live_membership m 6 _ (3,1)).mp h).2.2.2
      have x : 3 < m := by omega
      exact hn (by simp [outsideSixErased,x])

set_option maxHeartbeats 1000000 in
theorem join_six_window (m : ℕ) (hm : 11 ≤ m) (S : Finset Cell) :
    ∀ x y, windowSix (x,y+6) → ((x,y) ∈ joinSix m S ↔ (x,y) ∈ oldCornerLive) := by
  intro x y h
  obtain ⟨hx,hy⟩ : x < 6 ∧ y < 5 := by unfold windowSix at h; dsimp at h; omega
  have notShifted : (x,y) ∉ S.map (shiftUp 6) := by
    intro hp
    have hw := ((shifted_membership S 6 (x,y)).mp hp).1
    omega
  have noRestore : (x,y) ∉ restoredSix := by
    simp only [restoredSix,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have xm : x < m := by omega
  have yn : y < m+6 := by omega
  have xn : x < m+6 := by omega
  have yw : y < 6 := by omega
  simp only [joinSix,Finset.mem_union,Finset.mem_sdiff,notShifted,noRestore,false_or,false_and,
    outside_live_membership,xn,yn,yw,or_true,and_true,true_and,outsideSixErased,xm,if_true]
  interval_cases x <;> interval_cases y <;> simp_all [oldCornerLive,windowSix]

end GridConstruct

end

section

open Finset SimpleGraph

namespace GridConstruct

theorem size_bound_at_least_two (n : ℕ) (hn : 2 ≤ n) :
    bound n = GridForest.target n := by
  simp only [bound,GridForest.target,GridForest.lower,if_neg (by omega : n ≠ 1)]

theorem small_realizes (n : ℕ) (hn : 2 ≤ n) (small : n ≤ 9) : GridForest.TreeAt n := by
  obtain ⟨S,t,c⟩ := small_grid n (by omega) small
  exact ⟨S,t,by simpa only [size_bound_at_least_two n hn] using c⟩

theorem stable_seed (s : Seed) (width : 2 ≤ s.width)
    (tree : (lattice.induce (seedLive s : Set Cell)).IsTree)
    (size : (seedLive s).card + bound s.width = s.width^2)
    (rims : ∀ i : Fin s.width, (liveAt s (i.val,0) && liveAt s (s.width-1,i.val)) = true)
    (skip : liveAt s (3,1) = false)
    (window : 11 ≤ s.width → ∀ x : Fin 6, ∀ y : Fin 5,
      windowSix (x.val,y.val+6) → ((liveAt s (x.val,y.val)=true) ↔ (x.val,y.val)∈oldCornerLive)) :
    joinedInvariant s.width := by
  refine ⟨seedLive s,seed_subset s,tree,?_,?_,?_,?_⟩
  · simpa only [size_bound_at_least_two s.width width] using size
  · intro i hi
    have hh : liveAt s (i,0)=true ∧ liveAt s (s.width-1,i)=true := by
      simpa only [Bool.and_eq_true] using rims ⟨i,hi⟩
    exact ⟨(liveAt_spec s _).mp hh.1,(liveAt_spec s _).mp hh.2⟩
  · intro present
    have h := (liveAt_spec s _).mpr present
    rw [skip] at h
    contradiction
  · intro h x y hxy
    have coords : x < 6 ∧ y < 5 := by unfold windowSix at hxy; dsimp at hxy; omega
    exact (liveAt_spec s _).symm.trans (window h ⟨x,coords.1⟩ ⟨y,coords.2⟩ hxy)

set_option maxRecDepth 5000 in
theorem stable9 : joinedInvariant 9 :=
  stable_seed seed9 (by decide) seed9_tree seed9_card (by decide) (by decide)
    (by intro impossible; change 11 ≤ 9 at impossible; omega)

set_option maxRecDepth 5000 in
theorem stable11 : joinedInvariant 11 :=
  stable_seed seed11 (by decide) seed11_tree seed11_card (by decide) (by decide)
    (by intro _; decide)

set_option maxRecDepth 5000 in
theorem stable13 : joinedInvariant 13 :=
  stable_seed seed13 (by decide) seed13_tree seed13_card (by decide) (by decide)
    (by intro _; decide)

set_option maxRecDepth 5000 in
theorem stable15 : joinedInvariant 15 :=
  stable_seed seed15 (by decide) seed15_tree seed15_card (by decide) (by decide)
    (by intro _; decide)

end GridConstruct

end

section

open Finset SimpleGraph

namespace GridConstruct

private theorem shifted_disjoint_exterior {m w : ℕ} {S : Finset Cell} (subset : S ⊆ board m)
    (P : Cell → Prop) [DecidablePred P] :
    Disjoint (S.map (shiftUp w)) (outsideLive m w P) := by
  apply Finset.disjoint_left.mpr
  intro p hp he
  have old := old_inside m w S subset p hp
  have out := outside_live_edge m w P p he
  omega

private theorem restored_disjoint_old {S : Finset Cell}
    (pattern : ∀ x y, windowSix (x,y+6) → ((x,y) ∈ S ↔ (x,y) ∈ oldCornerLive)) :
    Disjoint (S.map (shiftUp 6)) restoredSix := by
  apply Finset.disjoint_left.mpr
  intro p hp hr
  have cells : p=(0,9) ∨ p=(3,7) := by simpa [restoredSix] using hr
  rcases cells with rfl|rfl
  · have h : (0,3) ∈ S := ((shifted_membership S 6 (0,9)).mp hp).2
    have w : windowSix (0,3+6) := by decide
    have contradicts := (pattern 0 3 w).mp h
    simp [oldCornerLive] at contradicts
  · have h : (3,1) ∈ S := ((shifted_membership S 6 (3,7)).mp hp).2
    have w : windowSix (3,1+6) := by decide
    have contradicts := (pattern 3 1 w).mp h
    simp [oldCornerLive] at contradicts

private theorem restored_disjoint_exterior (m : ℕ) (hm : 11 ≤ m) :
    Disjoint restoredSix (outsideLive m 6 (outsideSixErased m)) := by
  apply Finset.disjoint_left.mpr
  intro p hp he
  have w := six_edit_inside p (Finset.mem_union_right droppedSix hp)
  have out := outside_live_edge m 6 _ p he
  unfold windowSix at w
  omega

theorem join_six_card (m : ℕ) (hm : 11 ≤ m) {S : Finset Cell} (subset : S ⊆ board m)
    (rims : ∀ i < m, (i,0) ∈ S ∧ (m-1,i) ∈ S)
    (pattern : ∀ x y, windowSix (x,y+6) → ((x,y) ∈ S ↔ (x,y) ∈ oldCornerLive)) :
    (joinSix m S).card+1 = S.card+(outsideLive m 6 (outsideSixErased m)).card := by
  have drop : droppedSix ⊆ patchBefore m 6 := by
    rintro ⟨x,y⟩ hp
    simp only [droppedSix,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hp
    rw [patch_before_membership]
    rcases hp with h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [oldCornerLive] <;> omega
  have old := drop.trans (patch_before_subset rims (fun _ => pattern))
  have cuts := Finset.card_sdiff_add_card_eq_card old
  have exactDrop : droppedSix.card = 3 := by decide
  have exactRestore : restoredSix.card = 2 := by decide
  have d : Disjoint (S.map (shiftUp 6) \ droppedSix)
      (restoredSix ∪ outsideLive m 6 (outsideSixErased m)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hmem := (Finset.mem_sdiff.mp hp).1
    rcases Finset.mem_union.mp hq with h|h
    · exact Finset.disjoint_left.mp (restored_disjoint_old pattern) hmem h
    · exact Finset.disjoint_left.mp (shifted_disjoint_exterior subset _) hmem h
  rw [joinSix,Finset.card_union_of_disjoint d,
    Finset.card_union_of_disjoint (restored_disjoint_exterior m hm),exactRestore]
  rw [exactDrop,Finset.card_map] at cuts
  omega

theorem join_three_card (m : ℕ) (hm : 9 ≤ m) {S : Finset Cell} (subset : S ⊆ board m)
    (rims : ∀ i < m, (i,0) ∈ S ∧ (m-1,i) ∈ S) :
    (joinThree m S).card+1 = S.card+(outsideLive m 3 (outsideThreeErased m)).card := by
  have drop : ({(3,3)} : Finset Cell) ⊆ S.map (shiftUp 3) := by
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    apply (shifted_membership S 3 (3,3)).mpr
    exact ⟨by decide,(rims 3 (by omega)).1⟩
  have cut := Finset.card_sdiff_add_card_eq_card drop
  have d : Disjoint (S.map (shiftUp 3) \ {(3,3)}) (outsideLive m 3 (outsideThreeErased m)) := by
    apply Finset.disjoint_left.mpr
    intro p hp he
    exact Finset.disjoint_left.mp (shifted_disjoint_exterior subset _) (Finset.mem_sdiff.mp hp).1 he
  rw [joinThree,Finset.card_union_of_disjoint d]
  simp only [Finset.card_singleton,Finset.card_map] at cut
  omega

theorem grow_from_six_patches (m : ℕ) (hm : 11 ≤ m) (odd : m%2=1) (old : joinedInvariant m)
    (prev : (lattice.induce (patchBefore m 6 : Set Cell)).IsTree)
    (next : (lattice.induce (patchAfterSix m : Set Cell)).IsTree)
    (quantity : (outsideLive m 6 (outsideSixErased m)).card = 8*m+29) :
    joinedInvariant (m+6) := by
  obtain ⟨S,subset,tree,size,rims,_,hpattern⟩ := old
  have pat := hpattern hm
  refine ⟨joinSix m S,join_six_subset hm subset,six_join_tree m hm S subset tree rims pat prev next,?_,
    join_six_rims m hm S,join_six_skip m hm S,fun _ => join_six_window m hm S⟩
  have equal := join_six_card m hm subset rims pat
  have boundStep := GridForest.odd_step_target m (by omega) odd
  nlinarith only [size,equal,boundStep,quantity]

theorem even_from_three_patches (m : ℕ) (hm : 9 ≤ m) (residue : m%6=3 ∨ m%6=5)
    (old : joinedInvariant m) (prev : (lattice.induce (patchBefore m 3 : Set Cell)).IsTree)
    (next : (lattice.induce (patchAfterThree m : Set Cell)).IsTree)
    (quantity : (outsideLive m 3 (outsideThreeErased m)).card = 4*m+8) :
    GridForest.TreeAt (m+3) := by
  obtain ⟨S,subset,tree,size,rims,missing,_⟩ := old
  have newTree := three_join_tree m hm S subset tree rims missing prev next
  obtain ⟨T,ht,hcard⟩ := lattice_to_grid (join_three_subset subset) newTree
  refine ⟨T,ht,?_⟩
  have equal := join_three_card m hm subset rims
  have boundStep := GridForest.even_join_target m hm residue
  nlinarith only [size,equal,boundStep,quantity,hcard]

end GridConstruct

end

section

open Finset
open scoped BigOperators

namespace GridConstruct

private def outsideBoard (m w : ℕ) : Finset Cell :=
  (board (m+w)).filter fun p => m ≤ p.1 ∨ p.2 < w

private def outsideErased (m w : ℕ) (erased : Cell → Prop) [DecidablePred erased] : Finset Cell :=
  (outsideBoard m w).filter erased

private theorem outside_count (m w : ℕ) (P : Cell → Prop) [DecidablePred P] :
    (outsideLive m w P).card + (outsideErased m w P).card + m*m = (m+w)^2 := by
  have eq : outsideBoard m w = board (m+w) \ (board m).map (shiftUp w) := by
    ext p
    simp only [outsideBoard,Finset.mem_filter,mem_board,Finset.mem_sdiff,shifted_membership]
    omega
  have inc : (board m).map (shiftUp w) ⊆ board (m+w) := by
    intro p hp
    have hi := old_inside m w (board m) (fun _ h => h) p hp
    exact mem_board.mpr ⟨by omega,hi.2.2⟩
  have area := Finset.card_sdiff_add_card_eq_card inc
  rw [← eq,Finset.card_map] at area
  simp only [board,Finset.card_product,Finset.card_range] at area
  have live : outsideLive m w P = (outsideBoard m w).filter fun p => ¬ P p := by
    ext p
    simp [outsideLive,outsideBoard,and_assoc]
  have split := Finset.card_filter_add_card_filter_not (s := outsideBoard m w) P
  rw [← live] at split
  change (outsideErased m w P).card + (outsideLive m w P).card = _ at split
  rw [pow_two]
  omega

private def strideTwo (offset : ℕ) : ℕ ↪ ℕ where
  toFun i := 2*i+offset
  inj' := by
    intro a b eq
    change 2*a+offset=2*b+offset at eq
    omega

private theorem mem_stride (x offset count : ℕ) :
    x ∈ (Finset.range count).map (strideTwo offset) ↔
      offset ≤ x ∧ x < offset+2*count ∧ x%2=offset%2 := by
  rw [Finset.mem_map]
  change (∃ i ∈ Finset.range count, 2*i+offset=x) ↔ _
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h
    exact ⟨(x-offset)/2,by omega,by omega⟩

private theorem card_rows (S : Finset Cell) (limit : ℕ) (row : ℕ → Finset ℕ)
    (within : ∀ p ∈ S, p.2 < limit)
    (entry : ∀ x y, y < limit → ((x,y) ∈ S ↔ x ∈ row y)) :
    S.card = ∑ y ∈ Finset.range limit, (row y).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range limit)
    (fun _ hp => Finset.mem_range.mpr (within _ hp))]
  apply Finset.sum_congr rfl
  intro y hy
  have h := Finset.mem_range.mp hy
  apply Finset.card_nbij' Prod.fst (fun x => (x,y))
  · rintro ⟨x,j⟩ hp
    simp only [Finset.mem_coe,Finset.mem_filter] at hp
    have same : j=y := hp.2
    subst j
    exact (entry x y h).mp hp.1
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(entry x y h).mpr hx,rfl⟩
  · rintro ⟨x,j⟩ hp
    simp only [Finset.mem_coe,Finset.mem_filter] at hp
    exact Prod.ext rfl hp.2.symm
  · intro _ _
    rfl

private def erasuresThreeRow (m y : ℕ) : Finset ℕ :=
  if y=0 then {1}
  else if y=1 then (Finset.range ((m+1)/2)).map (strideTwo 2)
  else if y=2 then insert 1 ((Finset.range ((m-3)/2)).map (strideTwo 5))
  else if y=3 then {m+1}
  else {m+y%2}

private theorem erasuresThree_entry (m x y : ℕ) (hm : 9 ≤ m) (odd : m%2=1) (hy : y < m+3) :
    (x,y) ∈ outsideErased m 3 (outsideThreeErased m) ↔ x ∈ erasuresThreeRow m y := by
  unfold outsideErased outsideBoard erasuresThreeRow
  simp only [Finset.mem_filter,mem_board,Prod.fst,Prod.snd,hy,and_true,
    outsideThreeErased]
  split_ifs <;> simp only [Finset.mem_singleton,Finset.mem_insert,mem_stride,
    Nat.reduceMod,Nat.reduceEqDiff] <;> omega

theorem exterior_three_size (m : ℕ) (hm : 9 ≤ m) (odd : m%2=1) :
    (outsideLive m 3 (outsideThreeErased m)).card=4*m+8 := by
  have total := outside_count m 3 (outsideThreeErased m)
  have erased :
      (outsideErased m 3 (outsideThreeErased m)).card=2*m+1 := by
    rw [card_rows _ (m+3) (erasuresThreeRow m)]
    · rw [show m+3=4+(m-1) by omega, Finset.sum_range_add]
      have later : (∑ i ∈ Finset.range (m-1), (erasuresThreeRow m (4+i)).card) = m-1 := by
        have each (i : ℕ) : (erasuresThreeRow m (4+i)).card=1 := by
          unfold erasuresThreeRow
          split_ifs <;> first | omega | exact Finset.card_singleton _
        simp only [each,Finset.sum_const, Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_one]
      rw [later]
      have fresh : 1 ∉ (Finset.range ((m-3)/2)).map (strideTwo 5) := by
        rw [mem_stride]
        omega
      simp [Finset.sum_range_succ,erasuresThreeRow,Finset.card_insert_of_notMem fresh]
      omega
    · intro p hp
      exact (mem_board.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    · intro x y hy
      exact erasuresThree_entry m x y hm odd hy
  nlinarith only [total,erased]

private def lowOdd (m : ℕ) := (Finset.range (m/2)).map (strideTwo 1)
private def lowEven (m : ℕ) := (Finset.range (m/2)).map (strideTwo 2)
private def rightThree (m : ℕ) : Finset ℕ := {m,m+2,m+4}
private def rightInner (m : ℕ) : Finset ℕ := {m+1,m+3}
private def rightOuter (m : ℕ) : Finset ℕ := {m,m+4}

private def erasuresSixRow (m y : ℕ) : Finset ℕ :=
  if y=0 then ∅
  else if y=1 then lowOdd m ∪ rightThree m
  else if y=2 ∨ y=4 then lowEven m ∪ rightInner m
  else if y=3 then {0,m+4}
  else if y=5 then (lowOdd m).erase 3 ∪ rightOuter m
  else if y=m+5 then ∅
  else if y=m+4 then rightThree m
  else if (m+5-y)%2=0 then rightInner m else rightOuter m

set_option maxHeartbeats 1500000 in
private theorem erasuresSix_entry (m x y : ℕ) (hm : 11 ≤ m) (odd : m%2=1) (hy : y < m+6) :
    (x,y) ∈ outsideErased m 6 (outsideSixErased m) ↔ x ∈ erasuresSixRow m y := by
  unfold outsideErased outsideBoard erasuresSixRow
  simp only [Finset.mem_filter,mem_board,Prod.fst,Prod.snd,hy,and_true,outsideSixErased]
  split_ifs <;> simp only [lowOdd,lowEven,rightThree,rightInner,rightOuter,Finset.mem_union,
    Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,mem_stride,
    Nat.reduceMod,Nat.reduceEqDiff, true_and, false_and, true_or, false_or,
    or_true,or_false,not_true_eq_false,not_false_eq_true] <;>
    constructor <;> intro h <;> first | contradiction | omega

private theorem rightThree_card (m : ℕ) : (rightThree m).card=3 := by
  have first : m ∉ ({m+2,m+4} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have second : m+2 ∉ ({m+4} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [rightThree,Finset.card_insert_of_notMem first,Finset.card_insert_of_notMem second,
    Finset.card_singleton]

private theorem rightInner_card (m : ℕ) : (rightInner m).card=2 := by
  have first : m+1 ∉ ({m+3} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [rightInner,Finset.card_insert_of_notMem first,Finset.card_singleton]

private theorem rightOuter_card (m : ℕ) : (rightOuter m).card=2 := by
  have first : m ∉ ({m+4} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [rightOuter,Finset.card_insert_of_notMem first,Finset.card_singleton]

private theorem erased_low_disjoint (m : ℕ) (odd : m%2=1) :
    Disjoint (lowOdd m) (rightThree m) ∧
    Disjoint (lowEven m) (rightInner m) ∧
    Disjoint ((lowOdd m).erase 3) (rightOuter m) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x h1 h2
    simp only [lowOdd,mem_stride] at h1
    simp only [rightThree,Finset.mem_insert,Finset.mem_singleton] at h2
    omega
  constructor
  · apply Finset.disjoint_left.mpr
    intro x h1 h2
    simp only [lowEven,mem_stride] at h1
    simp only [rightInner,Finset.mem_insert,Finset.mem_singleton] at h2
    omega
  · apply Finset.disjoint_left.mpr
    intro x h1 h2
    simp only [Finset.mem_erase,lowOdd,mem_stride] at h1
    simp only [rightOuter,Finset.mem_insert,Finset.mem_singleton] at h2
    omega

private theorem erasuresSix_low (m : ℕ) (hm : 11 ≤ m) (odd : m%2=1) :
    (∑ y ∈ Finset.range 6, (erasuresSixRow m y).card)=2*m+8 := by
  obtain ⟨oddRight,evenRight,upperRight⟩ := erased_low_disjoint m odd
  have oldThree : 3 ∈ lowOdd m := by
    simp only [lowOdd,mem_stride]
    refine ⟨by decide,by omega,by decide⟩
  have corner : ({0,m+4} : Finset ℕ).card=2 := by
    have first : 0 ∉ ({m+4} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [Finset.card_insert_of_notMem first,Finset.card_singleton]
  have c1 : (lowOdd m ∪ rightThree m).card=m/2+3 := by
    rw [Finset.card_union_of_disjoint oddRight,rightThree_card]
    simp [lowOdd]
  have c2 : (lowEven m ∪ rightInner m).card=m/2+2 := by
    rw [Finset.card_union_of_disjoint evenRight,rightInner_card]
    simp [lowEven]
  have c5 : ((lowOdd m).erase 3 ∪ rightOuter m).card=m/2-1+2 := by
    rw [Finset.card_union_of_disjoint upperRight,rightOuter_card,Finset.card_erase_of_mem oldThree]
    simp [lowOdd]
  simp [Finset.sum_range_succ,erasuresSixRow,c1,c2,c5,corner]
  omega

set_option maxHeartbeats 800000 in
private theorem erasuresSix_high (m : ℕ) (hm : 11 ≤ m) :
    (∑ i ∈ Finset.range m, (erasuresSixRow m (6+i)).card)=2*m-1 := by
  let F (i : ℕ) := (erasuresSixRow m (6+i)).card
  change (∑ i ∈ Finset.range m, F i)=2*m-1
  have w : m=(m-2+1)+1 := by omega
  conv_lhs =>
    rw [w,Finset.sum_range_succ,Finset.sum_range_succ]
  have h0 : F (m-2+1)=0 := by
    have y : 6+(m-2+1)=m+5 := by omega
    change (erasuresSixRow m (6+(m-2+1))).card=0
    rw [y,erasuresSixRow]
    split_ifs <;> first | rfl | omega
  have h3 : F (m-2)=3 := by
    have y : 6+(m-2)=m+4 := by omega
    change (erasuresSixRow m (6+(m-2))).card=3
    have n0 : m+4 ≠ 0 := by omega
    have n1 : m+4 ≠ 1 := by omega
    have n24 : ¬ (m+4=2 ∨ m+4=4) := by omega
    have n3 : m+4 ≠ 3 := by omega
    have n5 : m+4 ≠ 5 := by omega
    have nTop : m+4 ≠ m+5 := by omega
    rw [y,erasuresSixRow,if_neg n0,if_neg n1,if_neg n24,if_neg n3,if_neg n5,if_neg nTop,if_pos rfl]
    exact rightThree_card m
  have h2 (i : ℕ) (hi : i < m-2) : F i=2 := by
    unfold F erasuresSixRow
    split_ifs <;> first | exact rightInner_card m | exact rightOuter_card m | (simp only [Finset.card_empty] <;> omega) | omega
  have hsum : (∑ i ∈ Finset.range (m-2), F i)=2*(m-2) := by
    rw [Finset.sum_congr rfl (fun i hi => h2 i (Finset.mem_range.mp hi))]
    simp [Nat.mul_comm]
  rw [hsum,h3,h0]
  omega

theorem exterior_six_size (m : ℕ) (hm : 11 ≤ m) (odd : m%2=1) :
    (outsideLive m 6 (outsideSixErased m)).card=8*m+29 := by
  have total := outside_count m 6 (outsideSixErased m)
  have erased : (outsideErased m 6 (outsideSixErased m)).card=4*m+7 := by
    rw [card_rows _ (m+6) (erasuresSixRow m)]
    · rw [Nat.add_comm m 6,Finset.sum_range_add,erasuresSix_low m hm odd,erasuresSix_high m hm]
      omega
    · intro p hp
      exact (mem_board.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    · intro x y hy
      exact erasuresSix_entry m x y hm odd hy
  nlinarith only [total,erased]

end GridConstruct

end

section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace GridConstruct

section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (project : V → W)

private abbrev Region (w : W) : Set V := {v | project v = w}

private def insideEquiv :
    (Σ w : W, (G.induce (Region project w)).Dart) ≃
      {d : G.Dart // project d.fst = project d.snd} where
  toFun d := ⟨⟨(d.2.fst.val,d.2.snd.val),d.2.adj⟩,d.2.fst.property.trans d.2.snd.property.symm⟩
  invFun d := ⟨project d.val.fst,⟨(⟨d.val.fst,rfl⟩,⟨d.val.snd,d.property.symm⟩),d.val.adj⟩⟩
  left_inv := by
    rintro ⟨w,⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,d⟩⟩
    subst w
    rfl
  right_inv := by rintro ⟨⟨⟨x,y⟩,d⟩,h⟩; rfl

/-- A tree obtained by replacing each vertex with an induced tree and each
    edge with exactly one edge between its two induced trees is a tree. -/
theorem isTree_of_tree_fibers
    (base : H.IsTree) (fiber : ∀ w : W, (G.induce (Region project w)).IsTree)
    (mapped : ∀ {v u}, G.Adj v u → project v ≠ project u → H.Adj (project v) (project u))
    (unique : ∀ e : H.Dart, ∃! d : G.Dart, project d.fst = e.fst ∧ project d.snd = e.snd) :
    G.IsTree := by
  classical
  let outer : {d : G.Dart // ¬ project d.fst = project d.snd} → H.Dart :=
    fun d => ⟨(project d.val.fst,project d.val.snd),mapped d.val.adj d.property⟩
  have cross (e : H.Dart) : ∃ d : {d : G.Dart // ¬ project d.fst = project d.snd}, outer d=e := by
    obtain ⟨d,h,_⟩ := unique e
    have ne : project d.fst ≠ project d.snd := by
      rw [h.1,h.2]
      exact e.adj.ne
    refine ⟨⟨d,ne⟩,?_⟩
    cases e
    cases d
    simp_all [outer]
  have outer_inj : Function.Injective outer := by
    intro d e he
    obtain ⟨x,hx,hxu⟩ := unique (outer d)
    have hd : d.val = x := hxu d.val ⟨rfl,rfl⟩
    have hs : project e.val.fst = (outer d).fst ∧ project e.val.snd = (outer d).snd := by
      rw [he]
      exact ⟨rfl,rfl⟩
    exact Subtype.ext (hd.trans (hxu e.val hs).symm)
  have localReach (u v : V) (h : project u = project v) : G.Reachable u v :=
    ((fiber (project v)).connected ⟨u,h⟩ ⟨v,rfl⟩).map
      (SimpleGraph.Embedding.induce (Region project (project v))).toHom
  have liftReach {s t : W} (walk : H.Walk s t) :
      ∀ u v, project u=s → project v=t → G.Reachable u v := by
    induction walk with
    | nil =>
      intro u v hu hv
      exact localReach u v (hu.trans hv.symm)
    | @cons s t z adj tail ih =>
      intro u v hu hv
      obtain ⟨d,hd,_⟩ := unique ⟨(s,t),adj⟩
      exact (localReach u d.fst (hu.trans hd.1.symm)).trans
        (d.adj.reachable.trans (ih d.snd v hd.2 hv))
  obtain ⟨w⟩ := base.connected.nonempty
  have : Nonempty V := (fiber w).connected.nonempty.map Subtype.val
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v =>
    liftReach (base.connected (project u) (project v)).some u v rfl rfl⟩,?_⟩
  have countVert : (∑ w : W, Fintype.card (Region project w)) = Fintype.card V := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv project)
    simp only [Fintype.card_sigma] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro w _
    congr 2
  have countInt :
      Fintype.card {d : G.Dart // project d.fst = project d.snd} =
        ∑ w : W, Fintype.card (G.induce (Region project w)).Dart := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (insideEquiv G project).symm
  have countExt :
      Fintype.card {d : G.Dart // ¬ project d.fst = project d.snd} = Fintype.card H.Dart :=
    Fintype.card_congr (Equiv.ofBijective outer ⟨outer_inj,cross⟩)
  have countDart := Fintype.card_congr (Equiv.sumCompl (fun d : G.Dart => project d.fst = project d.snd))
  rw [Fintype.card_sum,countInt,countExt] at countDart
  have piece (w : W) :
      Fintype.card (G.induce (Region project w)).Dart + 2 = 2*Fintype.card (Region project w) := by
    have h := (fiber w).card_edgeFinset
    rw [dart_card_eq_twice_card_edges]
    omega
  have pieces := Finset.sum_congr (s₁ := (Finset.univ : Finset W)) rfl (fun w _ => piece w)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,countVert] at pieces
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at pieces
  have he := H.dart_card_eq_twice_card_edges
  have ge := G.dart_card_eq_twice_card_edges
  have hb := base.card_edgeFinset
  simp only [Nat.card_eq_fintype_card,← edgeFinset_card]
  omega

end
end GridConstruct

end

section

open SimpleGraph

namespace GridConstruct

/-- Contract the inserted positions immediately after `cut` to `cut` itself. -/
def compressAxis (cut extra x : ℕ) : ℕ :=
  if x ≤ cut then x else if x ≤ cut+extra then cut else x-extra

def liftAxis (cut extra x : ℕ) : ℕ :=
  if cut < x then x+extra else x

theorem compress_lift (cut extra x : ℕ) :
    compressAxis cut extra (liftAxis cut extra x) = x := by
  unfold compressAxis liftAxis
  split_ifs <;> omega

theorem axis_after_cut (cut extra x : ℕ) :
    cut < compressAxis cut extra x ↔ cut+extra < x := by
  unfold compressAxis
  split_ifs <;> omega

theorem compress_axis_step (cut extra x : ℕ) :
    compressAxis cut extra (x+1) =
      compressAxis cut extra x + if cut ≤ x ∧ x < cut+extra then 0 else 1 := by
  unfold compressAxis
  split_ifs <;> omega

theorem compress_axis_fiber (cut extra x : ℕ) :
    compressAxis cut extra x = cut ↔ cut ≤ x ∧ x ≤ cut+extra := by
  unfold compressAxis
  split_ifs <;> omega

theorem lift_compress_axis (cut extra x : ℕ) (out : ¬ (cut < x ∧ x ≤ cut+extra)) :
    liftAxis cut extra (compressAxis cut extra x)=x := by
  unfold liftAxis compressAxis
  split_ifs <;> omega

def horizontalTrack (six : Bool) (y : ℕ) : ℕ :=
  if y=1 then 0 else if y=2 then 3
  else if six && y==4 then 3 else if six && y==5 then 6 else y

def verticalTrack (six : Bool) (j : ℕ) : ℕ :=
  if j=1 then 0
  else if six then if j=2 ∨ j=4 then 3 else if j=5 then 6 else j
  else if j=2 then 3 else j

def joinBase (six : Bool) : ℕ := if six then 11 else 9
def capCut (six : Bool) : ℕ := if six then 8 else 6

/-- Contract both periodic arms, leaving the fixed bottom-left window in place. -/
def projectJoin (six : Bool) (extra : ℕ) (p : Cell) : Cell :=
  let m := joinBase six+extra
  let xc := compressAxis 6 extra p.1
  let yc := capCut six
  if 6 < p.1 ∧ p.1 ≤ 6+extra then (6,horizontalTrack six p.2)
  else if m ≤ p.1+1 then
    if yc < p.2 ∧ p.2 ≤ yc+extra then
      (joinBase six-1 + verticalTrack six (p.1+1-m),yc)
    else
      (xc,compressAxis yc extra p.2)
  else (xc,p.2)

def liftJoin (six : Bool) (extra : ℕ) (p : Cell) : Cell :=
  (liftAxis 6 extra p.1,
    if joinBase six ≤ p.1+1 then liftAxis (capCut six) extra p.2 else p.2)

theorem project_lift_join (six : Bool) (extra : ℕ) (p : Cell) :
    projectJoin six extra (liftJoin six extra p) = p := by
  rcases p with ⟨x,y⟩
  have xb : 8 ≤ joinBase six := by cases six <;> decide
  have outX : ¬ (6 < liftAxis 6 extra x ∧ liftAxis 6 extra x ≤ 6+extra) := by
    unfold liftAxis
    split_ifs <;> omega
  have outY : ¬ (capCut six < liftAxis (capCut six) extra y ∧
      liftAxis (capCut six) extra y ≤ capCut six+extra) := by
    unfold liftAxis
    split_ifs <;> omega
  have side : joinBase six + extra ≤ liftAxis 6 extra x+1 ↔ joinBase six ≤ x+1 := by
    unfold liftAxis
    split_ifs <;> omega
  simp only [projectJoin,liftJoin,Prod.fst,Prod.snd,outX,if_false,compress_lift,side]
  split_ifs with h
  · simp [outY,compress_lift]
  · rfl

theorem right_side_compress (six : Bool) (extra x : ℕ) :
    joinBase six ≤ compressAxis 6 extra x+1 ↔ joinBase six+extra ≤ x+1 := by
  have h : 8 ≤ joinBase six := by cases six <;> decide
  unfold compressAxis
  split_ifs <;> omega

theorem lift_project_join (six : Bool) (extra : ℕ) (p : Cell)
    (outX : ¬ (6 < p.1 ∧ p.1 ≤ 6+extra))
    (outY : joinBase six+extra ≤ p.1+1 →
      ¬ (capCut six < p.2 ∧ p.2 ≤ capCut six+extra)) :
    liftJoin six extra (projectJoin six extra p)=p := by
  rcases p with ⟨x,y⟩
  change ¬ (6 < x ∧ x ≤ 6+extra) at outX
  by_cases side : joinBase six+extra ≤ x+1
  · have yout := outY side
    change ¬ (capCut six < y ∧ y ≤ capCut six+extra) at yout
    have xside := (right_side_compress six extra x).mpr side
    simp [projectJoin,liftJoin,outX,side,yout,xside,lift_compress_axis _ _ _ outX,
      lift_compress_axis _ _ _ yout]
  · have xside : ¬ joinBase six ≤ compressAxis 6 extra x+1 :=
      fun hx => side ((right_side_compress six extra x).mp hx)
    simp [projectJoin,liftJoin,outX,side,xside,lift_compress_axis _ _ _ outX]

private def railParent (y : ℕ) (p : Cell) : Cell :=
  if p.2=y then (p.1-1,y) else (p.1,y)

private def railHeight (y : ℕ) (p : Cell) : ℕ :=
  2*p.1 + if p.2=y then 0 else 1

/-- A full interval of track vertices and arbitrary leaves attached singly
    to their own track vertex induce a tree. This is the long fiber of a join. -/
theorem tree_of_horizontal_rail (S : Finset Cell) (left right y : ℕ)
    (nonempty : left ≤ right)
    (span : ∀ p ∈ S, left ≤ p.1 ∧ p.1 ≤ right)
    (rail : ∀ x, left ≤ x → x ≤ right → (x,y) ∈ S)
    (leaves : ∀ p ∈ S, p.2 ≠ y → lattice.Adj p (p.1,y) ∧
      ∀ q ∈ S, lattice.Adj p q → q=(p.1,y)) :
    (lattice.induce (↑S : Set Cell)).IsTree := by
  classical
  let root : (S : Set Cell) := ⟨(left,y),rail left (Nat.le_refl left) nonempty⟩
  have step (p : (S : Set Cell)) (hp : p.val ≠ (left,y)) :
      railParent y p.val ∈ S ∧ lattice.Adj p.val (railParent y p.val) ∧
      railHeight y (railParent y p.val) < railHeight y p.val := by
    have ran := span p.val p.property
    by_cases on : p.val.2=y
    · have notfirst : p.val.1 ≠ left := fun h => hp (Prod.ext h on)
      have hprev : p.val.1-1+1=p.val.1 := by omega
      rw [railParent,if_pos on]
      refine ⟨rail _ (by omega) (by omega),?_,?_⟩
      · exact Or.inl ⟨on,Or.inr hprev⟩
      · simp [railHeight,on]
        omega
    · rw [railParent,if_neg on]
      refine ⟨rail _ ran.1 ran.2,(leaves p.val p.property on).1,?_⟩
      simp [railHeight,on]
  let parent : ↥(S : Set Cell) → ↥(S : Set Cell) :=
    fun p => if h : p.val=(left,y) then root else ⟨railParent y p.val,(step p h).1⟩
  apply isTree_of_parent _ root parent (fun p => railHeight y p.val)
  · intro p hp
    have hv : p.val ≠ (left,y) := fun h => hp (Subtype.ext h)
    simpa [parent,hv] using (step p hv).2
  · intro p q hadj
    have h : lattice.Adj p.val q.val := hadj
    have fromLeaf (a b : (S : Set Cell)) (off : a.val.2 ≠ y)
        (edge : lattice.Adj a.val b.val) : a ≠ root ∧ parent a=b := by
      have hn : a.val ≠ (left,y) := fun e => off (congrArg Prod.snd e)
      refine ⟨fun e => hn (congrArg Subtype.val e),Subtype.ext ?_⟩
      have endEq := (leaves a.val a.property off).2 b.val b.property edge
      simpa [parent,hn,railParent,off] using endEq.symm
    by_cases pOn : p.val.2=y
    · by_cases qOn : q.val.2=y
      · have pm := span p.val p.property
        have qm := span q.val q.property
        have direction : p.val.1+1=q.val.1 ∨ q.val.1+1=p.val.1 := by
          change (p.val.2=q.val.2 ∧ (p.val.1+1=q.val.1 ∨ q.val.1+1=p.val.1)) ∨
            (p.val.1=q.val.1 ∧ (p.val.2+1=q.val.2 ∨ q.val.2+1=p.val.2)) at h
          simpa [pOn,qOn] using h
        have toPrev (a b : (S : Set Cell)) (onA : a.val.2=y) (onB : b.val.2=y)
            (level : b.val.1+1=a.val.1) (lvl : left ≤ b.val.1) :
            a ≠ root ∧ parent a=b := by
          have hn : a.val ≠ (left,y) := by
            intro e
            have el : a.val.1=left := congrArg Prod.fst e
            omega
          refine ⟨fun e => hn (congrArg Subtype.val e),Subtype.ext ?_⟩
          have e : (a.val.1-1,y)=b.val := Prod.ext (by omega) onB.symm
          simpa [parent,hn,railParent,onA] using e
        rcases direction with d|d
        · exact Or.inr (toPrev q p qOn pOn d pm.1)
        · exact Or.inl (toPrev p q pOn qOn d qm.1)
      · exact Or.inr (fromLeaf q p qOn h.symm)
    · exact Or.inl (fromLeaf p q pOn h)

def patchFiber (S : Finset Cell) (project : Cell → Cell) (q : Cell) : Finset Cell :=
  S.filter fun p => project p=q

/-- Use a coordinate contraction directly on the finite patches. -/
theorem tree_of_patch_projection (S T : Finset Cell) (project : Cell → Cell)
    (base : (lattice.induce (T : Set Cell)).IsTree)
    (onto : ∀ p ∈ S, project p ∈ T)
    (fiber : ∀ q ∈ T, (lattice.induce (patchFiber S project q : Set Cell)).IsTree)
    (edge_map : ∀ p ∈ S, ∀ q ∈ S, lattice.Adj p q →
      project p ≠ project q → lattice.Adj (project p) (project q))
    (unique_edge : ∀ r ∈ T, ∀ t ∈ T, lattice.Adj r t →
      ∃! pq : Cell × Cell, pq.1 ∈ S ∧ pq.2 ∈ S ∧ lattice.Adj pq.1 pq.2 ∧
        project pq.1=r ∧ project pq.2=t) :
    (lattice.induce (S : Set Cell)).IsTree := by
  classical
  let G := lattice.induce (S : Set Cell)
  let H := lattice.induce (T : Set Cell)
  let f (p : (S : Set Cell)) : (T : Set Cell) := ⟨project p.val,onto p.val p.property⟩
  apply isTree_of_tree_fibers G H f base
  · intro q
    let inds : Set (S : Set Cell) := {p | f p=q}
    let C := patchFiber S project q.val
    let e : inds ≃ (C : Set Cell) := {
      toFun := fun p => ⟨p.val.val,Finset.mem_filter.mpr ⟨p.val.property,
        congrArg Subtype.val p.property⟩⟩
      invFun := fun p => ⟨⟨p.val,(Finset.mem_filter.mp p.property).1⟩,
        Subtype.ext (Finset.mem_filter.mp p.property).2⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
    let asCells : (G.induce inds) ≃g (lattice.induce (C : Set Cell)) :=
      {toEquiv:=e,map_rel_iff':=Iff.rfl}
    exact asCells.isTree_iff.mpr (fiber q.val q.property)
  · intro p q hadj ne
    exact edge_map p.val p.property q.val q.property hadj (fun h => ne (Subtype.ext h))
  · intro d
    obtain ⟨⟨p,q⟩,⟨hp,hq,hadj,hpMap,hqMap⟩,hu⟩ :=
      unique_edge d.fst.val d.fst.property d.snd.val d.snd.property d.adj
    let witness : G.Dart := ⟨(⟨p,hp⟩,⟨q,hq⟩),hadj⟩
    refine ⟨witness,⟨Subtype.ext hpMap,Subtype.ext hqMap⟩,?_⟩
    intro u ge
    have eq := hu (u.fst.val,u.snd.val)
      ⟨u.fst.property,u.snd.property,u.adj,congrArg Subtype.val ge.1,congrArg Subtype.val ge.2⟩
    exact Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg Prod.fst eq))
      (Subtype.ext (congrArg Prod.snd eq)))

private def transposeCell : Cell ↪ Cell where
  toFun p := (p.2,p.1)
  inj' := by intro p q e; exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

private theorem transpose_adj (p q : Cell) :
    lattice.Adj (transposeCell p) (transposeCell q) ↔ lattice.Adj p q := by
  change (_ ∨ _) ↔ (_ ∨ _)
  exact or_comm

theorem tree_of_vertical_rail (S : Finset Cell) (bottom top x : ℕ)
    (nonempty : bottom ≤ top)
    (span : ∀ p ∈ S, bottom ≤ p.2 ∧ p.2 ≤ top)
    (rail : ∀ y, bottom ≤ y → y ≤ top → (x,y) ∈ S)
    (leaves : ∀ p ∈ S, p.1 ≠ x → lattice.Adj p (x,p.2) ∧
      ∀ q ∈ S, lattice.Adj p q → q=(x,p.2)) :
    (lattice.induce (S : Set Cell)).IsTree := by
  let T := S.map transposeCell
  let e : (S : Set Cell) ≃ (T : Set Cell) := Equiv.ofBijective
    (fun p => ⟨transposeCell p.val,Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩)
    ⟨fun p q eq => Subtype.ext (transposeCell.injective (congrArg Subtype.val eq)),
     by
      intro p
      obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp p.property
      exact ⟨⟨q,hq⟩,Subtype.ext eq⟩⟩
  let iso : (lattice.induce (S : Set Cell)) ≃g (lattice.induce (T : Set Cell)) :=
    {toEquiv:=e,map_rel_iff':=fun {p q} => transpose_adj p.val q.val}
  apply iso.isTree_iff.mpr
  apply tree_of_horizontal_rail T bottom top x nonempty
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact span q hq
  · intro y hb ht
    exact Finset.mem_map.mpr ⟨(x,y),rail y hb ht,rfl⟩
  · intro p hp poff
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hp
    have ls := leaves v hv poff
    refine ⟨(transpose_adj v (x,v.2)).mpr ls.1,?_⟩
    intro q hq adj
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hq
    have eq := ls.2 w hw ((transpose_adj v w).mp adj)
    exact congrArg transposeCell eq

end GridConstruct

end

section

namespace GridConstruct

open SimpleGraph

private def joinBefore3 : Seed := ⟨12, 20906608258158501157596000597954900810268671, 442704475244129922343871074989998146389553095386933475224815663079236406970678991511932371145871250485411927341957256570982931701469756633346053934189050295301642840154241560254416090043624103940290035048037004528729800316632775515013467655063786062280349297057625635898831160972121179504179367270118628161471316839269016864931780825908104679785768917351878317754894575163169523485753827771701704918396650411522360296341504, 3541635801953039378750968599919985171033161305538152609143123382014978571331228907411974532445694762743133225611784682893594699228361991382526087402803553138998474317098986116062278882535251083229643212152205776686555030165472344676819312934807458471444444098077150749952424202906006559180247042337418937340677758919840507101466543643552982094660022142945779657953116650896500090890997213925559165609689253726486803699990528, 36⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem joinBefore3_tree : (lattice.induce (↑(patchBefore 9 3) : Set Cell)).IsTree := by
  have geometry : (patchBefore 9 3) = seedLive joinBefore3 := by decide
  rw [geometry]
  exact checkedSeedTree joinBefore3 (by decide)

private def joinAfter3 : Seed := ⟨12, 6964558289662874619646741977788816404332546, 831863667706741856686202528987856806915777620168368932295910311475394092371561698547914280596153798333593425918291189723925606955910819782252154857415140157026541395149378188935153353648378675382627759297794528256871558590076978012943201806492347551121451437816166406190598483611821176292332847695436742563718146289528874479331723997418949645808163180827118697099778661817145736176897221220598543573540548885402497002077198575730688, 3891934639370542299511751661695724402807448563677964830038939181682412310482236838644090908045083411462565148771367184915478541861591930204020476213826464381729511477042853745428082315257983896522849613939891390588918301785998543377977928440570305146211253692441884202011369630176007368611263474461725160920389595024335461760570834990607559605680062891870336377272126426445403071101346303652240673604218842778306907429167274396745728, 0⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem joinAfter3_tree : (lattice.induce (↑(patchAfterThree 9) : Set Cell)).IsTree := by
  have geometry : (patchAfterThree 9) = seedLive joinAfter3 := by decide
  rw [geometry]
  exact checkedSeedTree joinAfter3 (by decide)

private def joinBefore6 : Seed := ⟨17, 986875737964668362221711823740562118449587519645068032644479636529618185664434536447999, 16055275716704701912323509979208912123432003194888251489754659879331362303791386660925203051177887730574982919540630935744793791349871921252448595072332353199341340722693427457272689970967594886052286287248589969064885166807161384244122576483158773521886848201010163237166479362511354943323367900378578184834553999363355435832619950821199682206594287052076891995735559753808834296722213414059251437518905410244580603108835473683967765315263347182264075103411756829468403976795080431252097952465147904843304731962551913743861399009307838873258768292205230448182202647854317483357906969990184052508289019253615955394554566923752854937579564535307280024061797929502444780027082886823868257177796633684893764582188040650806584711013069461266051041182863221056142548700377687107933709947505725537534997601018744721143712401533636196877473183473938370396160, 212732403246337300338286507224518085635474042332269330227750445913241584228649328499047826801730800389873696631745606833429322628609941069087028062401481092156034751937773500810671734086532729476304091232269409806437256200619543729459635945069179844550863764935217138623594650903623912888527053084131166996879800836140091234696674549977726075863413982940651548331596153240281738696041131581978675778782118716549179000387034311954252350083523930815918340923039710558143922538154251139931151476151291878966534944516049303449206104644303163114126279966078669610428669697652430453603459031997218895659846360996506704362459456564909532077402762641859817754751692124398375637587801062657370557363560753266700225114727342902061976674159556866871217735063759397246254466939284759306910580813741477090244664164974748491161501304399243522859498789397045077606400, 102⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem joinBefore6_tree : (lattice.induce (↑(patchBefore 11 6) : Set Cell)).IsTree := by
  have geometry : (patchBefore 11 6) = seedLive joinBefore6 := by decide
  rw [geometry]
  exact checkedSeedTree joinBefore6 (by decide)

private def joinAfter6 : Seed := ⟨17, 7765636248781512550421262017912032844465994380871585308595876908147934218219892768768, 29646612703290199267439961197518563919760876299258234786361289203661046976965251392119634412994892926302986469229768518901716178957518929383450161870989015323344677925431472099161137023314501774618922537441687561535908779056267356359987486293105918905635076451645090142916950485473067555535232756816618433626806062935608219439237353281238690659061768513605930679356625295975001643111462811259180252877650928254594433686603890668441362717553842380261965502831222245982032814631273241827101921264104082570627046477337624771356938312975011838296505663590578296768998975135860973478468171459561041687764421364083959171910716590445501703478083881828570460599429461591016586276785551346388421971576080982859254573827666338346248155467209538624149845634286924674316856523163904954664104718477439552897452633992795339813347914121625448446107685748525750462535088569491442893824, 251077461308468821879706022247432322127107441669542518661893367358597149624076097904677678849353725246256920821534264250936913492289312038692096551249726033655067859656446071066992814343687415274697661036988413015675316249962507324031850847153558792655094879654462295417815093988618968278671397169836934514901299002454118698036620796317033075380483589555689016684298350997259210033885741709965810515668730910066072072529152424875952783087345096798432415957186900343941901781091339634779657987669504406908349726317519976618634488303058500755521839005391388719819365482060905877024258576692352355238458248916700682145036340025345681888925252710275033826923337304502675265422721492580222035313656071743207864837959839513046329261189367167278995307772499533824483597133918850266801623410795920395058242885943616616507049087679805676188308196149657038207859859810783996149760, 0⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem joinAfter6_tree : (lattice.induce (↑(patchAfterSix 11) : Set Cell)).IsTree := by
  have geometry : (patchAfterSix 11) = seedLive joinAfter6 := by decide
  rw [geometry]
  exact checkedSeedTree joinAfter6 (by decide)

private def cornerPatch : Seed := ⟨6, 68527016576, 13279972187307385679594317762314564351874267380687676708302240910893002962155602944, 39839923811295663827791296003308220495899773838049269574959969040223815801471238144, 0⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem cornerPatch_tree : (lattice.induce (↑(oldCornerLive) : Set Cell)).IsTree := by
  have geometry : (oldCornerLive) = seedLive cornerPatch := by decide
  rw [geometry]
  exact checkedSeedTree cornerPatch (by decide)

end GridConstruct

end

section

open Finset SimpleGraph

namespace GridConstruct

private def elbow (m start : ℕ) : Finset Cell :=
  (board m).filter fun p => start ≤ p.1 ∧ (p.2=0 ∨ p.1+1=m)

private theorem mem_elbow {m start : ℕ} {p : Cell} :
    p ∈ elbow m start ↔ p.1 < m ∧ p.2 < m ∧ start ≤ p.1 ∧ (p.2=0 ∨ p.1+1=m) := by
  simp only [elbow,Finset.mem_filter,mem_board,and_assoc]

private def elbowParent (p : Cell) : Cell :=
  if p.2=0 then (p.1-1,0) else (p.1,p.2-1)

private theorem elbow_tree (m start : ℕ) (within : start < m) :
    (lattice.induce (elbow m start : Set Cell)).IsTree := by
  classical
  let E := elbow m start
  have rootIn : (start,0) ∈ E := mem_elbow.mpr ⟨within,by omega,by omega,Or.inl rfl⟩
  let root : (E : Set Cell) := ⟨(start,0),rootIn⟩
  let height (p : Cell) : ℕ := p.1+p.2
  have step (p : (E : Set Cell)) (hne : p.val ≠ (start,0)) :
      elbowParent p.val ∈ E ∧ lattice.Adj p.val (elbowParent p.val) ∧
        height (elbowParent p.val) < height p.val := by
    obtain ⟨hx,hy,startX,line⟩ := mem_elbow.mp p.property
    by_cases hy0 : p.val.2=0
    · have gt : start < p.val.1 := by
        have neq : p.val.1 ≠ start := fun eq => hne (Prod.ext eq hy0)
        omega
      simp only [elbowParent,hy0,if_true]
      refine ⟨mem_elbow.mpr ⟨by omega,by omega,by omega,Or.inl rfl⟩,?_,?_⟩
      · exact Or.inl ⟨hy0,Or.inr (by omega)⟩
      · simp [height,hy0]
        omega
    · have right : p.val.1+1=m := line.resolve_left hy0
      simp only [elbowParent,if_neg hy0]
      refine ⟨mem_elbow.mpr ⟨hx,by omega,startX,Or.inr right⟩,?_,?_⟩
      · exact Or.inr ⟨rfl,Or.inr (by omega)⟩
      · simp [height]
        omega
  let parent : ↥(E : Set Cell) → ↥(E : Set Cell) :=
    fun p => if h : p.val=(start,0) then root else ⟨elbowParent p.val,(step p h).1⟩
  apply isTree_of_parent _ root parent (fun p => height p.val)
  · intro p hp
    have h : p.val ≠ (start,0) := fun eq => hp (Subtype.ext eq)
    simpa [parent,h] using (step p h).2
  · intro p q adj
    have ep := mem_elbow.mp p.property
    have eq := mem_elbow.mp q.property
    have oriented (a b : (E : Set Cell)) (ab : elbowParent a.val=b.val)
        (aNe : a.val ≠ (start,0)) : a ≠ root ∧ parent a=b := by
      exact ⟨fun e => aNe (congrArg Subtype.val e),
        Subtype.ext (by simpa [parent,aNe] using ab)⟩
    change (p.val.2=q.val.2 ∧ (p.val.1+1=q.val.1 ∨ q.val.1+1=p.val.1)) ∨
      (p.val.1=q.val.1 ∧ (p.val.2+1=q.val.2 ∨ q.val.2+1=p.val.2)) at adj
    rcases adj with ⟨y,d|d⟩|⟨x,d|d⟩
    · have y0 : q.val.2=0 := by omega
      apply Or.inr
      apply oriented
      · rw [elbowParent,if_pos y0]
        exact Prod.ext (by omega) (by omega)
      · intro he; have hx := congrArg Prod.fst he; change q.val.1=start at hx; omega
    · have y0 : p.val.2=0 := by omega
      apply Or.inl
      apply oriented
      · rw [elbowParent,if_pos y0]
        exact Prod.ext (by omega) (by omega)
      · intro he; have hx := congrArg Prod.fst he; change p.val.1=start at hx; omega
    · apply Or.inr
      apply oriented
      · rw [elbowParent,if_neg (by omega : q.val.2 ≠ 0)]
        exact Prod.ext x.symm (by omega)
      · intro he; have hy := congrArg Prod.snd he; change q.val.2=0 at hy; omega
    · apply Or.inl
      apply oriented
      · rw [elbowParent,if_neg (by omega : p.val.2 ≠ 0)]
        exact Prod.ext x (by omega)
      · intro he; have hy := congrArg Prod.snd he; change p.val.2=0 at hy; omega

theorem before_three_tree (m : ℕ) (hm : 9 ≤ m) :
    (lattice.induce (patchBefore m 3 : Set Cell)).IsTree := by
  have e : oldPatch m 3 = elbow m 0 := by
    ext p
    simp [oldPatch,mem_elbow,and_assoc]
  rw [patchBefore,e]
  exact shiftUp_tree 3 (elbow_tree m 0 (by omega))

private theorem corner_bounds (p : Cell) (h : p ∈ oldCornerLive) :
    p.1 ≤ 5 ∧ p.2 ≤ 4 := by
  rcases p with ⟨x,y⟩
  simp only [oldCornerLive,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  omega

private theorem corner_last (p : Cell) (h : p ∈ oldCornerLive) (hx : 5 ≤ p.1) :
    p=(5,0) := by
  rcases p with ⟨x,y⟩
  simp only [oldCornerLive,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h ⊢
  omega

private theorem corner_bottom (x : ℕ) (hx : x ≤ 5) : (x,0) ∈ oldCornerLive := by
  interval_cases x <;> decide

private theorem old_six_split (m : ℕ) (hm : 11 ≤ m) :
    oldPatch m 6 = oldCornerLive ∪ elbow m 5 := by
  ext p
  rcases p with ⟨x,y⟩
  simp only [oldPatch,Finset.mem_filter,mem_board,Finset.mem_union,mem_elbow,
    Prod.fst,Prod.snd,true_and]
  constructor
  · rintro ⟨⟨hx,hy⟩,r|r|r⟩
    · by_cases lx : 5 ≤ x
      · exact Or.inr ⟨hx,hy,lx,Or.inl r⟩
      · subst y
        exact Or.inl (corner_bottom x (by omega))
    · exact Or.inr ⟨hx,hy,by omega,Or.inr r⟩
    · exact Or.inl r
  · rintro (hc|⟨hx,hy,_,hb⟩)
    · have b := corner_bounds (x,y) hc
      exact ⟨⟨by omega,by omega⟩,Or.inr (Or.inr hc)⟩
    · exact ⟨⟨hx,hy⟩,hb.imp id Or.inl⟩

private theorem corner_elbow_cross (m : ℕ) (hm : 11 ≤ m) {p q : Cell}
    (hp : p ∈ elbow m 5) (off : p ∉ oldCornerLive) (hq : q ∈ oldCornerLive)
    (adj : lattice.Adj p q) : q=(5,0) := by
  obtain ⟨_,_,span,line⟩ := mem_elbow.mp hp
  have px : 5 < p.1 := by
    by_contra! b
    have xx : p.1=5 := by omega
    have yy : p.2=0 := by omega
    have pos : p=(5,0) := Prod.ext xx yy
    exact off (pos.symm ▸ corner_bottom 5 (by decide))
  have bound := corner_bounds q hq
  change (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
    (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) at adj
  exact corner_last q hq (by omega)

private theorem singleton_tree (p : Cell) : (lattice.induce (({p} : Finset Cell) : Set Cell)).IsTree := by
  have : Nonempty (({p} : Finset Cell) : Set Cell) := ⟨⟨p,by simp⟩⟩
  have : Subsingleton (({p} : Finset Cell) : Set Cell) := by
    constructor
    intro a b
    apply Subtype.ext
    have ha : a.val=p := Finset.mem_singleton.mp a.property
    have hb : b.val=p := Finset.mem_singleton.mp b.property
    exact ha.trans hb.symm
  exact IsTree.of_subsingleton

theorem before_six_tree (m : ℕ) (hm : 11 ≤ m) :
    (lattice.induce (patchBefore m 6 : Set Cell)).IsTree := by
  rw [patchBefore,old_six_split m hm]
  apply shiftUp_tree
  let tip : Cell := (5,0)
  let U := oldCornerLive ∪ elbow m 5
  let project (p : Cell) := if p∈oldCornerLive then p else tip
  have tip_corner : tip ∈ oldCornerLive := corner_bottom 5 (by decide)
  have tip_elbow : tip ∈ elbow m 5 := by
    apply mem_elbow.mpr
    change 5 < m ∧ 0 < m ∧ 5 ≤ 5 ∧ (0=0 ∨ 5+1=m)
    omega
  have fixes {p : Cell} (hp : p ∈ oldCornerLive) : project p=p := if_pos hp
  have cross {p q : Cell} (hp : p ∈ U) (off : p ∉ oldCornerLive) (hq : q ∈ U)
      (adj : lattice.Adj p q) : project p=project q := by
    have pe : p ∈ elbow m 5 := (Finset.mem_union.mp hp).resolve_left off
    by_cases qc : q ∈ oldCornerLive
    · have qt := corner_elbow_cross m hm pe off qc adj
      simp [project,off,qc,qt,tip]
    · simp [project,off,qc]
  apply tree_of_patch_projection U oldCornerLive project cornerPatch_tree
  · intro p hp
    by_cases inCorner : p ∈ oldCornerLive <;> simp [project,inCorner,tip_corner]
  · intro q hq
    by_cases isTip : q=tip
    · subst q
      have fiber : patchFiber U project tip = elbow m 5 := by
        ext p
        rw [patchFiber,Finset.mem_filter,Finset.mem_union]
        by_cases pc : p∈oldCornerLive
        · constructor
          · rintro ⟨_,h⟩
            rw [fixes pc] at h
            exact h.symm ▸ tip_elbow
          · intro h
            have pt := corner_last p pc (mem_elbow.mp h).2.2.1
            exact ⟨Or.inl pc,(fixes pc).trans pt⟩
        · simp [project,pc]
      rw [fiber]
      exact elbow_tree m 5 (by omega)
    · have fiber : patchFiber U project q = {q} := by
        ext p
        rw [patchFiber,Finset.mem_filter,Finset.mem_union,Finset.mem_singleton]
        by_cases pc : p∈oldCornerLive
        · simp [project,pc]
        · have qq : p ≠ q := fun e => pc (e.symm ▸ hq)
          have other : tip ≠ q := fun e => isTip e.symm
          simp [project,pc,other,qq]
      rw [fiber]
      exact singleton_tree q
  · intro p hp q hq adj ne
    have pc : p∈oldCornerLive := by
      by_contra np
      exact ne (cross hp np hq adj)
    have qc : q∈oldCornerLive := by
      by_contra nq
      exact ne (cross hq nq hp adj.symm).symm
    simpa [fixes pc,fixes qc] using adj
  · intro p hp q hq adj
    refine ⟨(p,q),⟨Finset.mem_union_left _ hp,Finset.mem_union_left _ hq,adj,fixes hp,fixes hq⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb,ab,ea,eb⟩
    have pc : a∈oldCornerLive := by
      by_contra na
      exact adj.ne (ea.symm.trans ((cross ha na hb ab).trans eb))
    have qc : b∈oldCornerLive := by
      by_contra nb
      exact adj.ne (ea.symm.trans ((cross hb nb ha ab.symm).symm.trans eb))
    exact Prod.ext ((fixes pc).symm.trans ea) ((fixes qc).symm.trans eb)

end GridConstruct

end

section

open SimpleGraph OMA.S_oeis_a360921

namespace GridConstruct

/-- Reduction of the complete platform claim to the two repeated patches
    and the repaired residue-four construction. -/
theorem platform_of_after_patches
    (six : ∀ m, 11 ≤ m → m%2=1 → (lattice.induce (patchAfterSix m : Set Cell)).IsTree)
    (three : ∀ m, 9 ≤ m → m%2=1 → (lattice.induce (patchAfterThree m : Set Cell)).IsTree)
    (four : ∀ n, n%6=4 → GridForest.TreeAt n) :
    ∀ n : ℕ, 1 ≤ n → a n = n^2-b n := by
  apply GridForest.platform_of_constructions joinedInvariant small_realizes ?_ ?_ ?_ four
  · apply GridForest.odd_invariant_all joinedInvariant stable9 stable11 stable13 stable15
    intro m hm odd previous
    exact grow_from_six_patches m hm odd previous (before_six_tree m hm)
      (six m hm odd) (exterior_six_size m hm odd)
  · exact fun n _ _ hs => joined_realizes n hs
  · intro m hm residue previous
    have odd : m%2=1 := by omega
    exact even_from_three_patches m hm residue previous (before_three_tree m hm)
      (three m hm odd) (exterior_three_size m hm odd)

end GridConstruct

end

section

open Finset

namespace GridConstruct

def afterPatch (six : Bool) (m : ℕ) : Finset Cell :=
  if six then patchAfterSix m else patchAfterThree m

theorem old_corner_bounds (p : Cell) (h : p ∈ oldCornerLive) : p.1 ≤ 5 ∧ p.2 ≤ 4 := by
  rcases p with ⟨x,y⟩
  simp only [oldCornerLive,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  omega

private theorem wide_old_corner_absent (x y : ℕ) (large : 6 ≤ x) :
    (x,y) ∉ oldCornerLive := by
  intro h
  have bound := old_corner_bounds (x,y) h
  omega

theorem horizontal_six_shape (m x y : ℕ) (span : 6 ≤ x ∧ x+4 ≤ m) :
    (x,y) ∈ patchAfterSix m ↔ (y=0 ∨ y=3 ∨ y=6) ∨
      (x%2=0 ∧ (y=1 ∨ y=5)) ∨ (x%2=1 ∧ (y=2 ∨ y=4)) := by
  have low : x < m := by omega
  have corner := wide_old_corner_absent x (y-6) span.1
  simp only [patchAfterSix,Finset.mem_union,Finset.mem_sdiff,patch_before_membership,
    outside_live_membership,Prod.fst,Prod.snd,corner,outsideSixErased,low,if_true,false_and,
    and_false,or_false,false_or,true_and,droppedSix,restoredSix,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq]
  constructor <;> intro h <;> omega

theorem horizontal_three_shape (m x y : ℕ) (span : 6 ≤ x ∧ x+2 ≤ m) :
    (x,y) ∈ patchAfterThree m ↔ (y=0 ∨ y=3) ∨
      (x%2=1 ∧ y=1) ∨ (x%2=0 ∧ y=2) := by
  simp only [patchAfterThree,Finset.mem_union,Finset.mem_sdiff,patch_before_membership,
    outside_live_membership,Prod.fst,Prod.snd,outsideThreeErased,Finset.mem_singleton,
    Prod.mk.injEq,Nat.reduceEqDiff,false_and,or_false]
  omega

theorem vertical_six_shape (m x y : ℕ) (hm : 11 ≤ m) (odd : m%2=1)
    (span : 8 ≤ y ∧ y+2 ≤ m) (right : m ≤ x+1) :
    (x,y) ∈ patchAfterSix m ↔
      (x+1=m ∨ x=m+2 ∨ x=m+5) ∨ (y%2=0 ∧ (x=m ∨ x=m+4)) ∨
        (y%2=1 ∧ (x=m+1 ∨ x=m+3)) := by
  have xlarge : 6 ≤ x := by omega
  have corner := wide_old_corner_absent x (y-6) xlarge
  have tall : ¬ y < 6 := by omega
  have high : 2 ≤ m+5-y := by omega
  have parity : (m+5-y)%2=y%2 := by omega
  simp only [patchAfterSix,Finset.mem_union,Finset.mem_sdiff,patch_before_membership,
    outside_live_membership,Prod.fst,Prod.snd,corner,outsideSixErased,tall,if_false,high,
    true_and,false_and,or_false,droppedSix,restoredSix,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,parity]
  split_ifs <;> omega

theorem vertical_three_shape (m x y : ℕ) (hm : 9 ≤ m)
    (span : 6 ≤ y ∧ y+2 ≤ m) (right : m ≤ x+1) :
    (x,y) ∈ patchAfterThree m ↔
      (x+1=m ∨ x=m+2) ∨ (y%2=0 ∧ x=m+1) ∨ (y%2=1 ∧ x=m) := by
  simp only [patchAfterThree,Finset.mem_union,Finset.mem_sdiff,patch_before_membership,
    outside_live_membership,Prod.fst,Prod.snd,outsideThreeErased,Finset.mem_singleton,
    Prod.mk.injEq,Nat.reduceEqDiff,false_and,or_false]
  omega

theorem six_no_left_of_right_rail (m y : ℕ) (hm : 11 ≤ m) (hy : 8 ≤ y) :
    (m-2,y) ∉ patchAfterSix m := by
  have corner := wide_old_corner_absent (m-2) (y-6) (by omega)
  intro live
  simp only [patchAfterSix,Finset.mem_union,Finset.mem_sdiff,patch_before_membership,
    outside_live_membership,Prod.fst,Prod.snd,corner,false_and,and_false,or_false,false_or,true_and,
    droppedSix,restoredSix,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at live
  omega

theorem three_no_left_of_right_rail (m y : ℕ) (hm : 9 ≤ m) (hy : 6 ≤ y) :
    (m-2,y) ∉ patchAfterThree m := by
  simp only [patchAfterThree,Finset.mem_union,Finset.mem_sdiff,patch_before_membership,
    outside_live_membership,Prod.fst,Prod.snd,Finset.mem_singleton,Prod.mk.injEq,
    Nat.reduceEqDiff,false_and,or_false]
  omega

end GridConstruct

end

section

open Finset SimpleGraph

namespace GridConstruct

def horizontalRails (six : Bool) (y : ℕ) : Prop :=
  y=0 ∨ y=3 ∨ (six=true ∧ y=6)

def horizontalAllowed (six : Bool) (x y : ℕ) : Prop :=
  if six then (y=0 ∨ y=3 ∨ y=6) ∨
    (x%2=0 ∧ (y=1 ∨ y=5)) ∨ (x%2=1 ∧ (y=2 ∨ y=4))
  else (y=0 ∨ y=3) ∨ (x%2=1 ∧ y=1) ∨ (x%2=0 ∧ y=2)

theorem after_horizontal_shape (six : Bool) (extra x y : ℕ) (span : 6 ≤ x ∧ x ≤ 7+extra) :
    (x,y) ∈ afterPatch six (joinBase six+extra) ↔ horizontalAllowed six x y := by
  cases six
  · simpa only [afterPatch,horizontalAllowed,joinBase,Bool.false_eq_true,if_false] using
      horizontal_three_shape (9+extra) x y ⟨span.1,by omega⟩
  · simpa only [afterPatch,horizontalAllowed,joinBase,if_true] using
      horizontal_six_shape (11+extra) x y ⟨span.1,by omega⟩

theorem horizontal_fiber_span (six : Bool) (extra x y t : ℕ)
    (map : projectJoin six extra (x,y)=(6,t)) : 6 ≤ x ∧ x ≤ 6+extra := by
  have b : 8 ≤ joinBase six := by cases six <;> decide
  unfold projectJoin at map
  dsimp at map
  split_ifs at map <;> simp only [Prod.mk.injEq] at map
  · omega
  · omega
  · exact (compress_axis_fiber 6 extra x).mp map.1
  · exact (compress_axis_fiber 6 extra x).mp map.1

theorem horizontal_project_value (six : Bool) (extra x y : ℕ) (span : 6 ≤ x ∧ x ≤ 6+extra) :
    projectJoin six extra (x,y)=(6,if x=6 then y else horizontalTrack six y) := by
  have b : 8 ≤ joinBase six := by cases six <;> decide
  by_cases x0 : x=6
  · subst x
    have size : ¬ (joinBase six+extra ≤ 6+1) := by omega
    simp [projectJoin,compressAxis,size]
  · have positive : 6 < x := by omega
    simp [projectJoin,positive,span.2,x0]

theorem selected_track (six : Bool) (x t : ℕ) (hr : horizontalRails six t) :
    horizontalAllowed six x t ∧ horizontalTrack six t=t := by
  rcases hr with h|h|⟨yes,h⟩
  · subst t
    cases six <;> simp [horizontalAllowed,horizontalTrack]
  · subst t
    cases six <;> simp [horizontalAllowed,horizontalTrack]
  · subst t
    subst six
    simp [horizontalAllowed,horizontalTrack]

theorem shared_track_on_consecutive_slices (six : Bool) (x y : ℕ)
    (here : horizontalAllowed six x y) (next : horizontalAllowed six (x+1) y) :
    horizontalRails six y := by
  cases six <;> simp [horizontalAllowed,horizontalRails] at here next ⊢ <;> omega

theorem within_slice_track (six : Bool) (x y : ℕ)
    (here : horizontalAllowed six x y) (next : horizontalAllowed six x (y+1)) :
    horizontalTrack six y=horizontalTrack six (y+1) := by
  cases six <;> simp [horizontalAllowed,horizontalTrack] at here next ⊢ <;>
    split_ifs <;> omega

theorem horizontal_corridor_project (six : Bool) (extra x y : ℕ) (span : 6 ≤ x ∧ x ≤ 7+extra) :
    projectJoin six extra (x,y)=
      if x=7+extra then (7,y) else (6,if x=6 then y else horizontalTrack six y) := by
  by_cases right : x=7+extra
  · subst x
    have b : 9 ≤ joinBase six := by cases six <;> decide
    have hs : ¬ joinBase six+extra ≤ 7+extra+1 := by omega
    have hz : ¬ (6 < 7+extra ∧ 7+extra ≤ 6+extra) := by omega
    have hx : ¬ 7+extra ≤ 6 := by omega
    have hc : ¬ 7+extra ≤ 6+extra := by omega
    simp [projectJoin,hs,hz,compressAxis,hx,hc]
  · have sub : 6 ≤ x ∧ x ≤ 6+extra := ⟨span.1,by omega⟩
    rw [horizontal_project_value six extra x y sub,if_neg right]

theorem horizontal_join_crossing (six : Bool) (extra x y : ℕ) (span : 6 ≤ x ∧ x ≤ 6+extra)
    (here : (x,y) ∈ afterPatch six (joinBase six+extra))
    (next : (x+1,y) ∈ afterPatch six (joinBase six+extra)) :
    horizontalRails six y ∧ projectJoin six extra (x,y)=(6,y) ∧
      projectJoin six extra (x+1,y)=(if x=6+extra then (7,y) else (6,y)) := by
  have first := (after_horizontal_shape six extra x y ⟨span.1,by omega⟩).mp here
  have second := (after_horizontal_shape six extra (x+1) y ⟨by omega,by omega⟩).mp next
  have track := shared_track_on_consecutive_slices six x y first second
  have fixed := (selected_track six x y track).2
  refine ⟨track,?_,?_⟩
  · rw [horizontal_project_value six extra x y span,fixed]
    simp
  · rw [horizontal_corridor_project six extra (x+1) y ⟨by omega,by omega⟩,fixed]
    by_cases h : x=6+extra
    · have hq : x+1=7+extra := by omega
      simp only [if_pos h,if_pos hq]
    · have hq : x+1 ≠ 7+extra := by omega
      simp [h,hq]

theorem horizontal_join_same_column (six : Bool) (extra x y : ℕ)
    (ins : 6 < x ∧ x ≤ 6+extra)
    (here : (x,y) ∈ afterPatch six (joinBase six+extra))
    (next : (x,y+1) ∈ afterPatch six (joinBase six+extra)) :
    projectJoin six extra (x,y)=projectJoin six extra (x,y+1) := by
  have first := (after_horizontal_shape six extra x y ⟨by omega,by omega⟩).mp here
  have second := (after_horizontal_shape six extra x (y+1) ⟨by omega,by omega⟩).mp next
  have eq := within_slice_track six x y first second
  rw [horizontal_project_value six extra x y ⟨by omega,ins.2⟩,
    horizontal_project_value six extra x (y+1) ⟨by omega,ins.2⟩]
  simp only [if_neg (by omega : x ≠ 6),eq]

theorem leaf_one_step (six : Bool) (x y t : ℕ) (hLive : horizontalAllowed six x y)
    (hOff : y ≠ t) (hp : horizontalTrack six y=t) :
    y+1=t ∨ t+1=y := by
  cases six <;>
    simp only [horizontalAllowed,horizontalTrack,Bool.true_and,Bool.false_and,
      beq_iff_eq,Bool.false_eq_true,if_false,if_true] at * <;>
    split_ifs at hp <;> omega

theorem horizontal_leaf_only_parent (six : Bool) (cut extra x y z r t : ℕ)
    (xSpan : cut ≤ x ∧ x ≤ cut+extra) (zSpan : cut ≤ z ∧ z ≤ cut+extra)
    (hl : horizontalAllowed six x y) (rl : horizontalAllowed six z r)
    (off : y ≠ t)
    (hm : (if x=cut then y else horizontalTrack six y)=t)
    (hn : (if z=cut then r else horizontalTrack six r)=t)
    (adj : lattice.Adj (x,y) (z,r)) : (z,r)=(x,t) := by
  change (y=r ∧ (x+1=z ∨ z+1=x)) ∨ (x=z ∧ (y+1=r ∨ r+1=y)) at adj
  simp only [Prod.mk.injEq]
  have xAway : x ≠ cut := by
    intro h
    exact off (by simpa [h] using hm)
  simp only [if_neg xAway] at hm
  by_cases zAt : z=cut
  · rw [if_pos zAt] at hn
    omega
  · simp only [if_neg zAt] at hn
    cases six <;>
      simp only [horizontalAllowed,horizontalTrack,Bool.true_and,Bool.false_and,
        beq_iff_eq,Bool.false_eq_true,if_false,if_true] at * <;>
      split_ifs at hm hn <;> omega

theorem after_horizontal_fiber_tree (six : Bool) (extra t : ℕ) (track : horizontalRails six t) :
    (lattice.induce (patchFiber (afterPatch six (joinBase six+extra))
      (projectJoin six extra) (6,t) : Set Cell)).IsTree := by
  let P := afterPatch six (joinBase six+extra)
  let F := patchFiber P (projectJoin six extra) (6,t)
  have inc {x y : ℕ} (inF : (x,y) ∈ F) :
      (6 ≤ x ∧ x ≤ 6+extra) ∧ horizontalAllowed six x y ∧
        (if x=6 then y else horizontalTrack six y)=t := by
    obtain ⟨raw,mp⟩ := Finset.mem_filter.mp inF
    have span := horizontal_fiber_span six extra x y t mp
    have sel := (after_horizontal_shape six extra x y ⟨span.1,by omega⟩).mp raw
    rw [horizontal_project_value six extra x y span] at mp
    exact ⟨span,sel,congrArg Prod.snd mp⟩
  apply tree_of_horizontal_rail F 6 (6+extra) t (by omega)
  · rintro ⟨x,y⟩ hp
    exact (inc hp).1
  · intro x hx hu
    have choice := selected_track six x t track
    apply Finset.mem_filter.mpr
    refine ⟨(after_horizontal_shape six extra x t ⟨hx,by omega⟩).mpr choice.1,?_⟩
    rw [horizontal_project_value six extra x t ⟨hx,hu⟩,choice.2]
    simp
  · rintro ⟨x,y⟩ hp hOff
    obtain ⟨span,chosen,mapped⟩ := inc hp
    have away : x ≠ 6 := by
      intro e
      exact hOff (by simpa [e] using mapped)
    have step := leaf_one_step six x y t chosen hOff (by simpa only [if_neg away] using mapped)
    refine ⟨Or.inr ⟨rfl,step⟩,?_⟩
    rintro ⟨z,r⟩ hq adj
    obtain ⟨otherSpan,otherChosen,otherMap⟩ := inc hq
    exact horizontal_leaf_only_parent six 6 extra x y z r t
      span otherSpan chosen otherChosen hOff mapped otherMap adj

end GridConstruct

end

section

open Finset SimpleGraph

namespace GridConstruct

private theorem vertical_same_tracks (six : Bool) (j : ℕ) :
    verticalTrack six j=horizontalTrack six j := by
  cases six <;> simp [verticalTrack,horizontalTrack] <;> split_ifs <;> omega

theorem after_vertical_shape (six : Bool) (extra j y : ℕ) (even : extra%2=0)
    (rangeY : capCut six ≤ y ∧ y ≤ capCut six+extra+1) :
    (joinBase six+extra-1+j,y) ∈ afterPatch six (joinBase six+extra) ↔
      horizontalAllowed six y j := by
  cases six
  · change 6 ≤ y ∧ y ≤ 6+extra+1 at rangeY
    change (9+extra-1+j,y) ∈ patchAfterThree (9+extra) ↔ _
    rw [vertical_three_shape _ _ _ (by omega) ⟨rangeY.1,by omega⟩ (by omega)]
    simp only [horizontalAllowed,Bool.false_eq_true,if_false]
    omega
  · change 8 ≤ y ∧ y ≤ 8+extra+1 at rangeY
    change (11+extra-1+j,y) ∈ patchAfterSix (11+extra) ↔ _
    rw [vertical_six_shape _ _ _ (by omega) (by omega) ⟨rangeY.1,by omega⟩ (by omega)]
    simp only [horizontalAllowed,if_true]
    omega

theorem vertical_fiber_span (six : Bool) (extra x y t : ℕ)
    (map : projectJoin six extra (x,y)=(joinBase six-1+t,capCut six)) :
    joinBase six+extra ≤ x+1 ∧ capCut six ≤ y ∧ y ≤ capCut six+extra := by
  have b : 8 ≤ joinBase six := by cases six <;> decide
  unfold projectJoin at map
  dsimp at map
  split_ifs at map <;> simp only [Prod.mk.injEq] at map
  · omega
  · omega
  · have span := (compress_axis_fiber (capCut six) extra y).mp map.2
    exact ⟨by assumption,span⟩
  · have q : joinBase six ≤ compressAxis 6 extra x+1 := by omega
    exact False.elim (by
      have right := (right_side_compress six extra x).mp q
      contradiction)

theorem vertical_project_value (six : Bool) (extra j y : ℕ)
    (rangeY : capCut six ≤ y ∧ y ≤ capCut six+extra) :
    projectJoin six extra (joinBase six+extra-1+j,y)=
      (joinBase six-1+(if y=capCut six then j else horizontalTrack six j),capCut six) := by
  have b : 8 ≤ joinBase six := by cases six <;> decide
  have right : joinBase six+extra ≤ (joinBase six+extra-1+j)+1 := by omega
  have hcut : 6+extra < joinBase six+extra-1+j := by omega
  have out : ¬ (6 < joinBase six+extra-1+j ∧ joinBase six+extra-1+j ≤ 6+extra) := by omega
  have gr : ¬ joinBase six+extra-1+j ≤ 6 := by omega
  have loc : joinBase six+extra-1+j+1-(joinBase six+extra)=j := by omega
  have join : joinBase six+extra-1+j-extra=joinBase six-1+j := by omega
  have cx : compressAxis 6 extra (joinBase six+extra-1+j)=joinBase six-1+j := by
    simp [compressAxis,gr,not_le_of_gt hcut,join]
  by_cases atCut : y=capCut six
  · subst y
    have cy : compressAxis (capCut six) extra (capCut six)=capCut six := if_pos (Nat.le_refl _)
    simp [projectJoin,out,right,cx,cy]
  · have yp : capCut six < y := by omega
    simp [projectJoin,out,right,cx,loc,yp,rangeY.2,atCut,vertical_same_tracks]

theorem vertical_corridor_project (six : Bool) (extra j y : ℕ)
    (rangeY : capCut six ≤ y ∧ y ≤ capCut six+extra+1) :
    projectJoin six extra (joinBase six+extra-1+j,y)=
      if y=capCut six+extra+1 then (joinBase six-1+j,capCut six+1)
      else (joinBase six-1+(if y=capCut six then j else horizontalTrack six j),capCut six) := by
  by_cases above : y=capCut six+extra+1
  · have b : 8 ≤ joinBase six := by cases six <;> decide
    have side : joinBase six+extra ≤ joinBase six+extra-1+j+1 := by omega
    have dx : 6+extra < joinBase six+extra-1+j := by omega
    have yy : capCut six+extra < y := by omega
    have xeq : joinBase six+extra-1+j-extra=joinBase six-1+j := by omega
    have yeq : y-extra=capCut six+1 := by omega
    have lo : ¬ joinBase six+extra-1+j ≤ 6 := by omega
    have loY : ¬ y ≤ capCut six := by omega
    have outX : ¬ (6 < joinBase six+extra-1+j ∧ joinBase six+extra-1+j ≤ 6+extra) := by omega
    have outY : ¬ (capCut six < y ∧ y ≤ capCut six+extra) := by omega
    simp [projectJoin,compressAxis,if_pos above,side,outX,outY,lo,loY,not_le_of_gt dx,
      not_le_of_gt yy,xeq,yeq]
  · rw [vertical_project_value six extra j y ⟨rangeY.1,by omega⟩,if_neg above]

theorem vertical_join_crossing (six : Bool) (extra j y : ℕ) (even : extra%2=0)
    (span : capCut six ≤ y ∧ y ≤ capCut six+extra)
    (here : (joinBase six+extra-1+j,y) ∈ afterPatch six (joinBase six+extra))
    (next : (joinBase six+extra-1+j,y+1) ∈ afterPatch six (joinBase six+extra)) :
    horizontalRails six j ∧
      projectJoin six extra (joinBase six+extra-1+j,y)=(joinBase six-1+j,capCut six) ∧
      projectJoin six extra (joinBase six+extra-1+j,y+1)=
        (joinBase six-1+j,if y=capCut six+extra then capCut six+1 else capCut six) := by
  have sel := (after_vertical_shape six extra j y even ⟨span.1,by omega⟩).mp here
  have nxt := (after_vertical_shape six extra j (y+1) even ⟨by omega,by omega⟩).mp next
  have track := shared_track_on_consecutive_slices six y j sel nxt
  have fixed := (selected_track six y j track).2
  refine ⟨track,?_,?_⟩
  · rw [vertical_project_value six extra j y span,fixed]
    simp
  · rw [vertical_corridor_project six extra j (y+1) ⟨by omega,by omega⟩,fixed]
    by_cases h : y=capCut six+extra
    · have hq : y+1=capCut six+extra+1 := by omega
      simp [h,hq]
    · have hq : y+1 ≠ capCut six+extra+1 := by omega
      simp [h,hq]

theorem vertical_join_same_row (six : Bool) (extra j y : ℕ) (even : extra%2=0)
    (ins : capCut six < y ∧ y ≤ capCut six+extra)
    (here : (joinBase six+extra-1+j,y) ∈ afterPatch six (joinBase six+extra))
    (next : (joinBase six+extra-1+(j+1),y) ∈ afterPatch six (joinBase six+extra)) :
    projectJoin six extra (joinBase six+extra-1+j,y)=
      projectJoin six extra (joinBase six+extra-1+(j+1),y) := by
  have sel := (after_vertical_shape six extra j y even ⟨by omega,by omega⟩).mp here
  have nxt := (after_vertical_shape six extra (j+1) y even ⟨by omega,by omega⟩).mp next
  have eq := within_slice_track six y j sel nxt
  rw [vertical_project_value six extra j y ⟨by omega,ins.2⟩,
    vertical_project_value six extra (j+1) y ⟨by omega,ins.2⟩]
  simp only [if_neg (by omega : y ≠ capCut six),eq]

private theorem translated_transpose_adj (start a b c d : ℕ) :
    lattice.Adj (start+a,b) (start+c,d) ↔ lattice.Adj (b,a) (d,c) := by
  change ((b=d ∧ (start+a+1=start+c ∨ start+c+1=start+a)) ∨
    (start+a=start+c ∧ (b+1=d ∨ d+1=b))) ↔
      ((a=c ∧ (b+1=d ∨ d+1=b)) ∨ (b=d ∧ (a+1=c ∨ c+1=a)))
  omega

theorem after_vertical_fiber_tree (six : Bool) (extra t : ℕ) (even : extra%2=0)
    (track : horizontalRails six t) :
    (lattice.induce (patchFiber (afterPatch six (joinBase six+extra))
      (projectJoin six extra) (joinBase six-1+t,capCut six) : Set Cell)).IsTree := by
  let baseX := joinBase six+extra-1
  let start := capCut six
  let P := afterPatch six (joinBase six+extra)
  let F := patchFiber P (projectJoin six extra) (joinBase six-1+t,start)
  have facts (x y : ℕ) (inF : (x,y)∈F) :
      ∃ j, x=baseX+j ∧ (start ≤ y ∧ y ≤ start+extra) ∧
        horizontalAllowed six y j ∧ (if y=start then j else horizontalTrack six j)=t := by
    obtain ⟨legal,mp⟩ := Finset.mem_filter.mp inF
    obtain ⟨xr,lo,hi⟩ := vertical_fiber_span six extra x y t mp
    have xform : x=baseX+(x-baseX) := by
      unfold baseX
      omega
    have legal' : (baseX+(x-baseX),y) ∈ P := by simpa only [← xform] using legal
    have mp' : projectJoin six extra (baseX+(x-baseX),y)=(joinBase six-1+t,start) := by
      simpa only [← xform] using mp
    rw [vertical_project_value six extra (x-baseX) y ⟨lo,hi⟩] at mp'
    have choice := (after_vertical_shape six extra (x-baseX) y even ⟨lo,by omega⟩).mp legal'
    have value : joinBase six-1+(if y=capCut six then x-baseX else horizontalTrack six (x-baseX)) =
        joinBase six-1+t := congrArg Prod.fst mp'
    exact ⟨x-baseX,xform,⟨lo,hi⟩,choice,Nat.add_left_cancel value⟩
  apply tree_of_vertical_rail F start (start+extra) (baseX+t) (by omega)
  · rintro ⟨x,y⟩ hx
    obtain ⟨_,_,sp,_,_⟩ := facts x y hx
    exact sp
  · intro y hy ht
    have choice := selected_track six y t track
    apply Finset.mem_filter.mpr
    refine ⟨(after_vertical_shape six extra t y even ⟨hy,by omega⟩).mpr choice.1,?_⟩
    rw [vertical_project_value six extra t y ⟨hy,ht⟩,choice.2]
    simp [start]
  · rintro ⟨x,y⟩ hp hOff
    obtain ⟨j,hx,span,chosen,mapped⟩ := facts x y hp
    have jt : j ≠ t := by
      intro eq
      exact hOff (by rw [hx,eq])
    have away : y ≠ start := by
      intro e
      exact jt (by simpa [e] using mapped)
    have step := leaf_one_step six y j t chosen jt (by simpa only [if_neg away] using mapped)
    constructor
    · rw [hx,translated_transpose_adj]
      exact Or.inr ⟨rfl,step⟩
    · rintro ⟨u,v⟩ hq adj
      obtain ⟨k,hu,otherSpan,otherChosen,otherMap⟩ := facts u v hq
      rw [hx,hu,translated_transpose_adj] at adj
      have same := horizontal_leaf_only_parent six start extra y j v k t span otherSpan
        chosen otherChosen jt mapped otherMap adj
      have ky := congrArg Prod.fst same
      have kj := congrArg Prod.snd same
      exact Prod.ext (by omega) ky

end GridConstruct

end

section

open SimpleGraph

namespace GridConstruct

def ordinaryJoin (six : Bool) (e : ℕ) (p : Cell) : Prop :=
  ¬ (6 < p.1 ∧ p.1 ≤ 6+e) ∧
    (joinBase six+e ≤ p.1+1 → ¬ (capCut six < p.2 ∧ p.2 ≤ capCut six+e))

theorem project_ordinary (six : Bool) (e : ℕ) (p : Cell) (h : ordinaryJoin six e p) :
    projectJoin six e p =
      (compressAxis 6 e p.1,
        if joinBase six+e ≤ p.1+1 then compressAxis (capCut six) e p.2 else p.2) := by
  by_cases hr : joinBase six+e ≤ p.1+1
  · simp [projectJoin,h.1,hr,h.2 hr]
  · simp [projectJoin,h.1,hr]

private theorem next_without_insert (cut e x : ℕ) (out : ¬ (cut < x+1 ∧ x+1 ≤ cut+e)) :
    compressAxis cut e (x+1)=compressAxis cut e x+1 := by
  rw [compress_axis_step]
  have h : ¬ (cut ≤ x ∧ x < cut+e) := by omega
  rw [if_neg h]

private theorem compress_before_cut (c e y : ℕ) (h : y ≤ c) : compressAxis c e y=y :=
  if_pos h

theorem side_switch_below_cut (six : Bool) (e x y : ℕ)
    (atSide : x+2=joinBase six+e) (present : (x,y) ∈ afterPatch six (joinBase six+e)) :
    y < capCut six := by
  cases six
  · change x+2=9+e at atSide
    change (x,y) ∈ patchAfterThree (9+e) at present
    change y < 6
    by_contra! tooHigh
    have atP : x=9+e-2 := by omega
    rw [atP] at present
    exact three_no_left_of_right_rail (9+e) y (by omega) tooHigh present
  · change x+2=11+e at atSide
    change (x,y) ∈ patchAfterSix (11+e) at present
    change y < 8
    by_contra! tooHigh
    have atP : x=11+e-2 := by omega
    rw [atP] at present
    exact six_no_left_of_right_rail (11+e) y (by omega) tooHigh present

/-- Horizontal edges outside the inserted columns survive contraction.
    The only side switch is below the vertical cut. -/
theorem ordinary_horizontal_edge (six : Bool) (e x y : ℕ)
    (a : ordinaryJoin six e (x,y)) (b : ordinaryJoin six e (x+1,y))
    (side : x+2=joinBase six+e → y ≤ capCut six) :
    lattice.Adj (projectJoin six e (x,y)) (projectJoin six e (x+1,y)) := by
  have xx := next_without_insert 6 e x b.1
  rw [project_ordinary six e _ a,project_ordinary six e _ b]
  apply Or.inl
  refine ⟨?_,Or.inl xx.symm⟩
  change (if joinBase six+e ≤ x+1 then compressAxis (capCut six) e y else y)=
    (if joinBase six+e ≤ x+1+1 then compressAxis (capCut six) e y else y)
  split_ifs with l r
  · rfl
  · omega
  · exact (compress_before_cut _ _ _ (side (by omega))).symm
  · rfl

theorem next_lift_without_bridge (c e x : ℕ) (notCut : x ≠ c) :
    liftAxis c e (x+1)=liftAxis c e x+1 := by
  unfold liftAxis
  split_ifs <;> omega

theorem lift_horizontal_edge (six : Bool) (e x y : ℕ)
    (notCut : x ≠ 6) (side : x+2=joinBase six → y ≤ capCut six) :
    lattice.Adj (liftJoin six e (x,y)) (liftJoin six e (x+1,y)) := by
  apply Or.inl
  refine ⟨?_,Or.inl (next_lift_without_bridge 6 e x notCut).symm⟩
  change (if joinBase six ≤ x+1 then liftAxis (capCut six) e y else y)=
    (if joinBase six ≤ x+1+1 then liftAxis (capCut six) e y else y)
  split_ifs with l r
  · rfl
  · omega
  · simp [liftAxis,not_lt_of_ge (side (by omega))]
  · rfl

theorem lift_vertical_edge (six : Bool) (e x y : ℕ)
    (notCut : joinBase six ≤ x+1 → y ≠ capCut six) :
    lattice.Adj (liftJoin six e (x,y)) (liftJoin six e (x,y+1)) := by
  apply Or.inr
  refine ⟨rfl,Or.inl ?_⟩
  change (if joinBase six ≤ x+1 then liftAxis (capCut six) e y else y)+1=
    (if joinBase six ≤ x+1 then liftAxis (capCut six) e (y+1) else y+1)
  split_ifs with side
  · exact (next_lift_without_bridge _ e y (notCut side)).symm
  · rfl

end GridConstruct

end

section

open Finset

namespace GridConstruct

theorem lift_three_membership (extra x y : ℕ) (even : extra%2=0) :
    liftJoin false extra (x,y) ∈ patchAfterThree (9+extra) ↔ (x,y) ∈ patchAfterThree 9 := by
  change (liftAxis 6 extra x,if 9 ≤ x+1 then liftAxis 6 extra y else y) ∈
    patchAfterThree (9+extra) ↔ _
  unfold liftAxis
  split_ifs <;> simp only [patchAfterThree,Finset.mem_union,Finset.mem_sdiff,
    patch_before_membership,outside_live_membership,Finset.mem_singleton,
    Prod.mk.injEq,Prod.fst,Prod.snd,Nat.reduceEqDiff,false_and,and_false,or_false,
    outsideThreeErased] <;> omega

set_option maxHeartbeats 1200000 in
theorem lift_six_membership (extra x y : ℕ) (even : extra%2=0) :
    liftJoin true extra (x,y) ∈ patchAfterSix (11+extra) ↔ (x,y) ∈ patchAfterSix 11 := by
  change (liftAxis 6 extra x,if 11 ≤ x+1 then liftAxis 8 extra y else y) ∈
    patchAfterSix (11+extra) ↔ _
  by_cases small : x ≤ 6
  · have left : ¬ 11 ≤ x+1 := by omega
    have near : ¬ 6 < x := by omega
    have oldX : x < 11 := by omega
    have newX : x < 11+extra := by omega
    have oldWidth : x < 11+6 := by omega
    have newWidth : x < 11+extra+6 := by omega
    have rightEnd : x+1 ≠ 11 := by omega
    have newRightEnd : x+1 ≠ 11+extra := by omega
    simp only [liftAxis,if_neg left,if_neg near,patchAfterSix,Finset.mem_union,
      Finset.mem_sdiff,patch_before_membership,outside_live_membership,
      Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,droppedSix,restoredSix,
      outsideSixErased,if_pos oldX,if_pos newX,oldX,newX,oldWidth,newWidth,
      Nat.not_le_of_lt oldX,Nat.not_le_of_lt newX,rightEnd,newRightEnd,
      true_and,false_or,or_false,if_true]
    by_cases short : y ≤ 10
    · have oldHeight : y < 11+6 := by omega
      have newHeight : y < 11+extra+6 := by omega
      simp only [oldHeight,newHeight,true_and]
    · have old : (x,y-6) ∉ oldCornerLive := by
        intro h
        have bound : y-6 ≤ 4 := (old_corner_bounds (x,y-6) h).2
        omega
      have below : ¬ y < 6 := by omega
      have row6 : ¬ y=6 := by omega
      have row7 : ¬ y=7 := by omega
      have row9 : ¬ y=9 := by omega
      simp only [old,below,row6,row7,row9,false_or,or_false,
        false_and,and_false]
  · have near : 6 < x := by omega
    have oldAbsent (b : ℕ) : (x,b) ∉ oldCornerLive := by
      intro h
      have bound : x ≤ 5 := (old_corner_bounds (x,b) h).1
      omega
    have newAbsent (b : ℕ) : (x+extra,b) ∉ oldCornerLive := by
      intro h
      have bound : x+extra ≤ 5 := (old_corner_bounds (x+extra,b) h).1
      omega
    simp only [liftAxis,if_pos near]
    split_ifs
    all_goals simp only [patchAfterSix,Finset.mem_union,Finset.mem_sdiff,patch_before_membership,
      outside_live_membership,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq,droppedSix,restoredSix,outsideSixErased,oldAbsent,newAbsent,
      and_false,or_false,false_or,true_and,not_false_eq_true]
    all_goals split_ifs <;> omega

theorem lift_after_membership (six : Bool) (extra : ℕ) (even : extra%2=0) (p : Cell) :
    liftJoin six extra p ∈ afterPatch six (joinBase six+extra) ↔ p ∈ afterPatch six (joinBase six) := by
  rcases p with ⟨x,y⟩
  cases six
  · exact lift_three_membership extra x y even
  · exact lift_six_membership extra x y even

theorem ordinary_after_membership (six : Bool) (extra : ℕ) (even : extra%2=0) (p : Cell)
    (hx : ¬ (6 < p.1 ∧ p.1 ≤ 6+extra))
    (hy : joinBase six+extra ≤ p.1+1 →
      ¬ (capCut six < p.2 ∧ p.2 ≤ capCut six+extra)) :
    p ∈ afterPatch six (joinBase six+extra) ↔ projectJoin six extra p ∈ afterPatch six (joinBase six) := by
  have e := lift_after_membership six extra even (projectJoin six extra p)
  rwa [lift_project_join six extra p hx hy] at e

end GridConstruct

end

section

open Finset SimpleGraph

namespace GridConstruct

theorem track_of_allowed (six : Bool) (x y : ℕ) (live : horizontalAllowed six x y) :
    horizontalRails six (horizontalTrack six y) := by
  cases six <;> simp [horizontalAllowed,horizontalTrack,horizontalRails] at live ⊢ <;>
    split_ifs <;> omega

def onJoinRail (six : Bool) (p : Cell) : Prop :=
  (p.1=6 ∧ horizontalRails six p.2) ∨
    ∃ t, horizontalRails six t ∧ p=(joinBase six-1+t,capCut six)

theorem inserted_projects_to_rail (six : Bool) (e : ℕ) (even : e%2=0) (p : Cell)
    (live : p ∈ afterPatch six (joinBase six+e)) (ins : ¬ ordinaryJoin six e p) :
    onJoinRail six (projectJoin six e p) := by
  rcases p with ⟨x,y⟩
  by_cases horiz : 6 < x ∧ x ≤ 6+e
  · have legal := (after_horizontal_shape six e x y ⟨by omega,by omega⟩).mp live
    rw [horizontal_project_value six e x y ⟨by omega,horiz.2⟩,if_neg (by omega : x ≠ 6)]
    exact Or.inl ⟨rfl,track_of_allowed six x y legal⟩
  · have vert : joinBase six+e ≤ x+1 ∧ capCut six < y ∧ y ≤ capCut six+e := by
      change ¬ (¬ (6 < x ∧ x ≤ 6+e) ∧
        (joinBase six+e ≤ x+1 → ¬ (capCut six < y ∧ y ≤ capCut six+e))) at ins
      tauto
    set j := x-(joinBase six+e-1) with hj
    have xpos : x = joinBase six+e-1+j := by omega
    rw [xpos] at live ⊢
    have legal := (after_vertical_shape six e j y even ⟨by omega,by omega⟩).mp live
    rw [vertical_project_value six e j y ⟨by omega,vert.2.2⟩,
      if_neg (by omega : y ≠ capCut six)]
    exact Or.inr ⟨_,track_of_allowed six y j legal,rfl⟩

theorem after_patch_maps (six : Bool) (e : ℕ) (even : e%2=0) (p : Cell)
    (live : p ∈ afterPatch six (joinBase six+e)) :
    projectJoin six e p ∈ afterPatch six (joinBase six) := by
  by_cases h : ordinaryJoin six e p
  · exact (ordinary_after_membership six e even p h.1 h.2).mp live
  · rcases inserted_projects_to_rail six e even p live h with ⟨hx,track⟩|⟨t,track,eq⟩
    · have hp : projectJoin six e p=(6,(projectJoin six e p).2) := Prod.ext hx rfl
      rw [hp]
      have mem := (after_horizontal_shape six 0 6 (projectJoin six e p).2 (by omega)).mpr
        (selected_track six 6 _ track).1
      simpa only [Nat.add_zero] using mem
    · rw [eq]
      have mem := (after_vertical_shape six 0 t (capCut six) (by decide) (by omega)).mpr
        (selected_track six (capCut six) t track).1
      simpa only [Nat.add_zero] using mem

theorem after_patch_fiber_tree (six : Bool) (e : ℕ) (even : e%2=0) (q : Cell)
    (live : q ∈ afterPatch six (joinBase six)) :
    (lattice.induce (patchFiber (afterPatch six (joinBase six+e))
      (projectJoin six e) q : Set Cell)).IsTree := by
  by_cases mark : onJoinRail six q
  · rcases mark with ⟨hx,track⟩|⟨t,track,eq⟩
    · rcases q with ⟨x,y⟩
      change x=6 at hx
      subst x
      exact after_horizontal_fiber_tree six e y track
    · rw [eq]
      exact after_vertical_fiber_tree six e t even track
  · let F := patchFiber (afterPatch six (joinBase six+e)) (projectJoin six e) q
    have incl : liftJoin six e q ∈ F := Finset.mem_filter.mpr
      ⟨(lift_after_membership six e even q).mpr live,project_lift_join six e q⟩
    have eqLift (p : Cell) (member : p ∈ F) : p=liftJoin six e q := by
      obtain ⟨mem,map⟩ := Finset.mem_filter.mp member
      have h : ordinaryJoin six e p := by
        by_contra ins
        have rail := inserted_projects_to_rail six e even p mem ins
        exact mark (map ▸ rail)
      rw [← map]
      exact (lift_project_join six e p h.1 h.2).symm
    have : Nonempty (F : Set Cell) := ⟨⟨_,incl⟩⟩
    have : Subsingleton (F : Set Cell) := ⟨fun a b => Subtype.ext
      ((eqLift a.val a.property).trans (eqLift b.val b.property).symm)⟩
    exact IsTree.of_subsingleton

end GridConstruct

end

section

open SimpleGraph

namespace GridConstruct

/-- Fine left endpoint of an oriented coarse horizontal edge. -/
def horizontalSource (six : Bool) (e x y : ℕ) : Cell :=
  if x=6 then (6+e,y) else liftJoin six e (x,y)

/-- Fine bottom endpoint of an oriented coarse vertical edge. -/
def verticalSource (six : Bool) (e x y : ℕ) : Cell :=
  if joinBase six ≤ x+1 ∧ y=capCut six then (liftAxis 6 e x,y+e)
  else liftJoin six e (x,y)

theorem lift_right_axis (six : Bool) (e j : ℕ) :
    liftAxis 6 e (joinBase six-1+j)=joinBase six+e-1+j := by
  have h : 9 ≤ joinBase six := by cases six <;> decide
  unfold liftAxis
  split_ifs <;> omega

private theorem join_horizontal_right (six : Bool) (e y : ℕ) :
    liftJoin six e (7,y)=(7+e,y) := by
  have h : ¬ joinBase six ≤ 7+1 := by cases six <;> decide
  simp [liftJoin,liftAxis,h]

private theorem join_vertical_top (six : Bool) (e j : ℕ) :
    liftJoin six e (joinBase six-1+j,capCut six+1)=
      (joinBase six+e-1+j,capCut six+e+1) := by
  have b : 9 ≤ joinBase six := by cases six <;> decide
  have h : joinBase six ≤ joinBase six-1+j+1 := by omega
  unfold liftJoin
  simp only [Prod.fst,Prod.snd,lift_right_axis,if_pos h]
  unfold liftAxis
  split_ifs <;> first | rfl | congr 1 <;> omega

/-- An increasing fine horizontal edge either contracts to one vertex, or it
    is the one specified lift of an increasing coarse horizontal edge. -/
theorem horizontal_projection (six : Bool) (e x y : ℕ) (even : e%2=0)
    (a : (x,y) ∈ afterPatch six (joinBase six+e))
    (b : (x+1,y) ∈ afterPatch six (joinBase six+e)) :
    projectJoin six e (x,y)=projectJoin six e (x+1,y) ∨
      ∃ u v, projectJoin six e (x,y)=(u,v) ∧ projectJoin six e (x+1,y)=(u+1,v) ∧
        (x,y)=horizontalSource six e u v ∧ (x+1,y)=liftJoin six e (u+1,v) := by
  by_cases corridor : 6 ≤ x ∧ x ≤ 6+e
  · obtain ⟨_,hx,hz⟩ := horizontal_join_crossing six e x y corridor a b
    by_cases bridge : x=6+e
    · exact Or.inr ⟨6,y,hx,by simpa [bridge] using hz,
        by simp [horizontalSource,bridge],by rw [join_horizontal_right]; congr 1 <;> omega⟩
    · exact Or.inl (hx.trans (by simpa [bridge] using hz.symm))
  · have b0 : 9 ≤ joinBase six := by cases six <;> decide
    have ordinary (ao : ordinaryJoin six e (x,y)) (bo : ordinaryJoin six e (x+1,y)) :
        ∃ u v, projectJoin six e (x,y)=(u,v) ∧ projectJoin six e (x+1,y)=(u+1,v) ∧
          (x,y)=horizontalSource six e u v ∧ (x+1,y)=liftJoin six e (u+1,v) := by
      set p := projectJoin six e (x,y) with hp
      set q := projectJoin six e (x+1,y) with hq
      have edge := ordinary_horizontal_edge six e x y ao bo
        (fun hv => Nat.le_of_lt (side_switch_below_cut six e x y hv a))
      rw [← hp,← hq] at edge
      have ux : p.1=compressAxis 6 e x :=
        congrArg Prod.fst ((hp.trans (project_ordinary six e _ ao)))
      have vx : q.1=compressAxis 6 e (x+1) :=
        congrArg Prod.fst ((hq.trans (project_ordinary six e _ bo)))
      have uNext : q.1=p.1+1 := by
        rw [ux,vx,compress_axis_step,if_neg (by intro h; exact corridor ⟨h.1,by omega⟩)] <;> rfl
      have same : q=(p.1+1,p.2) := by
        change (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
          (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) at edge
        exact Prod.ext uNext (by omega)
      have notCut : p.1 ≠ 6 := by
        rw [ux]
        exact fun h => corridor ((compress_axis_fiber 6 e x).mp h)
      refine ⟨p.1,p.2,rfl,same,?_,?_⟩
      · rw [horizontalSource,if_neg notCut]
        change (x,y)=liftJoin six e (projectJoin six e (x,y))
        exact (lift_project_join six e _ ao.1 ao.2).symm
      · rw [← same,hq]
        exact (lift_project_join six e _ bo.1 bo.2).symm
    by_cases raised : capCut six < y ∧ y ≤ capCut six+e
    · by_cases right : joinBase six+e ≤ x+1
      · set j := x-(joinBase six+e-1) with hj
        have eq : x=joinBase six+e-1+j := by omega
        have eq' : x+1=joinBase six+e-1+(j+1) := by omega
        exact Or.inl (by
          simpa only [← eq,← eq'] using vertical_join_same_row six e j y even raised
            (by simpa only [← eq] using a) (by simpa only [← eq'] using b))
      · have nextLeft : ¬ joinBase six+e ≤ x+2 := by
          intro h
          have low := side_switch_below_cut six e x y (by omega) a
          omega
        have ao : ordinaryJoin six e (x,y) := ⟨by change ¬ (6 < x ∧ x ≤ 6+e); omega,
          fun h => False.elim (right h)⟩
        have bo : ordinaryJoin six e (x+1,y) := ⟨by change ¬ (6 < x+1 ∧ x+1 ≤ 6+e); omega,
          fun h => False.elim (nextLeft (by simpa [Nat.add_assoc] using h))⟩
        exact Or.inr (ordinary ao bo)
    · have ao : ordinaryJoin six e (x,y) := ⟨by change ¬ (6 < x ∧ x ≤ 6+e); omega,fun _ => raised⟩
      have bo : ordinaryJoin six e (x+1,y) := ⟨by change ¬ (6 < x+1 ∧ x+1 ≤ 6+e); omega,fun _ => raised⟩
      exact Or.inr (ordinary ao bo)

/-- An increasing fine vertical edge has the analogous unique lift. -/
theorem vertical_projection (six : Bool) (e x y : ℕ) (even : e%2=0)
    (a : (x,y) ∈ afterPatch six (joinBase six+e))
    (b : (x,y+1) ∈ afterPatch six (joinBase six+e)) :
    projectJoin six e (x,y)=projectJoin six e (x,y+1) ∨
      ∃ u v, projectJoin six e (x,y)=(u,v) ∧ projectJoin six e (x,y+1)=(u,v+1) ∧
        (x,y)=verticalSource six e u v ∧ (x,y+1)=liftJoin six e (u,v+1) := by
  by_cases column : 6 < x ∧ x ≤ 6+e
  · exact Or.inl (horizontal_join_same_column six e x y column a b)
  by_cases corridor : joinBase six+e ≤ x+1 ∧ capCut six ≤ y ∧ y ≤ capCut six+e
  · set j := x-(joinBase six+e-1) with hj
    have xx : x=joinBase six+e-1+j := by omega
    have init : joinBase six ≤ joinBase six-1+j+1 := by omega
    obtain ⟨_,h0,h1⟩ := vertical_join_crossing six e j y even corridor.2
      (by simpa only [← xx] using a) (by simpa only [← xx] using b)
    by_cases bridge : y=capCut six+e
    · refine Or.inr ⟨joinBase six-1+j,capCut six,by simpa only [← xx] using h0,
        by simpa [← xx,bridge] using h1,?_,?_⟩
      · simp [verticalSource,init,lift_right_axis,← xx,bridge]
      · rw [join_vertical_top,← xx,bridge]
    · have h1' : projectJoin six e (joinBase six+e-1+j,y+1)=(joinBase six-1+j,capCut six) := by
        simpa only [if_neg bridge] using h1
      exact Or.inl (by simpa only [← xx] using h0.trans h1'.symm)
  · have ao : ordinaryJoin six e (x,y) := ⟨column,fun h h' => corridor ⟨h,by omega,h'.2⟩⟩
    have bo : ordinaryJoin six e (x,y+1) := ⟨column,fun h h' => corridor ⟨h,by omega,by omega⟩⟩
    set p := projectJoin six e (x,y) with hp
    set q := projectJoin six e (x,y+1) with hq
    have hpp := hp.trans (project_ordinary six e (x,y) ao)
    have hqq := hq.trans (project_ordinary six e (x,y+1) bo)
    have ux : p.1=compressAxis 6 e x := congrArg Prod.fst hpp
    have vx : q.1=compressAxis 6 e x := congrArg Prod.fst hqq
    have sourceSide : joinBase six ≤ p.1+1 ↔ joinBase six+e ≤ x+1 := by
      rw [ux]
      exact right_side_compress six e x
    have step : q.2=p.2+1 := by
      have py := congrArg Prod.snd hpp
      have qy := congrArg Prod.snd hqq
      by_cases side : joinBase six+e ≤ x+1
      · simp only [Prod.snd,Prod.fst,if_pos side] at py qy
        have far : ¬ (capCut six ≤ y ∧ y < capCut six+e) := fun h => corridor ⟨side,h.1,by omega⟩
        rw [py,qy,compress_axis_step,if_neg far] <;> rfl
      · simp only [Prod.snd,Prod.fst,if_neg side] at py qy
        omega
    have same : q=(p.1,p.2+1) := Prod.ext (vx.trans ux.symm) step
    have notCut : ¬ (joinBase six ≤ p.1+1 ∧ p.2=capCut six) := by
      intro ⟨side,cap⟩
      have hs := sourceSide.mp side
      have py := congrArg Prod.snd hpp
      simp only [Prod.snd,Prod.fst,if_pos hs] at py
      exact corridor ⟨hs,(compress_axis_fiber (capCut six) e y).mp (py.symm.trans cap)⟩
    refine Or.inr ⟨p.1,p.2,rfl,same,?_,?_⟩
    · rw [verticalSource,if_neg notCut]
      change (x,y)=liftJoin six e (projectJoin six e (x,y))
      exact (lift_project_join six e _ ao.1 ao.2).symm
    · rw [← same,hq]
      exact (lift_project_join six e _ bo.1 bo.2).symm

private theorem horizontal_lift_witness (six : Bool) (e x y : ℕ) (even : e%2=0)
    (a : (x,y) ∈ afterPatch six (joinBase six))
    (b : (x+1,y) ∈ afterPatch six (joinBase six)) :
    let p := horizontalSource six e x y
    let q := liftJoin six e (x+1,y)
    p ∈ afterPatch six (joinBase six+e) ∧ q ∈ afterPatch six (joinBase six+e) ∧
      lattice.Adj p q ∧ projectJoin six e p=(x,y) ∧ projectJoin six e q=(x+1,y) := by
  dsimp only
  have fineB := (lift_after_membership six e even (x+1,y)).mpr b
  have mapB := project_lift_join six e (x+1,y)
  by_cases bridge : x=6
  · subst x
    rw [horizontalSource,if_pos rfl]
    have a0 : (6,y) ∈ afterPatch six (joinBase six+0) := by simpa only [Nat.add_zero] using a
    have b0 : (6+1,y) ∈ afterPatch six (joinBase six+0) := by simpa only [Nat.add_zero] using b
    have aShape := (after_horizontal_shape six 0 6 y (by omega)).mp a0
    have bShape := (after_horizontal_shape six 0 (6+1) y (by omega)).mp b0
    have rail := shared_track_on_consecutive_slices six 6 y aShape bShape
    have choice := selected_track six (6+e) y rail
    have live := (after_horizontal_shape six e (6+e) y (by omega)).mpr choice.1
    have edge : lattice.Adj (6+e,y) (liftJoin six e (6+1,y)) := by
      change lattice.Adj (6+e,y) (liftJoin six e (7,y))
      rw [join_horizontal_right]
      exact Or.inl ⟨rfl,Or.inl (by omega)⟩
    have mapA : projectJoin six e (6+e,y)=(6,y) := by
      rw [horizontal_project_value six e (6+e) y (by omega),choice.2]
      simp
    exact ⟨live,fineB,edge,mapA,mapB⟩
  · rw [horizontalSource,if_neg bridge]
    have side (h : x+2=joinBase six) : y ≤ capCut six := by
      exact Nat.le_of_lt (side_switch_below_cut six 0 x y (by omega)
        (by simpa only [Nat.add_zero] using a))
    exact ⟨(lift_after_membership six e even (x,y)).mpr a,fineB,
      lift_horizontal_edge six e x y bridge side,project_lift_join six e _,mapB⟩

private theorem vertical_lift_witness (six : Bool) (e x y : ℕ) (even : e%2=0)
    (a : (x,y) ∈ afterPatch six (joinBase six))
    (b : (x,y+1) ∈ afterPatch six (joinBase six)) :
    let p := verticalSource six e x y
    let q := liftJoin six e (x,y+1)
    p ∈ afterPatch six (joinBase six+e) ∧ q ∈ afterPatch six (joinBase six+e) ∧
      lattice.Adj p q ∧ projectJoin six e p=(x,y) ∧ projectJoin six e q=(x,y+1) := by
  dsimp only
  have fineB := (lift_after_membership six e even (x,y+1)).mpr b
  have mapB := project_lift_join six e (x,y+1)
  by_cases rail : joinBase six ≤ x+1 ∧ y=capCut six
  · rw [verticalSource,if_pos rail]
    have ycap := rail.2
    subst y
    set j := x-(joinBase six-1) with hj
    have xx : x=joinBase six-1+j := by have h := rail.1; omega
    have a0 : (joinBase six+0-1+j,capCut six) ∈ afterPatch six (joinBase six+0) := by
      simpa only [Nat.add_zero,← xx] using a
    have b0 : (joinBase six+0-1+j,capCut six+1) ∈ afterPatch six (joinBase six+0) := by
      simpa only [Nat.add_zero,← xx] using b
    have aShape := (after_vertical_shape six 0 j (capCut six) (by decide) (by omega)).mp a0
    have bShape := (after_vertical_shape six 0 j (capCut six+1) (by decide) (by omega)).mp b0
    have track := shared_track_on_consecutive_slices six (capCut six) j aShape bShape
    have choice := selected_track six (capCut six+e) j track
    have lx : liftAxis 6 e x=joinBase six+e-1+j := by rw [xx,lift_right_axis]
    have t := (after_vertical_shape six e j (capCut six+e) even (by omega)).mpr choice.1
    have tAdj : lattice.Adj (liftAxis 6 e x,capCut six+e) (liftJoin six e (x,capCut six+1)) := by
      rw [lx,xx,join_vertical_top]
      exact Or.inr ⟨rfl,Or.inl rfl⟩
    have mapA : projectJoin six e (liftAxis 6 e x,capCut six+e)=(x,capCut six) := by
      rw [lx,vertical_project_value six e j (capCut six+e) (by omega),choice.2]
      simp [xx]
    exact ⟨by simpa only [← lx] using t,fineB,tAdj,mapA,mapB⟩
  · rw [verticalSource,if_neg rail]
    have hh : joinBase six ≤ x+1 → y ≠ capCut six := fun h h' => rail ⟨h,h'⟩
    exact ⟨(lift_after_membership six e even (x,y)).mpr a,fineB,
      lift_vertical_edge six e x y hh,project_lift_join six e _,mapB⟩

def liftEdge (six : Bool) (e : ℕ) (r t : Cell) : Cell × Cell :=
  if r.2=t.2 then
    if r.1 < t.1 then (horizontalSource six e r.1 r.2,liftJoin six e t)
    else (liftJoin six e r,horizontalSource six e t.1 t.2)
  else if r.2 < t.2 then (verticalSource six e r.1 r.2,liftJoin six e t)
  else (liftJoin six e r,verticalSource six e t.1 t.2)

private theorem liftEdge_h (six : Bool) (e x y : ℕ) :
    liftEdge six e (x,y) (x+1,y)=(horizontalSource six e x y,liftJoin six e (x+1,y)) := by
  simp [liftEdge]

private theorem liftEdge_v (six : Bool) (e x y : ℕ) :
    liftEdge six e (x,y) (x,y+1)=(verticalSource six e x y,liftJoin six e (x,y+1)) := by
  simp [liftEdge]

private theorem liftEdge_reverse (six : Bool) (e : ℕ) (r t : Cell) (ne : r ≠ t) :
    liftEdge six e t r=(liftEdge six e r t).swap := by
  have pn : ¬ (r.1=t.1 ∧ r.2=t.2) := fun h => ne (Prod.ext h.1 h.2)
  unfold liftEdge
  split_ifs <;> first | rfl | omega

private theorem grid_edge_cases {P : Cell → Cell → Prop}
    (h : ∀ x y, P (x,y) (x+1,y)) (hr : ∀ x y, P (x+1,y) (x,y))
    (v : ∀ x y, P (x,y) (x,y+1)) (vr : ∀ x y, P (x,y+1) (x,y))
    {p q : Cell} (adj : lattice.Adj p q) : P p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,w⟩
  change (y=w ∧ (x+1=u ∨ u+1=x)) ∨ (x=u ∧ (y+1=w ∨ w+1=y)) at adj
  rcases adj with ⟨sameY,hx|hx⟩|⟨sameX,hy|hy⟩
  · subst w
    rw [← hx]
    exact h x y
  · subst w
    rw [← hx]
    exact hr u y
  · subst u
    rw [← hy]
    exact v x y
  · subst u
    rw [← hy]
    exact vr x w

theorem projected_edge (six : Bool) (e : ℕ) (even : e%2=0) {p q : Cell}
    (a : p ∈ afterPatch six (joinBase six+e)) (b : q ∈ afterPatch six (joinBase six+e))
    (adj : lattice.Adj p q) (ne : projectJoin six e p ≠ projectJoin six e q) :
    lattice.Adj (projectJoin six e p) (projectJoin six e q) ∧
      (p,q)=liftEdge six e (projectJoin six e p) (projectJoin six e q) := by
  let P (p q : Cell) := p ∈ afterPatch six (joinBase six+e) →
    q ∈ afterPatch six (joinBase six+e) → projectJoin six e p ≠ projectJoin six e q →
      lattice.Adj (projectJoin six e p) (projectJoin six e q) ∧
        (p,q)=liftEdge six e (projectJoin six e p) (projectJoin six e q)
  have rev (p q : Cell) (h : P p q) : P q p := by
    intro qMem pMem different
    obtain ⟨edge,eq⟩ := h pMem qMem (Ne.symm different)
    refine ⟨edge.symm,?_⟩
    rw [liftEdge_reverse six e _ _ (Ne.symm different),← eq] <;> rfl
  have hor (x y : ℕ) : P (x,y) (x+1,y) := by
    intro pMem qMem different
    rcases horizontal_projection six e x y even pMem qMem with same|⟨u,v,first,second,up,vp⟩
    · exact False.elim (different same)
    · rw [first,second,liftEdge_h]
      exact ⟨Or.inl ⟨rfl,Or.inl rfl⟩,Prod.ext up vp⟩
  have vert (x y : ℕ) : P (x,y) (x,y+1) := by
    intro pMem qMem different
    rcases vertical_projection six e x y even pMem qMem with same|⟨u,v,first,second,up,vp⟩
    · exact False.elim (different same)
    · rw [first,second,liftEdge_v]
      exact ⟨Or.inr ⟨rfl,Or.inl rfl⟩,Prod.ext up vp⟩
  exact grid_edge_cases hor (fun _ _ => rev _ _ (hor _ _)) vert
    (fun _ _ => rev _ _ (vert _ _)) adj a b ne

theorem unique_projected_edge (six : Bool) (e : ℕ) (even : e%2=0) (r t : Cell)
    (a : r ∈ afterPatch six (joinBase six)) (b : t ∈ afterPatch six (joinBase six))
    (adj : lattice.Adj r t) :
    ∃! pq : Cell × Cell, pq.1 ∈ afterPatch six (joinBase six+e) ∧
      pq.2 ∈ afterPatch six (joinBase six+e) ∧ lattice.Adj pq.1 pq.2 ∧
      projectJoin six e pq.1=r ∧ projectJoin six e pq.2=t := by
  let witness (r t : Cell) (pq : Cell × Cell) := pq.1 ∈ afterPatch six (joinBase six+e) ∧
    pq.2 ∈ afterPatch six (joinBase six+e) ∧ lattice.Adj pq.1 pq.2 ∧
    projectJoin six e pq.1=r ∧ projectJoin six e pq.2=t
  let P (r t : Cell) := r ∈ afterPatch six (joinBase six) → t ∈ afterPatch six (joinBase six) →
    lattice.Adj r t → witness r t (liftEdge six e r t)
  have rev (r t : Cell) (h : P r t) : P t r := by
    intro tMem rMem edge
    have back : lattice.Adj r t := edge.symm
    obtain ⟨ha,hb,hc,hd,he⟩ := h rMem tMem back
    rw [liftEdge_reverse six e _ _ (SimpleGraph.Adj.ne back)]
    exact ⟨hb,ha,hc.symm,he,hd⟩
  have hor (x y : ℕ) : P (x,y) (x+1,y) := by
    intro pMem qMem _
    change witness _ _ (liftEdge six e (x,y) (x+1,y))
    rw [liftEdge_h]
    exact horizontal_lift_witness six e x y even pMem qMem
  have vert (x y : ℕ) : P (x,y) (x,y+1) := by
    intro pMem qMem _
    change witness _ _ (liftEdge six e (x,y) (x,y+1))
    rw [liftEdge_v]
    exact vertical_lift_witness six e x y even pMem qMem
  refine ⟨liftEdge six e r t,grid_edge_cases hor (fun _ _ => rev _ _ (hor _ _)) vert
    (fun _ _ => rev _ _ (vert _ _)) adj a b adj,?_⟩
  rintro ⟨p,q⟩ ⟨fineA,fineB,edge,mapA,mapB⟩
  have ne : projectJoin six e p ≠ projectJoin six e q := by
    rw [mapA,mapB]
    exact SimpleGraph.Adj.ne adj
  have pair := (projected_edge six e even fineA fineB edge ne).2
  rwa [mapA,mapB] at pair

theorem after_patch_tree (six : Bool) (e : ℕ) (even : e%2=0) :
    (lattice.induce (afterPatch six (joinBase six+e) : Set Cell)).IsTree := by
  apply tree_of_patch_projection _ (afterPatch six (joinBase six)) (projectJoin six e)
  · cases six
    · exact joinAfter3_tree
    · exact joinAfter6_tree
  · exact after_patch_maps six e even
  · exact after_patch_fiber_tree six e even
  · intro p hp q hq edge ne
    exact (projected_edge six e even hp hq edge ne).1
  · intro r hr t ht edge
    exact unique_projected_edge six e even r t hr ht edge

end GridConstruct

end

section

namespace GridConstruct

open SimpleGraph
open OMA.S_oeis_a360921 (grid)

section EvenFour

def fourKeep (n : ℕ) (x y : ℕ) : Prop :=
  if y = 0 then x ≠ 0
  else if x = 0 ∨ x + 1 = n then True
  else if y % 6 = 0 then x ≠ 1
  else if y % 6 = 3 then x + 2 ≠ n
  else if y % 6 = 1 ∨ y % 6 = 5 then x % 2 = 1
  else x % 2 = 0

instance (n x y : ℕ) : Decidable (fourKeep n x y) := by
  unfold fourKeep
  infer_instance

def fourTree (n : ℕ) : Finset Cell :=
  (board n).filter fun p => fourKeep n p.1 p.2

@[simp] theorem mem_fourTree {n x y : ℕ} : (x, y) ∈ fourTree n ↔
    x < n ∧ y < n ∧ fourKeep n x y := by
  simp only [fourTree, Finset.mem_filter, mem_board]
  tauto

def fourParent (n : ℕ) (x y : ℕ) : Cell :=
  if x = 0 then (0, y - 1)
  else if y = 0 then if x = 1 then (1, 1) else (x - 1, 0)
  else if x + 1 = n then (x, y - 1)
  else if y % 6 = 0 then (x + 1, y)
  else if y % 6 = 3 then (x - 1, y)
  else if x = 1 ∧ (y % 6 = 1 ∨ y % 6 = 5) then (0, y)
  else if x + 2 = n ∧ (y % 6 = 2 ∨ y % 6 = 4) then (n - 1, y)
  else if y % 6 = 1 ∨ y % 6 = 4 then (x, y - 1)
  else (x, y + 1)

def fourHeight (n : ℕ) (p : Cell) : ℕ :=
  let x := p.1
  let y := p.2
  if x=0 then y-1
  else if y=0 then x+1
  else if x+1=n then n+y
  else if y%6=3 then y-1+x
  else if y%6=0 then n+y+(n-1-x)
  else if x=1 ∧ (y%6=1 ∨ y%6=5) then y
  else if x+2=n ∧ (y%6=2 ∨ y%6=4) then n+y+1
  else if y%6=1 then if y=1 then x+2 else n+y+(n-1-x)
  else if y%6=2 then y+x+1
  else if y%6=4 then y-1+x
  else n+y+2+(n-1-x)

set_option maxHeartbeats 5000000 in
theorem four_parent (n x y : ℕ) (hn : n % 6 = 4) (hv : (x,y) ∈ fourTree n)
    (hr : (x,y) ≠ ((0,1) : Cell)) :
    fourParent n x y ∈ fourTree n ∧
      lattice.Adj (x,y) (fourParent n x y) ∧
      fourHeight n (fourParent n x y) < fourHeight n (x,y) := by
  simp only [mem_fourTree] at hv
  rcases hv with ⟨hx, hy, hv⟩
  have residue : y%6=0 ∨ y%6=1 ∨ y%6=2 ∨ y%6=3 ∨ y%6=4 ∨ y%6=5 := by omega
  rcases residue with h|h|h|h|h|h
  all_goals
    have up : (y+1)%6=(y%6+1)%6 := by omega
    have down : 0 < y → (y-1)%6=(y%6+5)%6 := by omega
    simp only [h, Nat.reduceAdd,Nat.reduceMod] at up down
    have sc : n%2=0 := by omega
    simp only [fourKeep, h, Nat.reduceEqDiff, or_false, true_or, false_or, or_true, if_true, if_false] at hv
    simp only [fourParent,h,Nat.reduceEqDiff,or_false,true_or,false_or,or_true,
      false_and,and_false,true_and,and_true,if_true,if_false]
    split_ifs <;> first | omega | skip
    all_goals
      simp only [mem_fourTree, lattice,fourKeep,fourHeight,h,up,down,
        Prod.fst,Prod.snd,Prod.mk.injEq,Nat.reduceEqDiff,
        or_false,true_or,false_or,or_true,false_and,and_false,true_and,and_true,if_true,if_false] at hr ⊢
      split_ifs at hv ⊢ <;>
        (try simp only [ne_eq,Prod.mk.injEq,true_and,and_true,false_and,and_false,or_false,false_or] at *) <;>
        omega

def fourOriented (n : ℕ) (p q : Cell) : Prop :=
  (p ≠ (0,1) ∧ fourParent n p.1 p.2 = q) ∨
  (q ≠ (0,1) ∧ fourParent n q.1 q.2 = p)

set_option maxHeartbeats 2000000 in
theorem four_horizontal (n x y : ℕ) (hn : n % 6 = 4)
    (hp : (x,y) ∈ fourTree n) (hq : (x+1,y) ∈ fourTree n) :
    fourOriented n (x,y) (x+1,y) := by
  simp only [mem_fourTree] at hp hq
  have hh : y % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases hy : y % 6 <;>
    simp only [fourOriented, fourParent, fourKeep, hy, Prod.fst, Prod.snd, Prod.mk.injEq,
      Nat.reduceEqDiff,reduceCtorEq,false_or,true_or,or_false,or_true,
      false_and,true_and,and_false,and_true,if_true,if_false] at hp hq ⊢ <;>
    split_ifs at hp hq ⊢ <;>
      (try simp only [ne_eq,Prod.mk.injEq,Nat.reduceEqDiff,true_and,and_true,false_and,and_false,
        or_false,false_or,or_true,true_or,not_true_eq_false,not_false_eq_true] at hp hq ⊢) <;> omega

set_option maxHeartbeats 3000000 in
theorem four_vertical (n x y : ℕ) (hn : n % 6 = 4)
    (hp : (x,y) ∈ fourTree n) (hq : (x,y+1) ∈ fourTree n) :
    fourOriented n (x,y) (x,y+1) := by
  simp only [mem_fourTree] at hp hq
  have hh : y % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases hy : y % 6
  all_goals
    have hs : (y + 1) % 6 = ((y % 6 + 1) % 6) := by omega
    simp only [hy, Nat.reduceAdd, Nat.reduceMod] at hs
    simp only [fourOriented, fourParent, fourKeep, hy, hs, Prod.fst, Prod.snd, Prod.mk.injEq,
      Nat.reduceEqDiff,reduceCtorEq,false_or,true_or,or_false,or_true,
      false_and,true_and,and_false,and_true,if_true,if_false] at hp hq ⊢
    split_ifs at hp hq ⊢ <;>
      (try simp only [ne_eq,Prod.mk.injEq,Nat.reduceEqDiff,true_and,and_true,false_and,and_false,
        or_false,false_or,or_true,true_or,not_true_eq_false,not_false_eq_true] at hp hq ⊢) <;> omega

theorem four_isTree (n : ℕ) (hn : n % 6 = 4) :
    (lattice.induce (↑(fourTree n) : Set Cell)).IsTree := by
  have hr : ((0,1) : Cell) ∈ fourTree n := by
    simp [fourKeep]
    omega
  let root : (↑(fourTree n) : Set Cell) := ⟨(0,1), hr⟩
  let parent (v : (↑(fourTree n) : Set Cell)) : (↑(fourTree n) : Set Cell) :=
    if h : v.1 = (0,1) then root
    else ⟨fourParent n v.1.1 v.1.2, (four_parent n v.1.1 v.1.2 hn v.2 h).1⟩
  refine isTree_of_parent _ root parent (fun v => fourHeight n v.1) ?_ ?_
  · intro ⟨⟨x,y⟩,hv⟩ hv'
    have hvr : (x,y) ≠ ((0,1) : Cell) := fun h => hv' (Subtype.ext h)
    simpa [parent, hvr] using (four_parent n x y hn hv hvr).2
  · intro ⟨⟨x,y⟩,hv⟩ ⟨⟨a,b⟩,hu⟩ hadj
    have hAdj : lattice.Adj (x,y) (a,b) := hadj
    change (y=b ∧ (x+1=a ∨ a+1=x)) ∨ (x=a ∧ (y+1=b ∨ b+1=y)) at hAdj
    have hadd : fourOriented n (x,y) (a,b) := by
      rcases hAdj with (⟨h, ha | ha⟩ | ⟨h, hb | hb⟩)
      · subst b
        rw [← ha] at hu ⊢
        exact four_horizontal n x y hn hv hu
      · subst b
        rw [← ha] at hv ⊢
        simpa [fourOriented, or_comm] using four_horizontal n a y hn hu hv
      · subst a
        rw [← hb] at hu ⊢
        exact four_vertical n x y hn hv hu
      · subst a
        rw [← hb] at hv ⊢
        simpa [fourOriented, or_comm] using four_vertical n x b hn hu hv
    rcases hadd with hp | hq
    · left
      exact ⟨fun h => hp.1 (congrArg Subtype.val h),
        Subtype.ext (by simpa [parent, hp.1] using hp.2)⟩
    · right
      exact ⟨fun h => hq.1 (congrArg Subtype.val h),
        Subtype.ext (by simpa [parent, hq.1] using hq.2)⟩

def narrowErasures (n y : ℕ) : Finset ℕ :=
  (Finset.range ((n - 2) / 2)).map
    ⟨fun a => 2 * a + if y % 6 = 1 ∨ y % 6 = 5 then 2 else 1, by
      intro a b h
      change 2*a + (if y%6=1 ∨ y%6=5 then 2 else 1) =
        2*b + (if y%6=1 ∨ y%6=5 then 2 else 1) at h
      omega⟩

def railErasures (n y : ℕ) : Finset ℕ :=
  {if y = 0 then 0 else if y % 6 = 0 then 1 else n - 2}

private theorem narrow_mem (n y x : ℕ) (hn : n%6=4) :
    x ∈ narrowErasures n y ↔ 1 ≤ x ∧ x+1 < n ∧
      x%2 = (if y%6=1 ∨ y%6=5 then 0 else 1) := by
  rw [narrowErasures,Finset.mem_map]
  change (∃ a ∈ Finset.range ((n-2)/2), 2*a+(if y%6=1 ∨ y%6=5 then 2 else 1)=x) ↔ _
  simp only [Finset.mem_range]
  by_cases h : y%6=1 ∨ y%6=5
  · rw [if_pos h,if_pos h]
    constructor
    · rintro ⟨a,ha,rfl⟩; omega
    · intro hh; exact ⟨(x-2)/2,by omega,by omega⟩
  · rw [if_neg h,if_neg h]
    constructor
    · rintro ⟨a,ha,rfl⟩; omega
    · intro hh; exact ⟨(x-1)/2,by omega,by omega⟩

theorem four_row_erased (n y x : ℕ) (hn : n % 6 = 4) (hy : y < n) :
    (x,y) ∈ board n \ fourTree n ↔
      x ∈ if y % 3 = 0 then railErasures n y else narrowErasures n y := by
  by_cases hy0 : y=0
  · subst y
    simp [Finset.mem_sdiff,fourKeep,railErasures]
    omega
  have residue : y%6=0 ∨ y%6=1 ∨ y%6=2 ∨ y%6=3 ∨ y%6=4 ∨ y%6=5 := by omega
  rcases residue with h|h|h|h|h|h
  all_goals
    have rail : y%3=(y%6)%3 := by omega
    simp only [h,Nat.reduceMod] at rail
    simp only [Finset.mem_sdiff,mem_board,mem_fourTree,hy,and_true,true_and,rail,
      Nat.reduceEqDiff,if_true,if_false]
    simp only [fourKeep,railErasures,narrow_mem n y x hn,hy0,h,
      Finset.mem_singleton,Nat.reduceEqDiff,true_or,false_or,or_false,if_true,if_false]
    split_ifs <;> constructor <;> intro h' <;>
      (try simp only [and_true] at h' ⊢) <;> omega

theorem four_erase_card (n : ℕ) (hn : n % 6 = 4) :
    (board n \ fourTree n).card = (n / 3 + 1) + (n - (n / 3 + 1)) * ((n - 2) / 2) := by
  classical
  have step (y : ℕ) (hy : y ∈ Finset.range n) :
      ((board n \ fourTree n).filter fun p => p.2 = y).card =
        if y % 3 = 0 then 1 else (n - 2) / 2 := by
    have hy' := Finset.mem_range.mp hy
    let mapRow : ℕ ↪ Cell := ⟨fun x => (x,y), fun _ _ h => congrArg Prod.fst h⟩
    have heq : ((board n \ fourTree n).filter fun p => p.2 = y) =
        (if y % 3 = 0 then railErasures n y else narrowErasures n y).map mapRow := by
      ext ⟨x,j⟩
      have hmap : ∀ A : Finset ℕ, (x,j) ∈ A.map mapRow ↔ x ∈ A ∧ j=y := by
        intro A
        constructor
        · intro h
          obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
          change (u,y)=(x,j) at he
          injection he with hx hj
          subst u
          exact ⟨hu,hj.symm⟩
        · rintro ⟨hx,rfl⟩
          exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
      rw [hmap,Finset.mem_filter]
      by_cases h : j = y
      · subst j
        simpa only [and_true] using four_row_erased n y x hn hy'
      · simp [h]
    rw [heq, Finset.card_map]
    split_ifs <;> simp [railErasures, narrowErasures]
  have railCount : ((Finset.range n).filter fun y => y % 3 = 0).card = n / 3 + 1 := by
    let triple : ℕ ↪ ℕ := ⟨fun y => 3*y, by
      intro a b he
      change 3*a=3*b at he
      omega⟩
    have eq : (Finset.range n).filter (fun y => y % 3 = 0) =
        (Finset.range (n / 3 + 1)).map triple := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
      change (y < n ∧ y%3=0) ↔ ∃ a, a < n/3+1 ∧ 3*a=y
      constructor
      · intro hy
        exact ⟨y / 3, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [eq, Finset.card_map, Finset.card_range]
  have narrowCount : ((Finset.range n).filter fun y => y % 3 ≠ 0).card = n - (n / 3 + 1) := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (p := fun y => y % 3 = 0)
    rw [railCount, Finset.card_range] at hc
    change n/3+1+((Finset.range n).filter fun y => y%3 ≠ 0).card=n at hc
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range n)]
  · rw [Finset.sum_congr rfl step, Finset.sum_ite]
    simp [railCount, narrowCount, Nat.mul_comm]
  · intro p hp
    exact Finset.mem_range.mpr (mem_board.mp (Finset.mem_sdiff.mp hp).1).2

theorem four_card (n : ℕ) (hn : n % 6 = 4) :
    (fourTree n).card + bound n = n^2 := by
  have small : 4 ≤ n := by omega
  have hsub : fourTree n ⊆ board n := Finset.filter_subset _ _
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [four_erase_card n hn] at hc
  simp only [board, Finset.card_product, Finset.card_range] at hc
  have h1 : n ≠ 1 := by omega
  have h013 : ¬ (3 ≤ n ∧ (n % 6 = 0 ∨ n % 6 = 2)) := by omega
  simp only [bound, h1, h013, if_false, Nat.add_zero]
  have nk : n = 6 * (n / 6) + 4 := by omega
  generalize h : n / 6 = k at nk
  subst n
  have h3 : (6*k+4)/3 = 2*k+1 := by omega
  have h2 : (6*k+4-2)/2 = 3*k+1 := by omega
  have hm : 6*k+4 - 1 = 6*k+3 := by omega
  have hn' : 6*k+4 - (2*k+1+1) = 4*k+2 := by omega
  have hd : ((6*k+3)^2+3)/3 = 12*k^2+12*k+4 := by
    have he : (6*k+3)^2+3 = (12*k^2+12*k+4)*3 := by ring
    rw [he]
    simp
  rw [h3, h2, hn'] at hc
  have count : (2*k+1+1)+(4*k+2)*(3*k+1) = 12*k^2+12*k+4 := by ring
  rw [count] at hc
  rw [hm,hd,pow_two (6*k+4)]
  exact Nat.add_comm _ _ |>.trans hc

theorem four_grid (n : ℕ) (hn : n % 6 = 4) :
    ∃ S : Finset (Fin n × Fin n), ((grid n).induce (↑S : Set _)).IsTree ∧
      S.card + bound n = n^2 := by
  have hh : fourTree n ⊆ board n := Finset.filter_subset _ _
  obtain ⟨S, ht, hc⟩ := lattice_to_grid hh (four_isTree n hn)
  exact ⟨S, ht, by rw [hc, four_card n hn]⟩

end EvenFour

end GridConstruct

end

section

theorem OMA.solution : type_of% @OMA.S_oeis_a360921.main := by
  apply GridConstruct.platform_of_after_patches
  · intro m hm odd
    have split : GridConstruct.joinBase true+(m-11)=m := by
      change 11+(m-11)=m
      omega
    have even : (m-11)%2=0 := by omega
    have tree := GridConstruct.after_patch_tree true (m-11) even
    rw [split] at tree
    exact tree
  · intro m hm odd
    have split : GridConstruct.joinBase false+(m-9)=m := by
      change 9+(m-9)=m
      omega
    have even : (m-9)%2=0 := by omega
    have tree := GridConstruct.after_patch_tree false (m-9) even
    rw [split] at tree
    exact tree
  · intro n residue
    obtain ⟨S,tree,cardinality⟩ := GridConstruct.four_grid n residue
    exact ⟨S,tree,by simpa only [GridConstruct.size_bound_at_least_two n (by omega)] using cardinality⟩

end

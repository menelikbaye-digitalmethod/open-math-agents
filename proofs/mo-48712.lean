import OMAStatements.S_mo_48712

/-!
The Heawood incidence graph of the Fano plane has girth six and diameter three.
The rational data describe a Gram factorization of a spherical embedding.
The 14 unit vectors have inner product 501/1000 on every edge, hence their
edge angle is strictly below pi/3. Positive balancing weights sum the vectors
to zero, and the triangular certificate shows that they span the full space.
The latter two facts exclude containment even in a closed hemisphere.

Original question: https://mathoverflow.net/q/48712
-/

namespace Heawood48712

open SimpleGraph

private def incident (p l : Fin 14) : Prop :=
  p.val < 7 ∧ 7 ≤ l.val ∧
    (p.val = (l.val - 7) ∨ p.val = (l.val - 7 + 1) % 7 ∨ p.val = (l.val - 7 + 3) % 7)

private instance (p l : Fin 14) : Decidable (incident p l) := by
  unfold incident
  infer_instance

/-- Incidence graph of the cyclic Fano plane, with points numbered 0–6 and lines 7–13. -/
def G : SimpleGraph (Fin 14) where
  Adj p l := incident p l ∨ incident l p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro a h; simp only [incident, or_self] at h; omega⟩

theorem adj_iff (p l : Fin 14) :
    G.Adj p l ↔
      (p.val < 7 ∧ 7 ≤ l.val ∧
        (p.val = (l.val - 7) ∨ p.val = (l.val - 7 + 1) % 7 ∨ p.val = (l.val - 7 + 3) % 7)) ∨
      (l.val < 7 ∧ 7 ≤ p.val ∧
        (l.val = (p.val - 7) ∨ l.val = (p.val - 7 + 1) % 7 ∨ l.val = (p.val - 7 + 3) % 7)) :=
  Iff.rfl

instance instDecidableAdj (p l : Fin 14) : Decidable (G.Adj p l) := by
  change Decidable (incident p l ∨ incident l p)
  infer_instance

private def coloring : G.Coloring Bool :=
  Coloring.mk (fun v => decide (v.val < 7)) <| by
    intro a b h
    rw [adj_iff] at h
    rcases h with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩
    · simp [ha, Nat.not_lt.mpr hb]
    · simp [hb, Nat.not_lt.mpr ha]

theorem colorable : G.Colorable 2 := by
  simpa using coloring.colorable

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem no_square : ∀ a b c d : Fin 14,
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b = d := by
  decide +kernel

private def sixCycle : G.Walk (0 : Fin 14) 0 :=
  .cons (v := 7) (by decide) <| .cons (v := 1) (by decide) <|
  .cons (v := 8) (by decide) <| .cons (v := 2) (by decide) <|
  .cons (v := 13) (by decide) <| .cons (v := 0) (by decide) .nil

theorem egirth : G.egirth = 6 := by
  apply le_antisymm
  · have h : sixCycle.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
      decide
    exact G.egirth_le_length h
  · apply G.le_egirth.mpr
    intro a p hp
    have he : Even p.length := (coloring.even_length_iff_congr p).mpr Iff.rfl
    have h3 := hp.three_le_length
    have h6 : 6 ≤ p.length := by
      by_contra! h
      obtain ⟨k, hk⟩ := he
      have hl : p.length = 4 := by omega
      have e (i : ℕ) (hi : i < 4) : G.Adj (p.getVert i) (p.getVert (i + 1)) :=
        p.adj_getVert_succ (by omega)
      have h40 : p.getVert 4 = p.getVert 0 := by rw [← hl]; simp
      have h02 : p.getVert 0 ≠ p.getVert 2 := by
        intro hh
        have := hp.getVert_injOn' (by simp [hl]) (by simp [hl]) hh
        omega
      have h13 : p.getVert 1 ≠ p.getVert 3 := by
        intro hh
        have := hp.getVert_injOn' (by simp [hl]) (by simp [hl]) hh
        omega
      exact h13 (no_square _ _ _ _ (e 0 (by decide)) (e 1 (by decide)) (e 2 (by decide))
        (h40 ▸ e 3 (by decide)) h02)
    exact_mod_cast h6

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem short_routes : ∀ a b : Fin 14, a = b ∨ G.Adj a b ∨
    (∃ c : Fin 14, G.Adj a c ∧ G.Adj c b) ∨
    (∃ c d : Fin 14, G.Adj a c ∧ G.Adj c d ∧ G.Adj d b) := by
  decide +kernel

private theorem ediam_upper : G.ediam ≤ 3 := by
  apply G.ediam_le_of_edist_le
  intro a b
  rcases short_routes a b with rfl | h | ⟨c, h₁, h₂⟩ | ⟨c, d, h₁, h₂, h₃⟩
  · simp
  · exact (G.edist_le (Walk.cons h Walk.nil)).trans (show (1 : ℕ∞) ≤ 3 by decide)
  · exact (G.edist_le (Walk.cons h₁ (Walk.cons h₂ Walk.nil))).trans (show (2 : ℕ∞) ≤ 3 by decide)
  · exact G.edist_le (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil)))

theorem connected : G.Connected :=
  G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide : (3 : ℕ∞) ≠ ⊤) ediam_upper)

theorem ediam : G.ediam = 3 := by
  apply le_antisymm ediam_upper
  have h : (2 : ℕ∞) < G.edist (0 : Fin 14) 8 := by
    rw [G.two_lt_edist_iff]
    refine ⟨by decide, by decide, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    have hnone : ∀ c : Fin 14, ¬ (G.Adj 0 c ∧ G.Adj 8 c) := by decide +kernel
    intro c hc
    exact hnone c (G.mem_commonNeighbors.mp hc)
  exact (ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)).mpr (h.trans_le G.edist_le_ediam)

end Heawood48712
namespace HeawoodNumeric
open scoped BigOperators

def weights : Fin 14 → ℚ := ![1, 1, 1, 1, 306, 1, 1, 256, 91, 1, 91, 1, 1, 256]

def diag : Fin 13 → ℚ := ![1, 98543780985879 / 100000000000000, 10740221265769753987 / 13686636248038750000, 587336830659542767895420801 / 859217701261580318960000000, 67106854605368442189236807764747 / 293668415329771383947710400500000, 985331806074061048532932465265216297083 / 15099042286207899492578281747068075000000, 389874290224976341034084665869076529001234241 / 19706636121481220970658649305304325941660000000, 20774886347573291995828175560950167264856125415379 / 1949371451124881705170423329345382645006171205000000, 379224702241807168246770108273413343867165504620857581 / 41549772695146583991656351121900334529712250830758000000, 99706780832549516287691183897924074992827787677011990516753 / 9480617556045179206169252706835333596679137615521439525000000, 8925330823941666750289534723459145174836323790319191810227336799 / 997067808325495162876911838979240749928277876770119905167530000000, 718793781250276108075695396999531081647621219030052842794957157438989 / 71402646591533334002316277787673161398690590322553534481818694392000000, 590912397133682242364522459745367446141775901067510246508322261973845295887 / 71879378125027610807569539699953108164762121903005284279495715743898900000000]

def entries : Fin 14 → Fin 13 → ℚ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-1206739 / 10000000, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-309043 / 2500000, 14798017678964 / 32847926995293, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-1227311 / 10000000, 3682205317057 / 32847926995293, -52141153537085570751 / 85921770126158031896, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-2409779 / 5000000, -4298722066818 / 10949308998431, -2928516246451378021 / 10740221265769753987, -407450264395614716156852776 / 587336830659542767895420801, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4685941 / 10000000, 14309647756399 / 98543780985879, 26450731359893459125 / 257765310378474095688, 453467691791324366820500669 / 1762010491978628303686262403, 1685697196280424685318890730892774 / 1006602819080526632838552116471205, 1, 0, 0, 0, 0, 0, 0, 0],
  ![-613651 / 5000000, -42604303188178 / 98543780985879, 24796191129413623217 / 64441327594618523922, 1735056772556563104280824940 / 1762010491978628303686262403, -25455498850423014591559208477111 / 1006602819080526632838552116471205, 327936868772678117786701306611357777241 / 1970663612148122097065864930530432594166, 1, 0, 0, 0, 0, 0, 0],
  ![501 / 1000, 1670000 / 2931087, -35043679137473192759 / 85921770126158031896, 262342194822957906691902761 / 587336830659542767895420801, -54199651580752040890566557395722 / 67106854605368442189236807764747, -105374918113153790817195247012536470430 / 985331806074061048532932465265216297083, -115141050681387065758356802051650026550953670 / 389874290224976341034084665869076529001234241, 1, 0, 0, 0, 0, 0],
  ![-3033077 / 5000000, 42779735388194 / 98543780985879, 38315275378620172279 / 128882655189237047844, -1138871551925532597149445890 / 1762010491978628303686262403, 1177883976116338070044596817359347 / 2013205638161053265677104232942410, 390462011893737950053054388548208186269 / 1970663612148122097065864930530432594166, -80292490061152033435199435082352690320044357 / 389874290224976341034084665869076529001234241, -5028822875624242575714172599264512153465653690039 / 20774886347573291995828175560950167264856125415379, 1, 0, 0, 0, 0],
  ![-278297 / 10000000, 5542314239613 / 10949308998431, 29874777483932652065 / 85921770126158031896, 521754774570164626586381473 / 587336830659542767895420801, 189587099602210395076604118245078 / 335534273026842210946184038823735, 1241364254844625398293452526853111312681 / 1970663612148122097065864930530432594166, 139216816255665439482750993361893856297527203 / 389874290224976341034084665869076529001234241, -2235270776214021460089828527109439014289612643283 / 20774886347573291995828175560950167264856125415379, 406744867751644478025774786403282524962023029152248786 / 1896123511209035841233850541367066719335827523104287905, 1, 0, 0, 0],
  ![-6072037 / 10000000, -5937293761927 / 10949308998431, -32344610632578499627 / 85921770126158031896, 263877780166990288115057957 / 587336830659542767895420801, 769827065897139816216674514731737 / 1342137092107368843784736155294940, 268713863767179338966176138181013853848 / 985331806074061048532932465265216297083, 19872977662225351251235747956752822101833406 / 55696327174996620147726380838439504143033463, -4981214429464979905157248380332480029515596801180 / 20774886347573291995828175560950167264856125415379, 93791292105569303609415163269897235248846838940521359 / 1264082340806023894155900360911377812890551682069525270, 27407944195374051218682973397228437896207914350592949975801 / 199413561665099032575382367795848149985655575354023981033506, 1, 0, 0],
  ![501 / 1000, -11830865870000 / 32847926995293, -21180961250912765645 / 85921770126158031896, -371239659766532725990905277 / 587336830659542767895420801, 73602985122564828656290138627306 / 67106854605368442189236807764747, 878766710065914565839935538326404529565 / 1970663612148122097065864930530432594166, -127903761521554213787685401356183152293967185 / 389874290224976341034084665869076529001234241, -96640238583380801516029966232886282702259511187 / 20774886347573291995828175560950167264856125415379, 97277888861154086946194784442235691118042326407058358 / 1896123511209035841233850541367066719335827523104287905, -24241389992624871908028588044280782395160773627361269918657 / 199413561665099032575382367795848149985655575354023981033506, 2175372909417184565632756741447452798864430197588973020233206115 / 17850661647883333500579069446918290349672647580638383620454673598, 1, 0],
  ![-279991 / 10000000, 49762123940651 / 98543780985879, 90111343273542546941 / 257765310378474095688, 1569269472073995754939146493 / 1762010491978628303686262403, 573590497884845189195359301919727 / 1006602819080526632838552116471205, 1176856115062585770847114334344806657073 / 1970663612148122097065864930530432594166, 12581979499223048781805202075679162420639271 / 55696327174996620147726380838439504143033463, -2156113636673856362639650526055301549429643197721 / 20774886347573291995828175560950167264856125415379, 461773241758374820151294756718559135011986545039239947 / 1896123511209035841233850541367066719335827523104287905, 46329662976309985061837589301709397511964559766256681414321 / 99706780832549516287691183897924074992827787677011990516753, 1997618005164976319858857982574960250367542480550552545475898659 / 17850661647883333500579069446918290349672647580638383620454673598, -327348903847090216983984179411172917979518766077125067708869335094073 / 3593968906251380540378476984997655408238106095150264213974785787194945, 1],
  ![501 / 1000, -13709274048125 / 197087561971758, 12483524334421505931725 / 16496979864222342124032, 49546966139491586886571279639 / 112768671486632211435920793792, -839739428001145750990541653277551211 / 1030761286738459272026677367266513920, -36081595774915978198101108673078906361381 / 504489884709919256848861422215790744106496, 23634377597708726221503531796860412567351027229 / 99807818297593943304725674462483591424315965696, -17199099552985047838079953615002026969943174985484 / 20774886347573291995828175560950167264856125415379, -372631093781607289760177666756616242844239900036939823899 / 970815237739026350711731477179938160299943691829395407360, -1380977209702066395845589768751387005584672063581567260870691 / 25524935893132676169648943077868563198163913645315069572288768, -101786450054497844339886683399599177179340181407264527189192775137 / 285610586366133336009265111150692645594762361290214137927274777568, -408327500300536290424311600698310311282323416134142393283239556512609 / 115007005000044177292111263519924973063619395044808454847193145190238240, -1 / 256]]

end HeawoodNumeric
namespace HeawoodNumeric
open scoped BigOperators

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem dpos : ∀ j, 0 < diag j := by decide +kernel

theorem wpos : ∀ i, 0 < weights i := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem unitDot :
    ∀ i, (∑ j : Fin 13, entries i j * entries i j * diag j) = 1 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem edgeDot :
    ∀ i h, Heawood48712.G.Adj i h →
      (∑ j : Fin 13, entries i j * entries h j * diag j) = 501 / 1000 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem kernel :
    ∀ j, (∑ i : Fin 14, weights i * entries i j) = 0 := by decide +kernel

set_option maxRecDepth 18000 in
theorem tri :
    ∀ (i : Fin 14) (j : Fin 13), i.val < j.val → entries i j = 0 := by decide +kernel

theorem triDiag : ∀ j : Fin 13, entries j.castSucc j = 1 := by decide +kernel

end HeawoodNumeric

namespace HeawoodEmbedding48712

open scoped BigOperators ENat

theorem notMainOfCert
    (G : SimpleGraph (Fin 14)) (hconn : G.Connected) (hcolor : G.Colorable 2)
    (hgirth : G.egirth = 6) (hdiam : G.ediam = 3)
    (L : Fin 14 → Fin 13 → ℚ) (D : Fin 13 → ℚ) (w : Fin 14 → ℚ)
    (hD : ∀ k, 0 < D k) (hw : ∀ i, 0 < w i)
    (hunit : ∀ i, ∑ k, L i k * L i k * D k = 1)
    (hedge : ∀ i j, G.Adj i j → ∑ k, L i k * L j k * D k = 501/1000)
    (hkernel : ∀ k, ∑ i, w i * L i k = 0)
    (htri : ∀ (i : Fin 14) (k : Fin 13), i.val < k.val → L i k = 0)
    (hdiag : ∀ i : Fin 13, L i.castSucc i = 1) :
    ¬ (type_of% @OMA.S_mo_48712.main) := by
  intro H
  classical
  let f : Fin 14 → EuclideanSpace ℝ (Fin 13) :=
    fun i => WithLp.toLp 2 (fun k => (L i k : ℝ) * Real.sqrt (D k : ℝ))
  have hf (i : Fin 14) (k : Fin 13) :
      f i k = (L i k : ℝ) * Real.sqrt (D k : ℝ) := rfl
  have hD' (k : Fin 13) : (0 : ℝ) < (D k : ℝ) := by exact_mod_cast hD k
  have hdot (u v : EuclideanSpace ℝ (Fin 13)) :
      inner ℝ u v = ∑ k, u k * v k := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hgram (i j : Fin 14) :
      inner ℝ (f i) (f j) = ∑ k, (L i k : ℝ) * (L j k : ℝ) * (D k : ℝ) := by
    rw [hdot]
    apply Finset.sum_congr rfl
    intro k _
    rw [hf, hf]
    calc
      _ = (L i k : ℝ) * (L j k : ℝ) * (Real.sqrt (D k : ℝ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hD' k).le]
  have hn (i : Fin 14) : ‖f i‖ = 1 := by
    have hs : inner ℝ (f i) (f i) = 1 := by
      rw [hgram]
      exact_mod_cast hunit i
    rw [real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (f i)]
  let t : ℝ := Real.arccos (501/1000)
  have hang i j (ha : G.Adj i j) : InnerProductGeometry.angle (f i) (f j) = t := by
    have hs : inner ℝ (f i) (f j) = 501/1000 := by
      rw [hgram]
      have hc := congrArg (fun x : ℚ => (x : ℝ)) (hedge i j ha)
      push_cast at hc
      exact hc
    simp [InnerProductGeometry.angle, hn, hs, t]
  have ht : t < Real.pi / (3 : ℕ) := by
    change Real.arccos (501/1000) < Real.pi / 3
    rw [← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 3)
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi), Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u, hu, hnonneg⟩ :=
    H (Fin 14) G hconn hcolor 3 (by simpa using hgirth) hdiam 12 f hn t hang ht
  have hw' (i : Fin 14) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
  have hzero (k : Fin 13) : ∑ i, (w i : ℝ) * (L i k : ℝ) = 0 := by
    exact_mod_cast hkernel k
  have hsum : ∑ i, (w i : ℝ) * inner ℝ u (f i) = 0 := by
    calc
      _ = ∑ i : Fin 14, ∑ k : Fin 13,
          (u k * Real.sqrt (D k : ℝ)) * ((w i : ℝ) * (L i k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hdot, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [hf]
        ring
      _ = ∑ k : Fin 13, (u k * Real.sqrt (D k : ℝ)) *
          ∑ i : Fin 14, (w i : ℝ) * (L i k : ℝ) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = 0 := by simp [hzero]
  have hortho (i : Fin 14) : inner ℝ u (f i) = 0 := by
    have hi : (w i : ℝ) * inner ℝ u (f i) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw' j).le (hnonneg j))).mp hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw' i))
  have hcoords : ∀ i : Fin 13, u i = 0 := by
    intro i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      have h := hortho i.castSucc
      rw [hdot, Finset.sum_eq_single i] at h
      · rw [hf, hdiag, Rat.cast_one, one_mul] at h
        exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (Real.sqrt_pos.2 (hD' i)))
      · intro j _ hji
        by_cases hlt : j < i
        · rw [ih j hlt, zero_mul]
        · rw [hf, htri i.castSucc j (show i.val < j.val by omega),
            Rat.cast_zero, zero_mul, mul_zero]
      · simp
  exact hu (by ext i; exact hcoords i)

end HeawoodEmbedding48712

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48712.main) :=
  HeawoodEmbedding48712.notMainOfCert Heawood48712.G Heawood48712.connected
    Heawood48712.colorable Heawood48712.egirth Heawood48712.ediam HeawoodNumeric.entries
    HeawoodNumeric.diag HeawoodNumeric.weights HeawoodNumeric.dpos HeawoodNumeric.wpos
    HeawoodNumeric.unitDot HeawoodNumeric.edgeDot HeawoodNumeric.kernel HeawoodNumeric.tri
    HeawoodNumeric.triDiag

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-!
# Prime chains below the two-adic valuation

For m = v₂(n), partition the odd exponent-one primes up to m into chains
r, 2r-1, 4r-3, ... . It suffices to bound the number of chain starts in
each of the two odd residue classes modulo 4. No count is required for
larger primes or for repeated primes. The proof uses Chebyshev's upper
bound to control the reciprocal mass of primes above m.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4
/-- A block records its least base and the reciprocal of its abundancy. -/
private structure Block where
  base : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

private def Block.weight (w : Block) : ℚ := (w.v : ℚ) / w.u
private def cap (r : ℕ) := 2^r*(r+1)
private def Block.Good (w : Block) : Prop :=
  0 < w.v ∧ w.v < w.u ∧ w.u ≤ cap w.base ∧ w.base*(w.u-w.v) ≤ 2*w.u

private theorem weight_pos {w : Block} (h : w.Good) : 0 < w.weight := by
  unfold Block.weight
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.1.trans h.2.1)

private theorem weight_lt {w : Block} (h : w.Good) : w.weight < 1 := by
  unfold Block.weight
  apply (div_lt_one (by exact_mod_cast h.1.trans h.2.1 : (0:ℚ)<w.u)).mpr
  exact_mod_cast h.2.1

private theorem weighted_loss (L : List Block) (T : ℕ)
    (hg : ∀ w ∈ L, w.Good) (hb : ∀ w ∈ L, T ≤ w.base) :
    (T : ℚ)*(1-(L.map Block.weight).prod) ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons w L ih =>
    have good := hg w (by simp)
    have tail := ih (fun x hx => hg x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
    have one := weight_lt good
    have pos := weight_pos good
    have hd : T*(w.u-w.v) ≤ 2*w.u :=
      (Nat.mul_le_mul_right _ (hb w (by simp))).trans good.2.2.2
    have huv := good.2.1.le
    have hd' : (T : ℚ)*((w.u:ℚ)-w.v) ≤ 2*w.u  := by
      have hh : (T:ℚ)*((w.u-w.v:ℕ):ℚ) ≤ 2*w.u := by exact_mod_cast hd
      simpa only [Nat.cast_sub huv] using hh
    have wu : (0:ℚ)<w.u := by exact_mod_cast good.1.trans good.2.1
    have piece : (T:ℚ)*(1-w.weight) ≤ 2 := by
      unfold Block.weight
      apply (le_of_mul_le_mul_right (a := (w.u:ℚ)) _ wu)
      field_simp
      nlinarith
    have loss := mul_le_mul_of_nonneg_left tail pos.le
    have mulLen := mul_le_mul_of_nonneg_right one.le (show (0:ℚ) ≤ 2*L.length by positivity)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [piece,loss,mulLen]


private def node (r j : ℕ) := 2^j*(r-1)+1
private def unitWeight (p : ℕ) : ℚ := (p:ℚ)/(p+1)
private def starts (P : Finset ℕ) := P.filter (fun p => (p+1)/2 ∉ P)

private lemma node_zero {r : ℕ} (hr : 1 ≤ r) : node r 0 = r := by
  simp [node]; omega
private lemma node_step (r j : ℕ) : node r (j+1)+1 = 2*node r j := by
  simp [node,pow_succ]; ring
private lemma node_inj {r : ℕ} (hr : 2 ≤ r) : StrictMono (node r) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp : 0 < 2^j*(r-1) := Nat.mul_pos (by positivity) (by omega)
  have := node_step r j
  dsimp [node] at *
  omega
private lemma fermat_stop {r : ℕ} (hr : r.Prime) (ho : r ≠ 2) : ¬ (node r (r-1)).Prime := by
  have cop := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm ho)
  have modp := Nat.ModEq.pow_card_sub_one_eq_one hr cop
  have eq := (modp.mul_right (r-1)).add_right 1
  have lo := hr.two_le
  have dvd : r ∣ node r (r-1) := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [node]
    simpa only [Nat.ModEq,one_mul,Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_self] using eq
  have gt : r < node r (r-1) := by
    rw [← node_zero (by omega : 1 ≤ r)] at ⊢
    conv_rhs => rw [node_zero (by omega : 1 ≤ r)]
    exact node_inj lo (by omega)
  intro h
  exact (Nat.ne_of_lt gt) ((Nat.prime_dvd_prime_iff_eq hr h).mp dvd)

private def chainBlock (r j : ℕ) : Block := ⟨r,2^j*(r+1),node r j⟩
private lemma chain_good {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) : (chainBlock r j).Good := by
  have hr1 : r-1+1 = r := by omega
  have hp : 0 < (2:ℕ)^j := by positivity
  have eq := congrArg ((2^j) * ·) hr1
  have eq' : 2^j*(r+1) = (2^j*(r-1)+1)+(2*2^j-1) := by
    have hh : 2*2^j-1+1=2*2^j := by omega
    nlinarith only [eq,hh]
  change 0 < 2^j*(r-1)+1 ∧ 2^j*(r-1)+1 < 2^j*(r+1) ∧ 2^j*(r+1) ≤ 2^r*(r+1) ∧ _
  refine ⟨by omega, by omega, Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj), ?_⟩
  change r*(2^j*(r+1)-(2^j*(r-1)+1)) ≤ 2*(2^j*(r+1))
  have cancel : 2^j*(r+1)-(2^j*(r-1)+1) = 2*2^j-1 := by omega
  rw [cancel]
  nlinarith only [Nat.mul_le_mul_left r (Nat.sub_le (2*2^j) 1),Nat.zero_le (2^j)]

private lemma chain_weight {r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    ∏ t ∈ Finset.range (j+1), unitWeight (node r t) = (chainBlock r j).weight := by
  induction j with
  | zero => simp [chainBlock,Block.weight,node_zero (by omega : 1 ≤ r),unitWeight]
  | succ j ih =>
    rw [Finset.prod_range_succ,ih]
    have step : (node r (j+1):ℚ)+1 = 2*(node r j:ℚ) := by exact_mod_cast node_step r j
    simp only [chainBlock, Block.weight,unitWeight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_succ]
    rw [step]
    have hpos : (0:ℚ)<node r j := by exact_mod_cast (show 0 < node r j by simp [node])
    field_simp


private theorem chain_partition (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ L : List Block, L.length ≤ (starts P).card ∧ (∀ w ∈ L, w.Good) ∧
      (L.map Block.weight).prod = ∏ p ∈ P, unitWeight p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let r := P.min' hne
      have hr : r ∈ P := P.min'_mem hne
      obtain ⟨prime,odd⟩ := hP r hr
      have lo := prime.two_le
      have minr : ∀ p ∈ P, r ≤ p := fun p hp => P.min'_le _ hp
      have stop : ∃ t, node r t ∉ P := ⟨r-1, fun h => fermat_stop prime odd (hP _ h).1⟩
      let t := Nat.find stop
      have miss : node r t ∉ P := Nat.find_spec stop
      have upper : t ≤ r-1 := Nat.find_min' stop (fun h => fermat_stop prime odd (hP _ h).1)
      have before : ∀ j < t, node r j ∈ P := fun j hj => not_not.mp (Nat.find_min stop hj)
      have root0 := node_zero (r := r) (by omega)
      have ht : 0 < t := by
        by_contra! h
        have zt : t=0 := by omega
        exact miss (by simpa only [zt,root0] using hr)
      let C := (Finset.range t).image (node r)
      have sub : C ⊆ P := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact before _ (Finset.mem_range.mp hj)
      have rootC : r ∈ C := root0 ▸ Finset.mem_image_of_mem (node r) (Finset.mem_range.mpr ht)
      let Q := P \ C
      have strict : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun h =>
        (Finset.mem_sdiff.mp (h.symm ▸ hr)).2 rootC⟩
      obtain ⟨L,len,good,prod⟩ := ih Q strict (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)
      have roots : starts Q ⊆ (starts P).erase r := by
        intro p h
        obtain ⟨hp,hn⟩ := Finset.mem_filter.mp h
        obtain ⟨hpP,hpC⟩ := Finset.mem_sdiff.mp hp
        refine Finset.mem_erase.mpr ⟨fun e => hpC (e ▸ rootC), Finset.mem_filter.mpr ⟨hpP, ?_⟩⟩
        intro hpred
        have predC : (p+1)/2 ∈ C := by
          by_contra hno
          exact hn (Finset.mem_sdiff.mpr ⟨hpred,hno⟩)
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp predC
        have step := node_step r j
        have po := Nat.odd_iff.mp ((hP _ hpP).1.odd_of_ne_two (hP _ hpP).2)
        have next : node r (j+1) = p := by omega
        have hlt := Finset.mem_range.mp hj
        by_cases hit : j+1=t
        · exact miss (by simpa [← hit,next] using hpP)
        · exact hpC (next ▸ Finset.mem_image_of_mem (node r) (Finset.mem_range.mpr (by omega : j+1<t)))
      have rstart : r ∈ starts P := Finset.mem_filter.mpr ⟨hr, fun h => by have := minr _ h; omega⟩
      let j := t-1
      have tj : t=j+1 := by dsimp [j]; omega
      have rootLen := Finset.card_le_card roots
      rw [Finset.card_erase_of_mem rstart] at rootLen
      have nonzero := Finset.card_pos.mpr (show (starts P).Nonempty from ⟨r,rstart⟩)
      have cg := chain_good (r := r) (j := j) lo (by omega)
      refine ⟨chainBlock r j :: L, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | h
        · exact cg
        · exact good _ h
      · have cw : ∏ p ∈ C, unitWeight p = (chainBlock r j).weight := by
          dsimp only [C]
          rw [Finset.prod_image (node_inj lo).injective.injOn,tj]
          exact chain_weight lo j
        simp only [List.map_cons,List.prod_cons,prod,← cw]
        exact (mul_comm _ _).trans (Finset.prod_sdiff sub)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst P
      exact ⟨[],by simp,by simp,by simp⟩
private def single (z : ℕ) : Block := ⟨z,z+1,z⟩
private lemma single_good {z : ℕ} (hz : 0 < z) : (single z).Good := by
  have hp : 1 ≤ (2:ℕ)^z := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) z)
  refine ⟨hz,Nat.lt_succ_self _,?_,?_⟩
  · change z+1 ≤ 2^z*(z+1)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (z+1) hp
  · change z*((z+1)-z) ≤ 2*(z+1)
    simp; omega


open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_primeFactors_le)

private def wt (L : List Block) := (L.map Block.weight).prod

private lemma wt_pos {L : List Block} (hg : ∀ w ∈ L, w.Good) : 0 < wt L := by
  induction L with
  | nil => simp [wt]
  | cons w L ih =>
    exact mul_pos (weight_pos (hg w (by simp))) (ih (fun x hx => hg x (by simp [hx])))

private lemma wt_le {L : List Block} (hg : ∀ w ∈ L, w.Good) : wt L ≤ 1 := by
  induction L with
  | nil => simp [wt]
  | cons w L ih =>
    have g := hg w (by simp)
    change w.weight * wt L ≤ 1
    exact (mul_le_mul_of_nonneg_left (ih (fun x hx => hg x (by simp [hx]))) (weight_pos g).le).trans
      (by simpa using (weight_lt g).le)

private lemma gap (k M : ℕ) : ∃ δ : ℚ, 0 < δ ∧ ∀ (L : List Block) (a b : ℕ),
    L.length ≤ k → (∀ w ∈ L, w.Good) → 0 < b → a ≤ M → b ≤ M →
    (a:ℚ)/b < wt L → (a:ℚ)/b + δ ≤ wt L := by
  induction k generalizing M with
  | zero =>
    refine ⟨1/(M+1),by positivity,fun L a b hk hg hb ha hm H => ?_⟩
    have emp : L=[] := List.length_eq_zero_iff.mp (by omega)
    subst L
    simp only [wt,List.map_nil,List.prod_nil] at H ⊢
    have bp : (0:ℚ)<b := by exact_mod_cast hb
    have ab : a+1 ≤ b := by exact_mod_cast (div_lt_one bp).mp H
    have diff : ((a:ℚ)+1) ≤ b := by exact_mod_cast ab
    have : (b:ℚ) ≤ M+1 := by exact_mod_cast (by omega : b ≤ M+1)
    have := (one_div_le_one_div_of_le bp this)
    linarith [(div_le_iff₀ bp).mpr (by simpa using diff : (a:ℚ)+1 ≤ 1*b),
      add_div (a:ℚ) 1 b]
  | succ k ih =>
    let T := 4*(k+1)*(M+1)
    let C := cap T
    have Cp : 0 < C := by dsimp [C,cap]; positivity
    obtain ⟨d,dp,ind⟩ := ih (M*C)
    refine ⟨min (d/C) (1/(2*((M:ℚ)+1))),lt_min (by positivity) (by positivity),?_⟩
    intro L a b hk hg hb ha hm H
    have bp : (0:ℚ)<b := by exact_mod_cast hb
    by_cases sm : ∃ w ∈ L, w.base ≤ T
    · obtain ⟨w,hw,lo⟩ := sm
      have g := hg w hw
      have uC : w.u ≤ C := g.2.2.1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lo) (by omega))
      have wp := weight_pos g
      have up : (0:ℚ)<w.u := by exact_mod_cast g.1.trans g.2.1
      have vp : (0:ℚ)<w.v := by exact_mod_cast g.1
      have fac : wt L = w.weight * wt (L.erase w) := ((List.perm_cons_erase hw).map Block.weight).prod_eq
      have conv : ((a*w.u:ℕ):ℚ)/(b*w.v:ℕ) = ((a:ℚ)/b)/w.weight := by
        dsimp only [Block.weight]; push_cast; field_simp
      have rem := ind (L.erase w) (a*w.u) (b*w.v)
        (by rw [List.length_erase_of_mem hw]; omega) (fun z hz => hg z (List.mem_of_mem_erase hz))
        (Nat.mul_pos hb g.1) (Nat.mul_le_mul ha uC) (Nat.mul_le_mul hm (g.2.1.le.trans uC))
        (by rw [conv]; exact (div_lt_iff₀ wp).mpr (by simpa [fac,mul_comm] using H))
      rw [conv] at rem
      have mul := mul_le_mul_of_nonneg_right rem wp.le
      rw [add_mul,div_mul_cancel₀ _ wp.ne'] at mul
      have low : 1/(C:ℚ) ≤ w.weight := by
        dsimp only [Block.weight]
        apply (div_le_div_iff₀ (by exact_mod_cast Cp) up).mpr
        have := Nat.mul_le_mul (show 1 ≤ w.v from g.1) uC
        simpa using (show ((1:ℚ)*w.u) ≤ w.v*C by exact_mod_cast this)
      have small := mul_le_mul_of_nonneg_left low dp.le
      rw [fac]
      linarith [min_le_left (d/(C:ℚ)) (1/(2*((M:ℚ)+1))), show d*(1/(C:ℚ))=d/C by ring]
    · have large : ∀ w ∈ L, T ≤ w.base := fun w hw => le_of_not_ge (fun h => sm ⟨w,hw,h⟩)
      have loss := weighted_loss L T hg large
      change (T:ℚ)*(1-wt L) ≤ 2*L.length at loss
      have kl : (L.length:ℚ) ≤ k+1 := by exact_mod_cast hk
      have U := wt_le hg
      have ab : a+1 ≤ b := by exact_mod_cast (div_lt_one bp).mp (H.trans_le U)
      have ab' : (a:ℚ)+1 ≤ b := by exact_mod_cast ab
      have Mpos : (0:ℚ)<(M:ℚ)+1 := by positivity
      have bm : (b:ℚ) ≤ M+1 := by exact_mod_cast (by omega : b ≤ M+1)
      have frac := one_div_le_one_div_of_le bp bm
      have frac2 : (a:ℚ)/b + 1/b ≤ 1 := by rw [← add_div]; exact (div_le_one bp).mpr ab'
      dsimp only [T] at loss
      push_cast at loss
      have kk : (0:ℚ)<k+1 := by positivity
      have bound : (2*((M:ℚ)+1))*(1-wt L) ≤ 1 := by
        apply (le_of_mul_le_mul_left (a := 2*((k:ℚ)+1)) _ (by positivity))
        nlinarith only [loss,kl]
      have bound' := (le_div_iff₀ (by positivity : 0<(2:ℚ)*(M+1))).mpr (by linarith only [bound] : (1-wt L)*(2*(M+1)) ≤ 1)
      have eq : (1:ℚ)/(M+1) = 2*(1/(2*(M+1))) := by field_simp
      linarith [min_le_right (d/(C:ℚ)) (1/(2*((M:ℚ)+1)))]

open Filter in
private theorem sparse_primes (D : ℕ) (d : 0 < D) : ∃ N : ℕ, ∀ m ≥ N,
    D * ((Nat.primesLE (D*(m+2))).card+1) ≤ m := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  obtain ⟨y,hy⟩ := eventually_atTop.1 (Real.tendsto_log_atTop.eventually_ge_atTop
    (4*(D:ℝ)^2*(Real.log 4+1)))
  obtain ⟨n,hn⟩ := exists_nat_ge (max x y)
  refine ⟨max n (2*D+2), fun m hm => ?_⟩
  let t := D*(m+2)
  have mt : m ≤ t := by dsimp [t]; nlinarith [Nat.mul_le_mul_right (m+2) d]
  have nm : n ≤ m := by omega
  have big : max x y ≤ (t:ℝ) := hn.trans (by exact_mod_cast nm.trans mt)
  have pc := hx (t:ℝ) ((le_max_left _ _).trans big)
  have lg := hy (t:ℝ) ((le_max_right _ _).trans big)
  rw [Nat.floor_natCast] at pc
  have cpos : 0 < Real.log 4+1 := by positivity
  have dr : (0:ℝ)<D := by exact_mod_cast d
  have lpos : 0 < Real.log (t:ℝ) := lt_of_lt_of_le (by positivity) lg
  have h1 := (le_div_iff₀ lpos).mp pc
  have h2 := mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ) ≤ Nat.primeCounting t)
  have h3 : 4*(D:ℝ)*(D*Nat.primeCounting t) ≤ t := by
    apply le_of_mul_le_mul_left (a := Real.log 4+1) _ cpos
    nlinarith only [h1,h2]
  have h3' : 4*D*(D*Nat.primeCounting t) ≤ D*(m+2) := by exact_mod_cast h3
  have h4 : 4*(D*Nat.primeCounting t) ≤ m+2 := by
    apply Nat.le_of_mul_le_mul_left (c := D) _ d
    nlinarith only [h3']
  rw [Nat.primesLE_card_eq_primeCounting]
  change D*(Nat.primeCounting t+1) ≤ m
  rw [Nat.mul_add, Nat.mul_one]
  omega

private lemma loss_nonneg (x : ℕ) : 0 ≤ unitWeight x := by unfold unitWeight; positivity
private lemma unit_le (x : ℕ) : unitWeight x ≤ 1 := by
  unfold unitWeight
  exact (div_le_one (by positivity)).mpr (by linarith)
private lemma unit_lt (x : ℕ) : unitWeight x < 1 := by
  unfold unitWeight
  exact (div_lt_one (by positivity)).mpr (by linarith)

private lemma product_loss (P : Finset ℕ) (f : ℕ → ℕ) :
    1 - ∏ p ∈ P, unitWeight (f p) ≤ ∑ p ∈ P, (1/((f p:ℚ)+1)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp,Finset.sum_insert hp]
    have U : ∏ q ∈ P, unitWeight (f q) ≤ 1 := Finset.prod_le_one (fun _ _ => loss_nonneg _) (fun _ _ => unit_le _)
    have one : 1-unitWeight (f p) = 1/((f p:ℚ)+1) := by
      unfold unitWeight
      field_simp
      ring
    nlinarith only [ih,one,mul_nonneg (sub_nonneg.mpr U) (sub_nonneg.mpr (unit_le (f p)))]

private lemma sum_cut (P : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) (xp : 0<x)
    (hx : ∀ p ∈ P, x ≤ f p + 1) :
    ∑ p ∈ P, (1/((f p:ℚ)+1)) ≤ (P.card:ℚ)/x := by
  calc
    _ ≤ ∑ _ ∈ P, (1/(x:ℚ)) := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (by exact_mod_cast xp) (by exact_mod_cast hx p hp)
    _ = _ := by simp [div_eq_mul_inv]

-- Estimate the two-component and all exponent-one primes greater than m.
private lemma outer_loss (J : ℕ) (jp : 0<J) : ∃ N : ℕ, ∀ m ≥ N, ∀ (P : Finset ℕ) (f : ℕ → ℕ),
    P.card ≤ m+2 → (∀ p ∈ P, m ≤ f p) → (∀ p ∈ P, p = 2 ∨ (p.Prime ∧ f p=p)) →
    1 - ∏ p ∈ P, unitWeight (f p) ≤ 1/(J:ℚ) := by
  let D := 2*J
  have dp : 0 < D := by dsimp [D]; omega
  obtain ⟨N,hN⟩ := sparse_primes D dp
  refine ⟨max N 1,fun m hm P f size lo shape => ?_⟩
  let t := D*(m+2)
  let A := P.filter (fun p => f p ≤ t)
  let B := P \ A
  have sub : A ⊆ P := Finset.filter_subset _ _
  have ac : A ⊆ insert 2 (Nat.primesLE t) := by
    intro p hp
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hp
    rcases shape p mem with rfl | ⟨prime,eq⟩
    · simp
    · exact Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨eq ▸ le,prime⟩)
  have am := hN m (by omega)
  have capA := (Finset.card_le_card ac).trans (Finset.card_insert_le ..)
  have mm : 0 < m := by omega
  have a := sum_cut A f m mm (fun p hp => (lo p (sub hp)).trans (Nat.le_succ _))
  have b := sum_cut B f t (Nat.mul_pos dp (by omega)) (fun p hp => by
    obtain ⟨pm,pa⟩ := Finset.mem_sdiff.mp hp
    have := not_le.mp (fun h => pa (Finset.mem_filter.mpr ⟨pm,h⟩))
    omega)
  have ca : D*A.card ≤ m := (Nat.mul_le_mul_left D capA).trans am
  have cb : B.card ≤ m+2 := (Finset.card_le_card (show B ⊆ P from Finset.sdiff_subset)).trans size
  have dr : (0:ℚ)<D := by exact_mod_cast dp
  have a' : (A.card:ℚ)/m ≤ 1/D := by
    apply (div_le_div_iff₀ (by exact_mod_cast mm) dr).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using ca : A.card*D ≤ 1*m)
  have b' : (B.card:ℚ)/t ≤ 1/D := by
    apply (div_le_div_iff₀ (by exact_mod_cast (Nat.mul_pos dp (by omega : 0 < m+2))) dr).mpr
    exact_mod_cast (by simpa [t,Nat.mul_comm] using Nat.mul_le_mul_left D cb : B.card*D ≤ 1*t)
  have parts := Finset.sum_sdiff sub (f := fun p => 1/((f p:ℚ)+1))
  change (∑ p ∈ B, _) + (∑ p ∈ A, _) = _ at parts
  have e : (1:ℚ)/D+1/D=1/J := by dsimp [D]; push_cast; field_simp; ring
  linarith only [product_loss P f,parts,a.trans a',b.trans b',e]

private def localPrimes (n : ℕ) := n.primeFactors.filter (fun p =>
  p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)

private lemma inverse_choice {d : ℚ} (hd : 0 < d) : ∃ J : ℕ, 0 < J ∧ 2/(J:ℚ) < d := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/d)
  have pos : 0 < (J:ℚ) := (by positivity : (0:ℚ) < 2/d).trans hJ
  exact ⟨J,by exact_mod_cast pos,(div_lt_iff₀ pos).mpr (by linarith [(div_lt_iff₀ hd).mp hJ])⟩

private theorem bound_of_starts (k : ℕ) : ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    (∀ q ∈ S, S.card ≤ q) → (starts (localPrimes n)).card ≤ k → padicValNat 2 n ≤ B := by
  obtain ⟨d,dp,g⟩ := gap k 2
  obtain ⟨J,jp,jd⟩ := inverse_choice dp
  obtain ⟨d',dp',g'⟩ := gap (k+J) 2
  obtain ⟨K,kp,kd⟩ := inverse_choice dp'
  obtain ⟨N,hN⟩ := outer_loss J jp
  obtain ⟨N',hN'⟩ := outer_loss K kp
  refine ⟨max 1 (max N N'),fun n hn S spec size count => ?_⟩
  by_contra! big
  let m := padicValNat 2 n
  let f := fun p => p^n.factorization p
  let P := localPrimes n
  let O := n.primeFactors \ (P ∪ S)
  have mp : 0 < m := by dsimp [m]; omega
  have eq2 : n.factorization 2 = m := Nat.factorization_def n Nat.prime_two
  have pm : P ⊆ n.primeFactors := Finset.filter_subset _ _
  have sm : S ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨pr,_,sq⟩ := (spec q).mp hq
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self q (by decide : 2 ≠ 0)).trans sq,hn.2.ne'⟩
  have dis : Disjoint P S := Finset.disjoint_left.mpr (by
    intro p hp hs
    have he := (Finset.mem_filter.mp hp).2.2.1
    obtain ⟨pr,_,sq⟩ := (spec p).mp hs
    have := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    omega)
  have om : O ⊆ n.primeFactors := Finset.sdiff_subset
  have twoO : 2 ∈ O := Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (eq2 ▸ mp.ne'),hn.2.ne'⟩, by
    simp only [Finset.mem_union]; intro h
    rcases h with h | h
    · exact (Finset.mem_filter.mp h).2.1 rfl
    · exact ((spec 2).mp h).2.1 rfl⟩
  have pp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (pm hp),(Finset.mem_filter.mp hp).2.1⟩
  have shape : ∀ p ∈ O, p=2 ∨ (p.Prime ∧ f p=p ∧ m < p) := by
    intro p hp
    by_cases two : p=2
    · exact Or.inl two
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pr,dvd,nz⟩ := Nat.mem_primeFactors.mp mem
    have hpos := pr.factorization_pos_of_dvd nz dvd
    have hlt : ¬ 2 ≤ n.factorization p := fun h => out (Finset.mem_union_right _ ((spec p).mpr
      ⟨pr,two,(pr.pow_dvd_iff_le_factorization nz).mpr h⟩))
    have he : n.factorization p = 1 := by omega
    exact Or.inr ⟨pr,by simp [f,he],lt_of_not_ge fun h => out
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,two,he,h⟩))⟩
  have lo : ∀ p ∈ O, m ≤ f p := by
    intro p hp
    rcases shape p hp with rfl | h
    · simp only [f,eq2]
      exact (Nat.lt_two_pow_self).le
    · simpa only [h.2.1] using h.2.2.le
  have sh : ∀ p ∈ O, p=2 ∨ p.Prime ∧ f p=p := fun p hp =>
    (shape p hp).imp_right (fun h => ⟨h.1,h.2.1⟩)
  have oc := (Finset.card_le_card om).trans (card_primeFactors_le hn)
  let V := ∏ p ∈ O, unitWeight (f p)
  let R := ∏ p ∈ S, unitWeight (f p)
  have tail := hN m (by dsimp [m]; omega) O f oc lo sh
  have tail' := hN' m (by dsimp [m]; omega) O f oc lo sh
  change 1-V ≤ 1/(J:ℚ) at tail
  change 1-V ≤ 1/(K:ℚ) at tail'
  have vp : 0 ≤ V := Finset.prod_nonneg fun _ _ => loss_nonneg _
  have vl : V < 1 := by
    have H := Finset.prod_lt_prod_of_nonempty (s := O) (g := fun _ => (1:ℚ))
      (fun p hp => show 0 < unitWeight (f p) by
        unfold unitWeight
        have hv : 0 < f p := pow_pos (Nat.prime_of_mem_primeFactors (om hp)).pos _
        positivity) (fun p _ => unit_lt (f p)) ⟨2,twoO⟩
    simpa [V] using H
  have rl : R ≤ 1 := Finset.prod_le_one (fun _ _ => loss_nonneg _) (fun _ _ => unit_le _)
  obtain ⟨L,len,good,prod⟩ := chain_partition P pp
  have lk := len.trans count
  have ep : wt L = ∏ p ∈ P, unitWeight (f p) := by
    rw [wt,prod]; apply Finset.prod_congr rfl
    intro p hp
    simp only [f,(Finset.mem_filter.mp hp).2.2.1,pow_one]
  have E : V * (wt L * R) = 1/2 := by
    rw [ep]
    dsimp only [V,R,O]
    rw [← Finset.prod_union dis,Finset.prod_sdiff (Finset.union_subset pm sm)]
    simp only [unitWeight,Finset.prod_div_distrib]
    have top : (∏ p ∈ n.primeFactors, (f p:ℚ)) = n := by exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    have bot : (∏ p ∈ n.primeFactors, ((f p:ℚ)+1)) = 2*n := by
      exact_mod_cast (show (∏ p ∈ n.primeFactors, (f p+1)) = 2*n by simpa [f,Nat.add_comm] using prod_eq_two_mul hn)
    rw [top,bot]
    have nz : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp
  have lp := wt_pos good
  have ll := wt_le good
  have rp : 0 < R := by
    apply Finset.prod_pos
    intro p hp
    have hf : 0 < f p := pow_pos ((spec p).mp hp).1.pos _
    unfold unitWeight
    positivity
  have corep := mul_pos lp rp
  have corel : wt L * R ≤ 1 := (mul_le_mul_of_nonneg_left rl lp.le).trans (by simpa using ll)
  have above : 1/2 < wt L * R := by nlinarith only [E,mul_pos (sub_pos.mpr vl) corep]
  by_cases many : J ≤ S.card
  · have sg : 0 < S.card := jp.trans_le many
    have hcut : ∀ p ∈ S, J*S.card ≤ f p+1 := by
      intro p hp
      obtain ⟨pr,_,sq⟩ := (spec p).mp hp
      have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      have hh := Nat.pow_le_pow_right pr.pos e
      have mul := Nat.mul_le_mul (many.trans (size p hp)) (size p hp)
      exact (mul.trans (by simpa [pow_two] using hh : p*p ≤ f p)).trans (Nat.le_succ _)
    have rloss := (product_loss S f).trans (sum_cut S f (J*S.card) (Nat.mul_pos jp sg) hcut)
    change 1-R ≤ (S.card:ℚ)/(J*S.card:ℕ) at rloss
    have jr : (0:ℚ)<J := by exact_mod_cast jp
    have sr : (0:ℚ)<S.card := by exact_mod_cast sg
    have rr : (S.card:ℚ)/(J*S.card:ℕ)=1/J := by push_cast; field_simp
    rw [rr] at rloss
    have sep := g L 1 2 lk good (by decide) (by decide) (by decide)
      (above.trans_le (by simpa using mul_le_mul_of_nonneg_left rl lp.le))
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at sep
    have h1 := mul_nonneg (sub_nonneg.mpr ll) (sub_nonneg.mpr rl)
    have h2 := mul_nonneg (sub_nonneg.mpr corel) (sub_nonneg.mpr vl.le)
    linarith only [sep,jd,show (2:ℚ)/J=1/J+1/J by ring,tail,rloss,show wt L - 1/2 ≤ (1-V)+(1-R) by nlinarith only [h1,h2,E]]
  · let Q := S.toList.map (fun p => single (f p))
    have qg : ∀ w ∈ Q, w.Good := by
      intro w hw
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
      exact single_good (pow_pos ((spec p).mp (Finset.mem_toList.mp hp)).1.pos _)
    have qe : wt Q = R := by
      simp [Q,R,wt,List.map_map,Function.comp_def,single,Block.weight,unitWeight,Finset.prod_map_toList]
    have full : wt (L++Q) = wt L*R := by simp [wt,List.map_append,← qe]
    have qlen : Q.length = S.card := by simp [Q]
    have len' : (L++Q).length ≤ k+J := by rw [List.length_append,qlen]; omega
    have sep := g' (L++Q) 1 2 len' (fun w hw => (List.mem_append.mp hw).elim (good w) (qg w))
      (by decide) (by decide) (by decide) (by simpa only [full,Nat.cast_one,Nat.cast_ofNat] using above)
    rw [full] at sep
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at sep
    have kr : 0 ≤ (1:ℚ)/K := by positivity
    nlinarith only [sep,kd,show (2:ℚ)/K=1/K+1/K by ring,kr,tail',E,mul_nonneg (sub_nonneg.mpr corel) (sub_nonneg.mpr vl.le)]

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)


/-- Simple prime divisors up to the two-adic valuation that are 7 modulo 12. -/
private def seven (n : ℕ) := (localPrimes n).filter (fun p => p%12=7)

/-- Starts of chains among the simple primes up to the valuation, in the class 1 modulo 12. -/
private def oneStarts (n : ℕ) := (starts (localPrimes n)).filter (fun p => p%12=1)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    (P.filter (fun p => p%12=7)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    ((P.filter (fun p => (p+1)/2 ∉ P)).filter (fun p => p%12=1)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  obtain ⟨D,bound⟩ := bound_of_starts (A+B+2)
  refine ⟨D,fun n h hn S spec large prod four three ext => ?_⟩
  have a := hA n h hn S spec large prod four three ext
  have b := hB n h hn S spec large prod four three ext
  change (seven n).card ≤ A at a
  change (oneStarts n).card ≤ B at b
  apply bound n h S spec (fun p hp => by have := (large p hp).2; omega)
  let P := localPrimes n
  let E := P.filter (fun p => p%3=2)
  have nine : ¬ 3^2 ∣ n := by
    intro d
    have mem := (spec 3).mpr ⟨by decide,by decide,d⟩
    have := (large 3 mem).1
    omega
  have unique : E.card ≤ 1 := Finset.card_le_one.mpr (by
    intro p hp q hq
    obtain ⟨ph,pr⟩ := Finset.mem_filter.mp hp
    obtain ⟨qh,qr⟩ := Finset.mem_filter.mp hq
    obtain ⟨pm,_,pe,_⟩ := Finset.mem_filter.mp ph
    obtain ⟨qm,_,qe,_⟩ := Finset.mem_filter.mp qh
    by_contra ne
    have c := collision h pm qm ne qe (by decide : Nat.Prime 3) (by decide) nine (by omega)
    exact c (by rw [pe,pow_one]; omega))
  have cover : starts P ⊆ insert 3 (E ∪ (seven n ∪ oneStarts n)) := by
    intro p hp
    obtain ⟨inP,miss⟩ := Finset.mem_filter.mp hp
    obtain ⟨pm,two,_,_⟩ := Finset.mem_filter.mp inP
    have prime := Nat.prime_of_mem_primeFactors pm
    by_cases eq : p=3
    · simp [eq]
    apply Finset.mem_insert_of_mem
    by_cases r : p%3=2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inP,r⟩)
    apply Finset.mem_union_right
    have odd := Nat.odd_iff.mp (prime.odd_of_ne_two two)
    have no : ¬ 3 ∣ p := fun d => eq ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp d).symm
    by_cases s : p%12=7
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inP,s⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,by omega⟩)
  have sz := (Finset.card_le_card cover).trans (Finset.card_insert_le ..)
  have u := Finset.card_union_le E (seven n ∪ oneStarts n)
  have v := Finset.card_union_le (seven n) (oneStarts n)
  change (starts P).card ≤ A+B+2
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4

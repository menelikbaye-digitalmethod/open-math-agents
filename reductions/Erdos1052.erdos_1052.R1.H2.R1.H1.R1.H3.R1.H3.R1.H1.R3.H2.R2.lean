import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3

/-!
A reciprocal-abundancy product with at most k unit fractions has a uniform
one-sided gap above 1/2. For a = v₂(n), the simple odd primes in the core
are cut off at D(π(D(a+2))+1). Repeated prime powers in the core have a
fixed cutoff D(D+1), independent of a. The remaining Euler factors lose
at most 5/D in total. This permits the threshold on a in each counting
hypothesis to depend on its window, while the count is uniform.
The rational gap proof is adapted from the prime-chain reduction of
Erdős 1052 by @Pixelstorm44.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2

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


private def unitWeight (p : ℕ) : ℚ := (p:ℚ)/(p+1)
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

/-- Removing one class of primes adds the bounds for the two remaining sums. -/
private lemma split_sum (P A : Finset ℕ) (s : A ⊆ P) (g : ℕ → ℚ) {a b : ℚ}
    (hA : ∑ p ∈ A, g p ≤ a) (hB : ∑ p ∈ P \ A, g p ≤ b) :
    ∑ p ∈ P, g p ≤ a+b := by
  linarith only [Finset.sum_sdiff s (f := g),hA,hB]

private lemma count_cut (P : Finset ℕ) (f : ℕ → ℕ) {k D : ℕ} (dp : 0<D) (kp : 0<k)
    (size : P.card ≤ k) (lo : ∀ p ∈ P, D*k ≤ f p+1) :
    ∑ p ∈ P, 1/((f p:ℚ)+1) ≤ 1/(D:ℚ) := by
  have h := sum_cut P f (D*k) (Nat.mul_pos dp kp) lo
  apply h.trans
  rw [Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast dp)).mpr
  have v := Nat.mul_le_mul_right D size
  exact_mod_cast (by simpa [mul_comm] using v : P.card*D ≤ 1*(D*k))

/-- Distinct repeated bases beyond D cost at most 1/D, irrespective of their number. -/
private lemma square_sum (P : Finset ℕ) (f : ℕ → ℕ) :
    ∀ D : ℕ, 0 < D → (∀ p ∈ P, D < p ∧ p^2 ≤ f p) →
    ∑ p ∈ P, 1/((f p:ℚ)+1) ≤ 1/(D:ℚ) := by
  induction P using Finset.strongInductionOn
  rename_i P ih
  intro D dp cond
  by_cases ne : P.Nonempty
  · let p := P.min' ne
    have mem : p ∈ P := P.min'_mem ne
    obtain ⟨lo,sq⟩ := cond p mem
    have tail := ih (P.erase p) (Finset.erase_ssubset mem) p (by omega) (by
      intro r hr
      obtain ⟨neq,rm⟩ := Finset.mem_erase.mp hr
      have le := P.min'_le r rm
      exact ⟨lt_of_le_of_ne le (Ne.symm neq),(cond r rm).2⟩)
    rw [← Finset.add_sum_erase P _ mem]
    have s : (p:ℚ)^2 ≤ f p := by exact_mod_cast sq
    have d : (D:ℚ)+1 ≤ p := by exact_mod_cast lo
    have pp : (0:ℚ)<p := by exact_mod_cast dp.trans lo
    have dd : (0:ℚ)<D := by exact_mod_cast dp
    have part : 1/((f p:ℚ)+1) + 1/(p:ℚ) ≤ 1/(D:ℚ) := by
      apply le_trans (b := 1/((p:ℚ)^2+1) + 1/p)
      · exact add_le_add_left (one_div_le_one_div_of_le (by positivity) (add_le_add_left s 1)) _
      · field_simp
        nlinarith only [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ (p:ℚ)^2+p+1 by positivity),pp.le]
    linarith only [part,tail]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private def window (D a : ℕ) := D*(Nat.primeCounting (D*(a+2))+1)
private def simpleSet (n D : ℕ) := n.primeFactors.filter fun p =>
  p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ window D (padicValNat 2 n)
private def repeatedSet (n T : ℕ) := n.primeFactors.filter fun p =>
  p ≠ 2 ∧ 2 ≤ n.factorization p ∧ p^n.factorization p ≤ T

private lemma exterior {n D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (dp : 0 < D) (da : D ≤ padicValNat 2 n) :
    let f := fun p => p^n.factorization p
    let core := simpleSet n D ∪ repeatedSet n (D*(D+1))
    1 - ∏ p ∈ n.primeFactors \ core, unitWeight (f p) ≤ 5/(D:ℚ) := by
  classical
  intro f core
  let a := padicValNat 2 n
  let t := D*(a+2)
  let P := n.primeFactors \ core
  let B := P.filter (· = 2)
  let U := (P \ B).filter (fun p => n.factorization p=1)
  let R := (P \ B) \ U
  let g := fun p => 1/((f p:ℚ)+1)
  have bp : B ⊆ P := Finset.filter_subset _ _
  have up : U ⊆ P \ B := Finset.filter_subset _ _
  have twoFree {p : ℕ} (h : p ∈ P \ B) : p ≠ 2 := by
    obtain ⟨pm,pb⟩ := Finset.mem_sdiff.mp h
    exact fun e => pb (Finset.mem_filter.mpr ⟨pm,e⟩)
  have bs : ∑ p ∈ B, g p ≤ 1/(D:ℚ) := by
    apply count_cut B f (k:=1) dp (by decide)
    · have sub : B ⊆ {2} := fun p h => by simpa using (Finset.mem_filter.mp h).2
      simpa using Finset.card_le_card sub
    · intro p h
      have e := (Finset.mem_filter.mp h).2
      subst p
      have eq : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
      simp only [f,eq,mul_one]
      exact da.trans (Nat.le_succ_of_le (Nat.lt_two_pow_self.le))
  have simple {p : ℕ} (h : p ∈ U) : p.Prime ∧ f p=p ∧ window D a < p := by
    obtain ⟨pm,one⟩ := Finset.mem_filter.mp h
    obtain ⟨pf,out⟩ := Finset.mem_sdiff.mp (Finset.sdiff_subset pm : p ∈ P)
    refine ⟨Nat.prime_of_mem_primeFactors pf,by simp [f,one],lt_of_not_ge fun l => ?_⟩
    exact out (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pf,twoFree pm,one,l⟩))
  have us : ∑ p ∈ U, g p ≤ 1/(D:ℚ)+1/D := by
    let V := U.filter (· ≤ t)
    apply split_sum U V (Finset.filter_subset _ _) g
    · apply count_cut V f dp (Nat.succ_pos (Nat.primeCounting t))
      · have sub : V ⊆ Nat.primesLE t := fun p h => Nat.mem_primesLE.mpr
            ⟨(Finset.mem_filter.mp h).2,(simple (Finset.mem_filter.mp h).1).1⟩
        have := Finset.card_le_card sub
        rw [Nat.primesLE_card_eq_primeCounting] at this
        omega
      · intro p h
        obtain ⟨_,eq,lo⟩ := simple (Finset.mem_filter.mp h).1
        rw [eq]
        exact lo.le.trans (Nat.le_succ _)
    · apply count_cut _ f dp (Nat.succ_pos (a+1))
      · have sub : U \ V ⊆ n.primeFactors := fun _ h => Finset.sdiff_subset
            (Finset.sdiff_subset (up (Finset.sdiff_subset h)) : _ ∈ P)
        exact (Finset.card_le_card sub).trans (card_primeFactors_le hn)
      · intro p h
        obtain ⟨pm,out⟩ := Finset.mem_sdiff.mp h
        have lo : t < p := lt_of_not_ge fun l => out (Finset.mem_filter.mpr ⟨pm,l⟩)
        rw [(simple pm).2.1]
        exact lo.le.trans (Nat.le_succ _)
  have repeated {p : ℕ} (h : p ∈ R) : p^2 ≤ f p ∧ D*(D+1) < f p := by
    obtain ⟨pm,out⟩ := Finset.mem_sdiff.mp h
    obtain ⟨pf,nc⟩ := Finset.mem_sdiff.mp (Finset.sdiff_subset pm : p ∈ P)
    obtain ⟨pr,div,nz⟩ := Nat.mem_primeFactors.mp pf
    have ep := pr.factorization_pos_of_dvd nz div
    have ne : n.factorization p ≠ 1 := fun e => out (Finset.mem_filter.mpr ⟨pm,e⟩)
    have e : 2 ≤ n.factorization p := by omega
    exact ⟨Nat.pow_le_pow_right pr.pos e,lt_of_not_ge fun le => nc
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pf,twoFree pm,e,le⟩))⟩
  have rs : ∑ p ∈ R, g p ≤ 1/(D:ℚ)+1/D := by
    let W := R.filter (· ≤ D)
    apply split_sum R W (Finset.filter_subset _ _) g
    · apply count_cut W f dp (Nat.succ_pos D)
      · have sub : W ⊆ Finset.range (D+1) := fun _ h =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
        simpa using Finset.card_le_card sub
      · intro p h
        exact (repeated (Finset.mem_filter.mp h).1).2.le.trans (Nat.le_succ _)
    · apply square_sum _ f D dp
      intro p h
      obtain ⟨pm,out⟩ := Finset.mem_sdiff.mp h
      exact ⟨lt_of_not_ge fun le => out (Finset.mem_filter.mpr ⟨pm,le⟩),(repeated pm).1⟩
  have all := split_sum P B bp g bs (split_sum (P \ B) U up g us rs)
  have loss := product_loss P f
  change 1 - ∏ p ∈ P, unitWeight (f p) ≤ _
  change (∑ p ∈ P, 1/((f p:ℚ)+1)) ≤ _ at all
  linarith only [loss,all,show (5:ℚ)/D=1/D+(1/D+1/D+(1/D+1/D)) by ring]
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_two_even pmod_one)

/-- A number congruent to 2 modulo 3 has a prime in that class to an odd power. -/
private lemma parity_prime {b : ℕ} (hb : b%3=2) :
    ∃ c ∈ b.primeFactors, c%3=2 ∧ b.factorization c % 2 = 1 := by
  by_contra! no
  have unit (p : ℕ) (m : p ∈ b.primeFactors) : p^b.factorization p % 3=1 := by
    have nz : p%3≠0 := by
      intro h
      exact (show ¬ 3 ∣ b from fun d => by have := Nat.mod_eq_zero_of_dvd d; omega)
        ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors m))
    by_cases one : p%3=1
    · exact pmod_one one
    · have two : p%3=2 := by omega
      have := no p m two
      exact pmod_two_even two (by omega)
  have h : (∏ p ∈ b.primeFactors, p^b.factorization p)%3=1 := by
    rw [Finset.prod_nat_mod,Finset.prod_congr rfl unit,Finset.prod_const_one]
    decide
  rw [prod_primeFactors_pow_self (by omega : b ≠ 0)] at h
  omega

/-- A repeated prime with odd valuation in both the binary numerator and another
odd prime's numerator. The latter base is above three and differs from the target. -/
private def SharedPrime (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1

private lemma shared_prime {n q p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (ha : padicValNat 2 n%2=0) (three : n.factorization 3=1)
    (qf : q ∈ n.primeFactors) (qe : n.factorization q=1)
    (unique : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q)
    (pf : p ∈ n.primeFactors) (p3 : p%3=1) (supplies : q ∣ 1+p^n.factorization p) :
    SharedPrime n S := by
  classical
  let b := 2^padicValNat 2 n+1
  have bm : b%3=2 := by
    have := pmod_two_even (q:=2) (by decide) ha
    dsimp [b]; omega
  obtain ⟨c,cb,c3,odd⟩ := parity_prime bm
  have cp := Nat.prime_of_mem_primeFactors cb
  have cd := Nat.dvd_of_mem_primeFactors cb
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have eq := Nat.factorization_def n Nat.prime_two
  have ap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos two
  have c2 : c≠2 := by
    rintro rfl
    have powdiv := dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right powdiv).mp cd)
  have cnd : ¬ c ∣ 2 := fun d => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d)
  let v := fun r : ℕ => (1+r^n.factorization r).factorization c
  have budget : (∑ r ∈ n.primeFactors, v r) = n.factorization c := by
    have e := congrArg (fun x : ℕ => x.factorization c) (prod_eq_two_mul hn)
    simp only [Nat.factorization_prod (fun r (_ : r ∈ n.primeFactors) => by positivity :
        ∀ r ∈ n.primeFactors, (1+r^n.factorization r) ≠ 0), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd cnd,zero_add] at e
    exact e
  have v2 : v 2=b.factorization c := by simp [v,b,eq,add_comm]
  have vpos : 0<v 2 := by rw [v2]; omega
  have lb := Finset.single_le_sum (f:=v) (fun i _ => Nat.zero_le (v i)) two
  have cn : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨cp,Nat.dvd_of_factorization_pos
    (show n.factorization c ≠ 0 by omega),hn.2.ne'⟩
  have cq : c≠q := by
    rintro rfl
    have ep := cp.factorization_pos_of_dvd (by positivity : 1+p^n.factorization p ≠ 0) supplies
    have pm : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by omega,pf⟩
    have more := Finset.single_le_sum (f:=v) (fun i _ => Nat.zero_le (v i)) pm
    change 0<v p at ep
    rw [← Finset.add_sum_erase _ _ two] at budget
    omega
  have even : n.factorization c%2=0 := by
    by_contra h
    exact cq (unique c cn c3 (by omega))
  have mem := (hS c).mpr ⟨cp,c2,(cp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have other : ∃ r ∈ n.primeFactors.erase 2, v r % 2=1 := by
    by_contra! no
    have zz : (∑ r ∈ n.primeFactors.erase 2, v r)%2=0 := by
      rw [Finset.sum_nat_mod,Finset.sum_congr rfl (fun r hr => show v r % 2=0 from by
        have := no r hr; omega),Finset.sum_const_zero]
      decide
    rw [← Finset.add_sum_erase _ _ two] at budget
    omega
  obtain ⟨r,rm,ro⟩ := other
  obtain ⟨r2,rf⟩ := Finset.mem_erase.mp rm
  have rd : c ∣ 1+r^n.factorization r := Nat.dvd_of_factorization_pos (show v r ≠ 0 by omega)
  have r3 : r≠3 := by
    rintro rfl
    rw [three] at rd
    norm_num at rd
    have h : c ∣ 2*2 := rd
    exact (cp.dvd_mul.mp h).elim cnd cnd
  have rc : r≠c := by
    rintro rfl
    have powdiv := dvd_pow_self r (by have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos rf; omega : n.factorization r ≠ 0)
    exact cp.not_dvd_one ((Nat.dvd_add_left powdiv).mp rd)
  exact ⟨c,mem,c3,even,odd,r,rf,by have := (Nat.prime_of_mem_primeFactors rf).two_le; omega,rc,ro⟩

/-- Count only simple primes congruent to one modulo three in the moving window. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1 ∧
      p ≤ D*(Nat.primeCounting (D*(padicValNat 2 n+2))+1))).card ≤ K

/-- In each fixed window, count the repeated odd prime powers once a is large. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n →
    (S.filter (fun p => p^n.factorization p ≤ D)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.H2 := by
  classical
  rintro ⟨K₁,count₁⟩ ⟨K₂,count₂⟩
  obtain ⟨δ,δpos,separate⟩ := gap (K₁+2+K₂) 2
  obtain ⟨D,hD⟩ := exists_nat_gt (5/δ)
  have dp' : (0:ℚ)<D := (by positivity : (0:ℚ)<5/δ).trans hD
  have dp : 0<D := by exact_mod_cast dp'
  have small : 5/(D:ℚ)<δ := (div_lt_iff₀ dp').mpr (by linarith [(div_lt_iff₀ δpos).mp hD])
  let T := D*(D+1)
  obtain ⟨A₁,h₁⟩ := count₁ D
  obtain ⟨A₂,h₂⟩ := count₂ T
  refine ⟨max D (max A₁ A₂),?_⟩
  intro n hn S hS hcard hbad h3 ha hw hsupply
  by_contra! big
  let a := padicValNat 2 n
  let f := fun p => p^n.factorization p
  let U := simpleSet n D
  let R := repeatedSet n T
  let C := U ∪ R
  let P := n.primeFactors \ C
  have da : D ≤ a := by dsimp [a]; omega
  have shared : SharedPrime n S := by
    obtain ⟨q,qf,_,_,qe,uq,_,_,_,_,_,p,pf,_,pd,_,p3,_⟩ := hw
    exact shared_prime hn hS ha h3 qf qe uq pf p3 pd
  have c₁ := h₁ n hn S hS hcard hbad h3 ha hw hsupply shared (by omega)
  have c₂ := h₂ n hn S hS hcard hbad h3 ha hw hsupply shared (by omega)
  obtain ⟨q,hqm,hq3,hq9,hq1,unique,rest⟩ := hw
  let U₁ := n.primeFactors.filter (fun p => p%3=1 ∧ n.factorization p=1 ∧ p ≤ window D a)
  change U₁.card ≤ K₁ at c₁
  have covers : U ⊆ insert 3 (insert q U₁) := by
    intro p h
    obtain ⟨pf,_,e,lo⟩ := Finset.mem_filter.mp h
    by_cases z : p%3=0
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors pf)).mp
          (Nat.dvd_of_mod_eq_zero z)
      simp [← eq]
    by_cases o : p%3=1
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨pf,o,e,lo⟩))
    · have eq := unique p pf (by omega) (by simp [e])
      simp [eq]
  have cu := Finset.card_le_card covers
  have cU : U.card ≤ K₁+2 := by
    have := Finset.card_insert_le 3 (insert q U₁)
    have := Finset.card_insert_le q U₁
    omega
  have cR : R.card ≤ K₂ := by
    apply le_trans (Finset.card_le_card (t:=S.filter (fun p => f p ≤ T)) ?_) c₂
    intro p hp
    obtain ⟨pf,two,expo,cut⟩ := Finset.mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors pf
    exact Finset.mem_filter.mpr ⟨(hS p).mpr ⟨pr,two,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr expo⟩,cut⟩
  have cC := (Finset.card_union_le U R).trans (Nat.add_le_add cU cR)
  have sub : C ⊆ n.primeFactors := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let w := fun p => unitWeight (f p)
  let W := ∏ p ∈ C, w p
  let V := ∏ p ∈ P, w p
  have upper : W ≤ 1 := Finset.prod_le_one (fun _ _ => loss_nonneg _) (fun _ _ => unit_le _)
  have pos (p : ℕ) (h : p ∈ n.primeFactors) : 0 < w p := by
    have fp : 0<f p := pow_pos (Nat.prime_of_mem_primeFactors h).pos _
    dsimp only [w,unitWeight]
    positivity
  have Wp : 0<W := Finset.prod_pos (fun p h => pos p (sub h))
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have two : 2 ∈ P := Finset.mem_sdiff.mpr ⟨m2,fun h => (Finset.mem_union.mp h).elim
    (fun u => (Finset.mem_filter.mp u).2.1 rfl) (fun r => (Finset.mem_filter.mp r).2.1 rfl)⟩
  have vl : V < 1 := by
    have h := Finset.prod_lt_prod_of_nonempty (s:=P) (g:=fun _ => (1:ℚ))
      (fun p hp => pos p (Finset.sdiff_subset hp)) (fun p _ => unit_lt (f p)) ⟨2,two⟩
    simpa [V,w] using h
  have exactProd : V*W=1/2 := by
    dsimp only [V,W,P]
    rw [Finset.prod_sdiff sub]
    simp only [w,unitWeight,Finset.prod_div_distrib]
    have top : (∏ p ∈ n.primeFactors, (f p:ℚ)) = n := by exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    have bot : (∏ p ∈ n.primeFactors, ((f p:ℚ)+1)) = 2*n := by
      exact_mod_cast (show (∏ p ∈ n.primeFactors, (f p+1)) = 2*n by simpa [f,Nat.add_comm] using prod_eq_two_mul hn)
    rw [top,bot]
    have nz : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp
  have above : 1/2<W := by nlinarith only [exactProd,mul_pos (sub_pos.mpr vl) Wp]
  let L := C.toList.map (fun p => single (f p))
  have good : ∀ z ∈ L, z.Good := by
    intro z h
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp h
    exact single_good (pow_pos (Nat.prime_of_mem_primeFactors (sub (Finset.mem_toList.mp pm))).pos _)
  have eq : wt L = W := by
    simp [wt,L,W,w,List.map_map,Function.comp_def,single,Block.weight,unitWeight,Finset.prod_map_toList]
  have sep := separate L 1 2 (by simpa [L,C] using cC) good (by decide) (by decide) (by decide)
    (by simpa [eq] using above)
  rw [eq] at sep
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at sep
  have tail := exterior hn dp da
  change 1-V ≤ 5/(D:ℚ) at tail
  nlinarith only [tail,small,sep,exactProd,mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr vl.le)]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2

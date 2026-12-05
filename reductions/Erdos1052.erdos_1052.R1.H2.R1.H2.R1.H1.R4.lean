import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

/-!
# Odd parts of successors in the core containing 19

Let P be the odd primes dividing n exactly once up to a = v₂(n). Write
p+1 = d(p) q(p), where d(p) is a power of two and q(p) is odd. The two
remaining questions count primes in P for which q(p) is absent, and primes
in P for which q(p) is present but d(p) > d(q(p)).

Cutting at these vertices leaves chains with nonincreasing multipliers.
The possible continuation tree from a fixed prime is finite. An infinite
ray would eventually have a constant multiplier, and iteration of its
affine recurrence would return to zero modulo the initial prime of that
tail. The loss of reciprocal abundancy along a chain starting at r is at
most 2/(r+1), independently of all multipliers.

The bounded-block gap and prime-counting tail arguments below adapt the
earlier linear-cutoff reduction by @Pixelstorm44 for the ancestor.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4

/-- The multiplier and odd part of the successor of a prime. -/
private def mult (p : ℕ) := 2 ^ padicValNat 2 (p+1)
private def pred (p : ℕ) := (p+1) / mult p

private lemma split_eq (p : ℕ) : pred p * mult p = p+1 :=
  Nat.div_mul_cancel pow_padicValNat_dvd

private def Step (p q : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ pred p = q ∧ mult p ≤ mult q

private lemma step_size {p q : ℕ} (h : Step p q) : 2*q ≤ p+1 := by
  have odd := Nat.odd_iff.mp (h.1.odd_of_ne_two h.2.1)
  have e := one_le_padicValNat_of_dvd (p := 2) (Nat.succ_ne_zero p) (by omega : 2 ∣ p+1)
  have m : 2 ≤ mult p := by simpa [mult] using (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  have eq := split_eq p
  rw [h.2.2.2.2.1] at eq
  nlinarith [Nat.mul_le_mul_left q m]

-- Along an infinite path the nonincreasing natural multipliers would stabilize.
-- The resulting affine map permutes the residues modulo the first tail prime.
private theorem step_wf : WellFounded Step := by
  classical
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  have mono : Antitone (fun i => mult (f i)) :=
    antitone_nat_of_succ_le (fun i => (h i).2.2.2.2.2)
  have ex : ∃ v, ∃ j, mult (f j) = v := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  let r := f j
  have prime : r.Prime := (h j).2.2.1
  have odd : r ≠ 2 := (h j).2.2.2.1
  let : Fact r.Prime := ⟨prime⟩
  have stable (i : ℕ) : mult (f (j+i)) = mult r := by
    apply Nat.le_antisymm (mono (Nat.le_add_right j i))
    change mult (f j) ≤ _
    rw [hj]
    exact Nat.find_min' ex ⟨j+i,rfl⟩
  have two : (2 : ZMod r) ≠ 0 := by
    intro hz
    have d : r ∣ 2 := (ZMod.natCast_eq_zero_iff (2:ℕ) r).mp (by simpa using hz)
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  let u : (ZMod r)ˣ := Units.mk0 (mult r : ZMod r) (by
    simp only [mult,Nat.cast_pow,Nat.cast_ofNat]; exact pow_ne_zero _ two)
  let perm : Equiv.Perm (ZMod r) :=
    (Units.mulLeft u).trans (Equiv.subRight (1 : ZMod r))
  have recurrence (i : ℕ) : (f (j+i+1) : ZMod r) = perm (f (j+i) : ZMod r) := by
    have eq := split_eq (f (j+i+1))
    rw [(h (j+i)).2.2.2.2.1, Nat.add_assoc j i 1, stable] at eq
    have cast := congrArg (fun t : ℕ => (t : ZMod r)) eq
    push_cast at cast
    change _ = (u : ZMod r) * _ - 1
    change _ = (mult r : ZMod r) * _ - 1
    rw [Nat.add_assoc]
    linear_combination -cast
  have iter (i : ℕ) : (f (j+i) : ZMod r) = (perm ^ i) (r : ZMod r) := by
    induction i with
    | zero => simp [r]
    | succ i ih =>
      rw [← Nat.add_assoc,recurrence,ih,pow_succ',Equiv.Perm.mul_apply]
  let t := orderOf perm
  have tp : 0 < t := orderOf_pos perm
  have hz : (f (j+t) : ZMod r) = 0 := by
    rw [iter,pow_orderOf_eq_one]; simp [r]
  have dvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have strict : StrictMono f := strictMono_nat_of_lt_succ (fun i => by
    have s := step_size (h i)
    have lo := (h i).2.2.1.two_le
    omega)
  have eq := (Nat.prime_dvd_prime_iff_eq prime (h (j+t)).2.2.1).mp dvd
  exact (strict (by omega : j < j+t)).ne eq

-- Finitely many possible successors and well-foundedness bound every reachable vertex.
private lemma reachable_bound (r : ℕ) : ∃ b : ℕ, ∀ p, Relation.ReflTransGen Step p r → p ≤ b := by
  classical
  induction r using step_wf.induction with
  | h r ih =>
    let kids := (Finset.range (r*mult r+1)).filter (fun p => Step p r)
    have covers {p} (hp : Step p r) : p ∈ kids := by
      have eq := split_eq p
      rw [hp.2.2.2.2.1] at eq
      have m := Nat.mul_le_mul_left r hp.2.2.2.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
    let b := fun p => if hp : Step p r then (ih p hp).choose else 0
    refine ⟨max r (kids.sup b), fun p path => ?_⟩
    cases path with
    | refl => exact le_max_left .. 
    | tail path last =>
      exact ((ih _ last).choose_spec _ path).trans ((show (ih _ last).choose ≤ kids.sup b by
        simpa [b,last] using (Finset.le_sup (f := b) (covers last))).trans (le_max_right ..))

private noncomputable def vertexBound (r : ℕ) := (reachable_bound r).choose

private noncomputable def cap (r : ℕ) :=
  ((Finset.range (r+1)).sup vertexBound + 2).factorial

private lemma cap_mono : Monotone cap := by
  intro r t h
  exact Nat.factorial_le (by
    exact Nat.add_le_add_right (Finset.sup_mono (f := vertexBound) (Finset.range_mono (Nat.succ_le_succ h))) 2)

private structure Block where
  base : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

private def Block.weight (w : Block) : ℚ := (w.v : ℚ) / w.u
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

private noncomputable def starts (P : Finset ℕ) :=
  P.filter fun p => pred p ∉ P ∨ mult (pred p) < mult p

private theorem extract (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (unique : ∀ p ∈ P, ∀ q ∈ P, pred p ∈ P → pred p = pred q → p=q)
    (r : ℕ) (hr : r ∈ P) : ∃ C : Finset ℕ, r ∈ C ∧ C ⊆ P ∧
    (∀ p ∈ C, r ≤ p ∧ Relation.ReflTransGen Step p r) ∧
    (∀ p ∈ P, ∀ q ∈ C, Step p q → p ∈ C) ∧
    ((r:ℚ)-1)/(r+1) ≤ ∏ p ∈ C, unitWeight p := by
  classical
  induction r using step_wf.induction with
  | h r ih =>
    have lo := (hP r hr).1.two_le
    by_cases ex : ∃ y ∈ P, Step y r
    · obtain ⟨y,hy,st⟩ := ex
      obtain ⟨D,yd,sub,reach,closed,wt⟩ := ih y st hy
      have size := step_size st
      have lt : r < y := by omega
      have fresh : r ∉ D := fun hd => (Nat.not_le_of_lt lt) (reach r hd).1
      refine ⟨insert r D,Finset.mem_insert_self ..,Finset.insert_subset hr sub,?_,?_,?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hd
        · exact ⟨le_rfl,.refl⟩
        · exact ⟨lt.le.trans (reach p hd).1,(reach p hd).2.tail st⟩
      · intro p hp q hq edge
        rcases Finset.mem_insert.mp hq with rfl | hd
        · have eq := unique p hp y hy (edge.2.2.2.2.1 ▸ hr)
            (edge.2.2.2.2.1.trans st.2.2.2.2.1.symm)
          exact Finset.mem_insert_of_mem (eq ▸ yd)
        · exact Finset.mem_insert_of_mem (closed p hp q hd edge)
      · rw [Finset.prod_insert fresh]
        have rpos : (0:ℚ)<r+1 := by positivity
        have ypos : (0:ℚ)<y+1 := by positivity
        have cmp : ((r:ℚ)-1)/(r+1) ≤ unitWeight r * (((y:ℚ)-1)/(y+1)) := by
          dsimp [unitWeight]
          rw [div_mul_div_comm]
          apply (div_le_div_iff₀ rpos (mul_pos rpos ypos)).mpr
          have sy : 2*(r:ℚ) ≤ y+1 := by exact_mod_cast size
          nlinarith only [mul_nonneg (sub_nonneg.mpr sy) rpos.le]
        exact cmp.trans (mul_le_mul_of_nonneg_left wt (by dsimp [unitWeight]; positivity))
    · refine ⟨{r},by simp,Finset.singleton_subset_iff.mpr hr,?_,?_,?_⟩
      · intro p hp
        obtain rfl := Finset.mem_singleton.mp hp
        exact ⟨le_rfl,.refl⟩
      · intro p hp q hq edge
        exact False.elim (ex ⟨p,hp,Finset.mem_singleton.mp hq ▸ edge⟩)
      · simp only [Finset.prod_singleton,unitWeight]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem chain_partition (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (unique : ∀ p ∈ P, ∀ q ∈ P, pred p ∈ P → pred p = pred q → p=q) :
    ∃ L : List Block, L.length ≤ (starts P).card ∧ (∀ w ∈ L, w.Good) ∧
      (L.map Block.weight).prod = ∏ p ∈ P, unitWeight p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let r := P.min' hne
      have hr : r ∈ P := P.min'_mem hne
      have lo := (hP r hr).1.two_le
      obtain ⟨C,rootC,sub,reach,closed,wt⟩ := extract P hP unique r hr
      let Q := P \ C
      have strict : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun h =>
        (Finset.mem_sdiff.mp (h.symm ▸ hr)).2 rootC⟩
      have qp : Q ⊆ P := Finset.sdiff_subset
      obtain ⟨L,len,good,prod⟩ := ih Q strict (fun p hp => hP p (qp hp))
        (fun p hp q hq hmem eq => unique p (qp hp) q (qp hq) (qp hmem) eq)
      have roots : starts Q ⊆ (starts P).erase r := by
        intro p h
        obtain ⟨hp,hstart⟩ := Finset.mem_filter.mp h
        have out := (Finset.mem_sdiff.mp hp).2
        refine Finset.mem_erase.mpr ⟨fun e => out (e ▸ rootC),Finset.mem_filter.mpr ⟨qp hp,?_⟩⟩
        by_contra! both
        have edge : Step p (pred p) := ⟨(hP _ (qp hp)).1,(hP _ (qp hp)).2,
          (hP _ both.1).1,(hP _ both.1).2,rfl,both.2⟩
        have notC : pred p ∉ C := fun hc => out (closed p (qp hp) _ hc edge)
        exact hstart.elim (fun hn => hn (Finset.mem_sdiff.mpr ⟨both.1,notC⟩))
          (Nat.not_lt_of_ge both.2)
      have rstart : r ∈ starts P := by
        refine Finset.mem_filter.mpr ⟨hr,?_⟩
        by_contra! h
        have s := step_size (show Step r (pred r) from
          ⟨(hP _ hr).1,(hP _ hr).2,(hP _ h.1).1,(hP _ h.1).2,rfl,h.2⟩)
        have low := P.min'_le _ h.1
        change r ≤ pred r at low
        omega
      let u := ∏ p ∈ C, (p+1)
      let v := ∏ p ∈ C, p
      let w : Block := ⟨r,u,v⟩
      have vp : 0 < v := Finset.prod_pos fun p hp => (hP _ (sub hp)).1.pos
      have up : 0 < u := Finset.prod_pos fun _ _ => Nat.succ_pos _
      have wprod : (∏ p ∈ C, unitWeight p) = w.weight := by
        simp [w,Block.weight,unitWeight,v,u,Finset.prod_div_distrib]
      have uv : v < u := Finset.prod_lt_prod_of_nonempty (fun p hp => (hP _ (sub hp)).1.pos)
          (fun p _ => Nat.lt_succ_self p) ⟨r,rootC⟩
      let T := (Finset.range (r+1)).sup vertexBound + 2
      have vr : vertexBound r ≤ (Finset.range (r+1)).sup vertexBound := Finset.le_sup
        (f := vertexBound) (Finset.mem_range.mpr (Nat.lt_succ_self r))
      have subrange : C ⊆ Finset.range T := fun p hp => Finset.mem_range.mpr (by
        have hb := (reachable_bound r).choose_spec p (reach p hp).2
        change p ≤ vertexBound r at hb
        dsimp [T]; omega)
      have uc : u ≤ cap r := by
        change _ ≤ T.factorial
        rw [Nat.factorial_eq_prod_range_add_one]
        exact Nat.le_of_dvd (Finset.prod_pos fun _ _ => Nat.succ_pos _) (Finset.prod_dvd_prod_of_subset _ _ _ subrange)
      have loss : r*(u-v) ≤ 2*u := by
        rw [wprod] at wt
        change ((r:ℚ)-1)/(r+1) ≤ (v:ℚ)/u at wt
        have b := (div_le_div_iff₀ (by positivity) (by exact_mod_cast up)).mp wt
        have c : (r:ℚ)*((u:ℚ)-v) ≤ 2*u := by
          have d : (v:ℚ) ≤ u := by exact_mod_cast uv.le
          linarith
        exact_mod_cast (show (r:ℚ)*((u-v:ℕ):ℚ) ≤ 2*u by simpa [Nat.cast_sub uv.le] using c)
      have wg : w.Good := ⟨vp,uv,uc,loss⟩
      have rootLen := Finset.card_le_card roots
      rw [Finset.card_erase_of_mem rstart] at rootLen
      have sz := Finset.card_pos.mpr (show (starts P).Nonempty from ⟨r,rstart⟩)
      refine ⟨w::L,by simp only [List.length_cons]; omega,?_,?_⟩
      · intro z hz
        exact (List.mem_cons.mp hz).elim (fun e => e ▸ wg) (good z)
      · simp only [List.map_cons,List.prod_cons,prod,← wprod]
        exact (mul_comm _ _).trans (Finset.prod_sdiff sub)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst P
      exact ⟨[],by simp,by simp,by simp⟩

private def single (z : ℕ) : Block := ⟨z,z+1,z⟩
private lemma single_good {z : ℕ} (hz : 0 < z) : (single z).Good := by
  refine ⟨hz,Nat.lt_succ_self _,?_,?_⟩
  · have v := (reachable_bound z).choose_spec z Relation.ReflTransGen.refl
    change z ≤ vertexBound z at v
    have h : vertexBound z ≤ (Finset.range (z+1)).sup vertexBound := Finset.le_sup (f := vertexBound) (Finset.mem_range.mpr (Nat.lt_succ_self z))
    exact (show z+1 ≤ (Finset.range (z+1)).sup vertexBound + 2 by omega).trans (Nat.self_le_factorial _)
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
    have Cp : 0 < C := by exact Nat.factorial_pos _
    obtain ⟨d,dp,ind⟩ := ih (M*C)
    refine ⟨min (d/C) (1/(2*((M:ℚ)+1))),lt_min (by positivity) (by positivity),?_⟩
    intro L a b hk hg hb ha hm H
    have bp : (0:ℚ)<b := by exact_mod_cast hb
    by_cases sm : ∃ w ∈ L, w.base ≤ T
    · obtain ⟨w,hw,lo⟩ := sm
      have g := hg w hw
      have uC : w.u ≤ C := g.2.2.1.trans (cap_mono lo)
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
  have unique : ∀ p ∈ P, ∀ q ∈ P, pred p ∈ P → pred p = pred q → p=q := by
    intro p hp q hq hd e
    by_contra ne
    let z := pred p
    obtain ⟨zp,z2⟩ := pp z hd
    have he : n.factorization z = 1 := (Finset.mem_filter.mp hd).2.2.1
    have ns : ¬ z^2 ∣ n := by
      intro hh
      have le := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp hh
      omega
    have dq : z ∣ q+1 := ⟨mult q,by rw [← split_eq q,← e]⟩
    have no := collision hn (pm hp) (pm hq) ne (Finset.mem_filter.mp hq).2.2.1 zp z2 ns dq
    apply no
    rw [(Finset.mem_filter.mp hp).2.2.1,pow_one]
    exact ⟨mult p,(split_eq p).symm⟩
  obtain ⟨L,len,good,prod⟩ := chain_partition P pp unique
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

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    let mult := fun p : ℕ => 2 ^ padicValNat 2 (p+1)
    let pred := fun p : ℕ => (p+1) / mult p
    (P.filter (fun p => pred p ∉ P)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    let mult := fun p : ℕ => 2 ^ padicValNat 2 (p+1)
    let pred := fun p : ℕ => (p+1) / mult p
    (P.filter (fun p => pred p ∈ P ∧ mult (pred p) < mult p)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  obtain ⟨D,bound⟩ := bound_of_starts (A+B)
  refine ⟨D,fun n h hn S spec large prod four three five seven nineteen ext => ?_⟩
  have a := hA n h hn S spec large prod four three five seven nineteen ext
  have b := hB n h hn S spec large prod four three five seven nineteen ext
  apply bound n h S spec (fun p hp => by have := (large p hp).2; omega)
  let P := localPrimes n
  let U := P.filter (fun p => pred p ∉ P)
  let V := P.filter (fun p => pred p ∈ P ∧ mult (pred p) < mult p)
  change U.card ≤ A at a
  change V.card ≤ B at b
  have sub : starts P ⊆ U ∪ V := by
    intro p hp
    obtain ⟨hp,s⟩ := Finset.mem_filter.mp hp
    by_cases m : pred p ∈ P
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,m,s.resolve_left (not_not.mpr m)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,m⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le U V).trans (Nat.add_le_add a b))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R4

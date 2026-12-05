import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2
import Mathlib

/-! Uniformly popular short parallel triples in a four-term-free integer set. -/

-- The interval comparison lemmas are from @mucoucah's reduction lower.R3.
namespace Erdos142FiniteInterval
open Asymptotics Erdos142 Filter
open scoped Topology

lemma zz8 {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma zz4 {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (zz8 hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := zz4 hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := zz4 hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [zz8 hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := zz4 hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)

end Erdos142FiniteInterval

/- A single four-free set with short parallel triples from cyclic difference multiplicities. -/

namespace Erdos142PaletteAnchor

open Erdos142 Finset Erdos142FiniteInterval

/-- A four-term modular progression in the set must have zero residue step. -/
def cyclicFree (p : ℕ) (B : Finset ℕ) : Prop :=
  ∀ a d : ℕ, (∀ i < 4, (a+i*d)%p ∈ B) → d%p=0

def zz6 (M : ℕ) (U : Finset ℕ) (h : ℕ) : Finset ℕ :=
  (range M).filter fun t => t∈U ∧ (t+h)%M∈U

def sixStarts (A : Finset ℕ) (d s : ℕ) : Finset ℕ :=
  A.filter fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A

/-- An anchor at a scale comparable to the number of complete palette blocks. -/
def AnchorFamily (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (U : Finset ℕ), 0 < M ∧ 2*p*M ≤ n ∧ n ≤ 16*p*M ∧ cyclicFree M U ∧
      ∀ h < M, c*M*((r 4 n : ℝ)/n)^(2+ε) ≤ (zz6 M U h).card

/-- Representatives are used only in the two-floor embedding into the interval. -/
def representatives {M : ℕ} (U : Finset (ZMod M)) : Finset ℕ :=
  (range M).filter fun t => (t : ZMod M) ∈ U

theorem free_representatives {M : ℕ} {U : Finset (ZMod M)}
    (H : ∀ a d : ZMod M, (∀ i : ℕ, i < 4 → a+(i:ZMod M)*d∈U) → d=0) :
    cyclicFree M (representatives U) := by
  intro a d hall
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff d M).mp
  apply H (a:ZMod M)
  intro i hi
  simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul] using (mem_filter.mp (hall i hi)).2

theorem pair_count_representatives {M : ℕ} [NeZero M] (U : Finset (ZMod M)) (h : ℕ) :
    (U.filter fun z => z+(h:ZMod M)∈U).card ≤
      (zz6 M (representatives U) h).card := by
  apply card_le_card_of_injOn (ZMod.val : ZMod M → ℕ)
  · intro z hz
    obtain ⟨hzU,hzplus⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr z.val_lt,mem_filter.mpr
      ⟨mem_range.mpr z.val_lt,by simpa only [ZMod.natCast_zmod_val] using hzU⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (NeZero.pos M)),by
        simpa only [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] using hzplus⟩⟩
  · exact (ZMod.val_injective M).injOn

/-- The finite-group form uses an ordinary intersection filter in ZMod M. -/
def ZModAnchorFamily (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (U : Finset (ZMod M)), 0 < M ∧ 2*p*M ≤ n ∧ n ≤ 16*p*M ∧
      (∀ a d : ZMod M, (∀ i : ℕ, i<4 → a+(i:ZMod M)*d∈U) → d=0) ∧
      ∀ h : ZMod M, c*M*((r 4 n : ℝ)/n)^(2+ε) ≤ (U.filter fun z => z+h∈U).card

theorem from_zmod_anchors {p : ℕ} (H : ZModAnchorFamily p) : AnchorFamily p := by
  intro ε hε
  obtain ⟨c,hc,N₀,H⟩ := H ε hε
  refine ⟨c,hc,N₀,?_⟩
  intro n hn
  obtain ⟨M,U,hM,hlo,hhi,hfree,hpairs⟩ := H n hn
  let : NeZero M := ⟨Nat.ne_of_gt hM⟩
  refine ⟨M,representatives U,hM,hlo,hhi,free_representatives hfree,?_⟩
  intro h _
  exact (hpairs (h:ZMod M)).trans (by exact_mod_cast pair_count_representatives U h)

end Erdos142PaletteAnchor

namespace Erdos142PopularTemplates

open Finset

def step (r : ℕ) : ℕ :=
  let t := min r (29-r)
  if t=0 then 1 else if t=3 then 4 else if t≤4 then 3 else if t≤12 then 1 else 2

def lanes (r : ℕ) : Finset ℕ := {0, step r, 2*step r, r, r+step r, r+2*step r}

def residues (r : ℕ) : Finset ℕ := (lanes r).image (· % 29)

theorem step_bounds (r : ℕ) : 0 < step r ∧ step r ≤ 4 := by
  unfold step
  dsimp only
  split_ifs <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem finite_residues (r a d : Fin 29) :
    (∀ i : Fin 4, (a.val+i.val*d.val)%29 ∈ residues r.val) → d.val=0 := by
  have certified : ∀ j : Fin 29, ∀ x∈residues j.val, ∀ y∈residues j.val,
      (2*y+29-x)%29∈residues j.val → (3*y+58-2*x)%29∈residues j.val → x=y := by decide
  intro H
  let x := a.val
  let y := (a.val+d.val)%29
  have hx := a.isLt
  have hd := d.isLt
  have h0 : x∈residues r.val := by
    simpa [x,Nat.mod_eq_of_lt hx] using H 0
  have h1 : y∈residues r.val := by simpa [y] using H 1
  have E2 : (2*y+29-x)%29=(a.val+2*d.val)%29 := by dsimp [x,y]; omega
  have E3 : (3*y+58-2*x)%29=(a.val+3*d.val)%29 := by dsimp [x,y]; omega
  have h2 : (2*y+29-x)%29∈residues r.val := E2 ▸ H 2
  have h3 : (3*y+58-2*x)%29∈residues r.val := E3 ▸ H 3
  have same := certified r x h0 y h1 h2 h3
  dsimp [x,y] at same
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_injective (r : Fin 29) : Set.InjOn (fun z : ℕ => z%29) (lanes r.val) := by
  have h : ∀ j : Fin 29, ∀ x ∈ lanes j.val, ∀ y ∈ lanes j.val, x%29=y%29 → x=y := by
    decide
  intro x hx y hy eq
  exact h r x hx y hy eq

theorem no_step {r a d : ℕ} (hr : r<29)
    (h : ∀ i : Fin 4, (a+i.val*d)%29 ∈ residues r) : d%29=0 := by
  apply finite_residues ⟨r,hr⟩ ⟨a%29,Nat.mod_lt _ (by decide)⟩ ⟨d%29,Nat.mod_lt _ (by decide)⟩
  intro i
  simpa [Nat.add_mod, Nat.mul_mod] using h i

end Erdos142PopularTemplates

namespace Erdos142Palette29

open scoped Classical

open Erdos142 Finset Erdos142FiniteInterval Erdos142PaletteAnchor Erdos142PopularTemplates

/-- Read five binary digits as ternary digits. -/
def label (i : Fin 29) : ℕ :=
  i.val%2 + 3*(i.val/2%2) + 9*(i.val/4%2) + 27*(i.val/8%2) + 81*(i.val/16%2)

theorem label_bound (i : Fin 29) : label i ≤ 121 := by
  unfold label
  omega

set_option maxHeartbeats 4000000 in
theorem label_free (i j k : Fin 29) (hh : label i+label k=2*label j) :
    i=j ∧ j=k := by
  have h : ∀ a b c : Fin 29, label a+label c=2*label b → a=b ∧ b=c := by decide
  exact h i j k hh

theorem digit_bound {r : Fin 29} {b : ℕ} (hb : b∈lanes r.val) : b≤36 := by
  have hs := (step_bounds r.val).2
  have hr := r.isLt
  simp only [lanes,mem_insert,mem_singleton] at hb
  omega

noncomputable def packed (M : ℕ) (U : Finset ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (30000*M)).filter fun x =>
    ∃ (r : Fin 29) (t b : ℕ), t<2*M ∧ t%M∈U ∧ b∈lanes r.val ∧
      x=1+(200*M)*label r+29*t+b

theorem packed_subset {M n : ℕ} {U : Finset ℕ} (hn : 30000*M≤ n) :
    packed M U ⊆ Icc 1 n := (filter_subset _ _).trans (Icc_subset_Icc_right hn)

theorem mem_packed {M : ℕ} {U : Finset ℕ} (r : Fin 29) {t b : ℕ} (ht : t<2*M)
    (hu : t%M∈U) (hb : b∈lanes r.val) :
    1+(200*M)*label r+29*t+b∈packed M U := by
  apply mem_filter.mpr
  have hh := Nat.mul_le_mul_left (200*M) (label_bound r)
  have hb' := digit_bound hb
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,r,t,b,ht,hu,hb,rfl⟩

theorem recover_label {Q a b c x y z : ℕ} (hx : 2*x< Q) (hy : 2*y< Q) (hz : 2*z< Q)
    (he : Q*a+x+(Q*c+z)=2*(Q*b+y)) : a+c=2*b := by
  have hQ : 0< Q := by omega
  have hsum : x+z< Q := by omega
  have eq : x+z+Q*(a+c)=2*y+Q*(2*b) := by nlinarith only [he]
  simpa only [Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hsum,
    Nat.div_eq_of_lt hy,Nat.zero_add] using congrArg (· / Q) eq

theorem packed_free {M : ℕ} {U : Finset ℕ} (hfree : cyclicFree M U) :
    ((packed M U : Finset ℕ):Set ℕ).IsAPOfLengthFree 4 := by
  apply (zz8 (by decide : 1 < 4)).mpr
  rintro ⟨a,d,hd,hall⟩
  have reps (i : Fin 4) :
      ∃ (r : Fin 29) (t b : ℕ), t<2*M ∧ t%M∈U ∧ b∈lanes r.val ∧
        a+i.val*d=1+(200*M)*label r+29*t+b :=
    (mem_filter.mp (hall i.val i.isLt : a+i.val*d∈packed M U)).2
  choose r t b ht hu hb he using reps
  have hlow (i : Fin 4) : 2*(29*t i+b i)<200*M := by
    have h := ht i
    have g := digit_bound (hb i)
    omega
  have align (i j k : Fin 4) (h : i.val+k.val=2*j.val) : r i=r j ∧ r j=r k := by
    apply label_free
    apply recover_label (hlow i) (hlow j) (hlow k)
    have hh := congrArg (·*d) h
    nlinarith only [hh,he i,he j,he k]
  have hab := align 0 1 2 (by decide)
  have hbc := align 1 2 3 (by decide)
  have hr (i : Fin 4) : r i=r 0 := by
    fin_cases i <;> simp_all
  have row (i : Fin 4) : 29*t i+b i=29*t 0+b 0+i.val*d := by
    have h := he i
    rw [hr i] at h
    have h0 := he 0
    simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero] at h0
    omega
  have dig (i : Fin 4) : b i∈lanes (r 0).val := by simpa only [hr i] using hb i
  have h29 : d%29=0 := by
    apply no_step (r 0).isLt (a:=29*t 0+b 0)
    intro i
    rw [← row i]
    have hmod : (29*t i+b i)%29=b i%29 := by omega
    rw [hmod]
    exact mem_image_of_mem (fun z : ℕ => z%29) (dig i)
  obtain ⟨e,hde⟩ := Nat.dvd_of_mod_eq_zero h29
  have carry (i : Fin 4) : 29*t i+b i=29*(t 0+i.val*e)+b 0 := by
    have hh := row i
    rw [hde] at hh
    nlinarith only [hh]
  have allrows (i : Fin 4) : t i=t 0+i.val*e := by
    have H := carry i
    have E : b i%29=b 0%29 := by omega
    have same := finite_injective (r 0) (dig i) (dig 0) E
    omega
  have hdiv : M ∣ e := Nat.dvd_of_mod_eq_zero (hfree (t 0) e (fun i hi => by
    have hh := hu (⟨i,hi⟩ : Fin 4)
    rw [allrows ⟨i,hi⟩] at hh
    exact hh))
  have hepos : 0< e := by omega
  have hstep := Nat.le_of_dvd hepos hdiv
  have endrow := allrows 3
  have hext := ht 3
  change t 3=t 0+3*e at endrow
  omega

theorem packed_six {M : ℕ} {U : Finset ℕ} (hM : 0< M) (d : ℕ) (hd : d≤29*M) :
    ∃ s : ℕ, 0< s ∧ s≤4 ∧ ∃ h< M,
      (zz6 M U h).card ≤ (sixStarts (packed M U) d s).card := by
  let r : Fin 29 := ⟨d%29,Nat.mod_lt _ (by decide)⟩
  let s := step r.val
  let q := d/29
  have heq : d=29*q+r.val := by
    simpa only [q,r,Nat.add_comm] using (Nat.mod_add_div d 29).symm
  have hq : q≤ M := by omega
  let f (t : ℕ) := 1+(200*M)*label r+29*t
  have inj : Function.Injective f := by
    intro x y he
    dsimp only [f] at he
    omega
  obtain ⟨hs,hs'⟩ := step_bounds r.val
  refine ⟨s,hs,hs',q%M,Nat.mod_lt _ hM,?_⟩
  calc
    _ = ((zz6 M U (q%M)).image f).card := (card_image_of_injective _ inj).symm
    _ ≤ _ := card_le_card ?_
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨hlt,hstart,hend⟩ := mem_filter.mp ht
  have htM := mem_range.mp hlt
  have ha : t%M∈U := by simpa only [Nat.mod_eq_of_lt htM] using hstart
  have hz : (t+q)%M∈U := by simpa only [Nat.add_mod_mod] using hend
  have left (b : ℕ) (hb : b∈lanes r.val) : f t+b∈packed M U :=
    mem_packed r (by omega) ha hb
  have right (b : ℕ) (hb : r.val+b∈lanes r.val) : f t+d+b∈packed M U := by
    have H := mem_packed r (by omega : t+q<2*M) hz hb
    have eq : f t+d+b=1+(200*M)*label r+29*(t+q)+(r.val+b) := by
      dsimp only [f]; omega
    exact eq ▸ H
  have l0 := left 0 (by simp [lanes])
  have l1 := left s (by simp [lanes,s])
  have l2 := left (2*s) (by simp [lanes,s])
  have r0 := right 0 (by simp [lanes])
  have r1 := right s (by simp [lanes,s])
  have r2 := right (2*s) (by simp [lanes,s])
  exact mem_filter.mpr ⟨by simpa using l0, l1,l2,by simpa using r0,r1,r2⟩

/-- The construction allows a scale window of almost three orders of magnitude. -/
def IntervalAnchors : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (U : Finset ℕ), 0 < M ∧ 30000*M ≤ n ∧ n ≤ 29000000*M ∧ cyclicFree M U ∧
      ∀ h < M, c*M*((r 4 n : ℝ)/n)^(2+ε) ≤ (zz6 M U h).card

/-- All finite geometry is unconditional. Only the popular-difference cyclic anchor remains. -/
theorem official_h1_of_scale (anchors : IntervalAnchors) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H1 := by
  intro ε hε
  obtain ⟨a,ha,N₀,H⟩ := anchors ε hε
  let c := min (a/29000000) (1/((N₀:ℝ)+1))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,?_⟩
  intro n hn
  let w := ((r 4 n : ℝ)/n)^(2+ε)
  have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  by_cases hlarge : N₀ ≤ n
  · obtain ⟨M,U,hM,hblock,hscale,hfree,counts⟩ := H n hlarge
    refine ⟨packed M U,packed_subset hblock,packed_free hfree,?_⟩
    intro d _ hd
    have hcut : max 1 (n/1000000)≤29*M := by omega
    obtain ⟨s,hs,hs',h,hlt,hcount⟩ := packed_six hM d (hd.trans hcut)
    refine ⟨s,hs,hs',?_⟩
    have hsR : (n:ℝ) ≤ 29000000*M := by exact_mod_cast hscale
    have hscaled : c*n ≤ a*M := calc
      _ ≤ (a/29000000)*n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (a/29000000)*(29000000*M) := mul_le_mul_of_nonneg_left hsR (by positivity)
      _ = _ := by field_simp
    have hc' : c*n*w ≤ (zz6 M U h).card :=
      (mul_le_mul_of_nonneg_right hscaled hw).trans (counts h hlt)
    have hreal : ((zz6 M U h).card:ℝ) ≤ (sixStarts (packed M U) d s).card :=
      by exact_mod_cast hcount
    change c*n*w ≤ 1+(sixStarts (packed M U) d s).card
    linarith
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · apply (zz8 (by decide : 1 < 4)).mpr
      rintro ⟨a,d,hd,hall⟩
      simpa using hall 0 (by decide)
    · intro d _ _
      refine ⟨1,by decide,by decide,?_⟩
      obtain ⟨S,hS,_,hs⟩ := zz4 (by decide : 1 < 4) n
      have rk : r 4 n ≤ n := by simpa only [← hs,Nat.card_Icc,Nat.add_sub_cancel_right] using card_le_card hS
      have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
      have hw1 : w ≤ 1 := Real.rpow_le_one (by positivity)
        ((div_le_one hnr).mpr (by exact_mod_cast rk)) (by linarith)
      have hn0 : (n:ℝ) ≤ (N₀:ℝ)+1 := by exact_mod_cast (by omega : n ≤ N₀+1)
      have hcn : c*n ≤ 1 := calc
        _ ≤ (1/((N₀:ℝ)+1))*n := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (1/((N₀:ℝ)+1))*((N₀:ℝ)+1) := mul_le_mul_of_nonneg_left hn0 (by positivity)
        _ = _ := by field_simp
      change c*n*w ≤ _
      simp only [filter_empty,card_empty,Nat.cast_zero,add_zero]
      simpa using (mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ c*(n:ℝ))).trans
        (by simpa using hcn : c*n*1 ≤ 1)

theorem official_h1_of_anchors (anchors : AnchorFamily 65537) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H1 := by
  apply official_h1_of_scale
  intro ε hε
  obtain ⟨c,hc,N₀,H⟩ := anchors ε hε
  refine ⟨c,hc,N₀,?_⟩
  intro n hn
  obtain ⟨M,U,hM,hlo,hhi,hfree,hpairs⟩ := H n hn
  exact ⟨M,U,hM,by omega,by omega,hfree,hpairs⟩

theorem official_h1_of_zmod_anchors (anchors : ZModAnchorFamily 65537) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H1 :=
  official_h1_of_anchors (from_zmod_anchors anchors)

end Erdos142Palette29

/- Independent affine fibers give a cyclic progression-free anchor with uniform shift counts. -/

namespace Erdos142FiberSampling

open Finset
open scoped BigOperators Classical

variable {I J K Ω : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Restricting a uniform assignment to an embedded set of coordinates preserves uniformity. -/
theorem uniform_restrict (e : J ↪ I) (f : (J→Ω) → ℝ) :
    (𝔼 u : I→Ω, f (fun j => u (e j))) = 𝔼 v : J→Ω, f v := by
  let R := Set.range e
  let T := {i : I // i∈R}
  let Z := {i : I // i∉R}
  let η : J ≃ T := Equiv.ofInjective e e.injective
  let π : (I→Ω) ≃ (T→Ω) × (Z→Ω) :=
    Equiv.piEquivPiSubtypeProd (fun i => i∈R) (fun _ => Ω)
  let ψ : (T→Ω) ≃ (J→Ω) := η.symm.arrowCongr (Equiv.refl Ω)
  calc
    _ = 𝔼 uv : (T→Ω) × (Z→Ω), f (ψ uv.1) := Fintype.expect_equiv π _ _ (fun _ => rfl)
    _ = 𝔼 u : T→Ω, f (ψ u) := by
      rw [←univ_product_univ,expect_product]
      simp only [Fintype.expect_const]
    _ = _ := Fintype.expect_equiv ψ _ _ (fun _ => rfl)

omit [Nonempty Ω] in
theorem independent_product (f : J → Ω → ℝ) :
    (𝔼 u : J→Ω, ∏ j, f j (u j)) = ∏ j, 𝔼 v : Ω, f j v := by
  simp only [Fintype.expect_eq_sum_div_card,←Fintype.prod_sum,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]

theorem blocks_product (e : J × K ↪ I) (f : J → (K→Ω) → ℝ) :
    (𝔼 u : I→Ω, ∏ j, f j (fun k => u (e (j,k)))) = ∏ j, 𝔼 v : K→Ω, f j v := by
  calc
    _ = 𝔼 u : J × K → Ω, ∏ j, f j (fun k => u (j,k)) :=
      uniform_restrict e (fun u => ∏ j, f j (fun k => u (j,k)))
    _ = 𝔼 u : J → K → Ω, ∏ j, f j (u j) :=
      Fintype.expect_equiv (Equiv.curry J K Ω) _ _ (fun _ => rfl)
    _ = _ := independent_product f

theorem exp_penalty {x : ℝ} (hx : 0≤ x) (h₁ : x≤1) : Real.exp (-x)≤1-x/2 := by
  have he := Real.add_one_le_exp x
  rw [Real.exp_neg]
  calc
    _ ≤ 1/(1+x) := by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
    _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hx (sub_nonneg.mpr h₁)])

theorem zzA (e : J × K ↪ I) (Y : J → (K→Ω) → ℝ)
    (hY : ∀ j v, Y j v∈Set.Icc (0:ℝ) 1) :
    (𝔼 u : I→Ω, Real.exp (-(∑ j, Y j (fun k => u (e (j,k)))))) ≤
      Real.exp (-(∑ j, 𝔼 v : K→Ω, Y j v)/2) := by
  have each (j : J) : (𝔼 v : K→Ω, Real.exp (-Y j v)) ≤ Real.exp (-(𝔼 v : K→Ω, Y j v)/2) := by
    calc
      _ ≤ (𝔼 v : K→Ω, (1-Y j v/2)) := expect_le_expect (fun v _ => exp_penalty (hY j v).1 (hY j v).2)
      _ = 1-(𝔼 v : K→Ω, Y j v)/2 := by
        rw [expect_sub_distrib,Fintype.expect_const]
        simp only [div_eq_mul_inv]
        exact congrArg (fun z : ℝ => 1-z) (Finset.expect_mul univ (Y j) (2:ℝ)⁻¹).symm
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(𝔼 v : K→Ω, Y j v)/2)]
  calc
    _ = 𝔼 u : I→Ω, ∏ j, Real.exp (-Y j (fun k => u (e (j,k)))) := by
      apply Finset.expect_congr rfl
      intro u _
      rw [←Real.exp_sum,Finset.sum_neg_distrib]
    _ = ∏ j, 𝔼 v : K→Ω, Real.exp (-Y j v) := blocks_product e (fun j v => Real.exp (-Y j v))
    _ ≤ ∏ j, Real.exp (-(𝔼 v : K→Ω, Y j v)/2) :=
      Finset.prod_le_prod
        (fun (j : J) _ => Finset.expect_nonneg (fun (v : K→Ω) _ => (Real.exp_pos (-Y j v)).le))
        (fun j _ => each j)
    _ = _ := by
      simp only [←Real.exp_sum,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_neg_distrib]

/-- A union bound for a family of finite Laplace-transform estimates. -/
theorem laplace_union {D X : Type*} [Fintype D] [Fintype X] [Nonempty X]
    (Z : X→D→ℝ) (m : D→ℝ)
    (hLap : ∀ h, (𝔼 u : X, Real.exp (-Z u h))≤ Real.exp (-m h/2))
    (hbudget : ∑ h, Real.exp (-m h/4)<1) :
    ∃ u : X, ∀ h, m h/4 ≤ Z u h := by
  let W (u : X) (h : D) := Real.exp (m h/4-Z u h)
  have hsingle (h : D) : (𝔼 u : X, W u h) ≤ Real.exp (-m h/4) := by
    calc
      _ = Real.exp (m h/4)*(𝔼 u : X, Real.exp (-Z u h)) := by
        simp only [W,sub_eq_add_neg,Real.exp_add,←Finset.mul_expect]
      _ ≤ Real.exp (m h/4)*Real.exp (-m h/2) := mul_le_mul_of_nonneg_left (hLap h) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hsum : (𝔼 u : X, ∑ h, W u h)<1 := by
    rw [expect_sum_comm]
    exact lt_of_le_of_lt (sum_le_sum (fun h _ => hsingle h)) hbudget
  obtain ⟨u,_,hu⟩ := exists_lt_of_expect_lt univ_nonempty hsum
  refine ⟨u,fun h => ?_⟩
  have pos (k : D) (_ : k∈(univ : Finset D)) : 0≤ W u k := (Real.exp_pos _).le
  have hw : W u h≤∑ k,W u k := single_le_sum pos (mem_univ h)
  have hl : Real.exp (m h/4-Z u h)< Real.exp 0 := by simpa only [Real.exp_zero] using hw.trans_lt hu
  exact le_of_lt (by linarith [Real.exp_lt_exp.mp hl] : m h/4< Z u h)

/-- The tests may have different coordinate blocks. Independence is needed only inside one test. -/
theorem simultaneous {D : Type*} [Fintype D] (J K : D → Type*)
    [∀ h, Fintype (J h)] [∀ h, Fintype (K h)]
    (e : ∀ h, J h × K h ↪ I) (Y : ∀ h, J h → (K h→Ω) → ℝ)
    (hY : ∀ h j v, Y h j v∈Set.Icc (0:ℝ) 1) (m : D→ℝ)
    (hmean : ∀ h, m h ≤ ∑ j, 𝔼 v : K h→Ω, Y h j v)
    (hbudget : ∑ h, Real.exp (-m h/4) < 1) :
    ∃ u : I→Ω, ∀ h, m h/4 ≤ ∑ j, Y h j (fun k => u (e h (j,k))) := by
  apply laplace_union _ m _ hbudget
  intro h
  apply (zzA (e h) (Y h) (hY h)).trans
  exact Real.exp_le_exp.mpr (by linarith [hmean h])

end Erdos142FiberSampling

namespace Erdos142FiberCRT

open Finset
open scoped Classical

variable {G F : Type*} [CommRing G] [Field F] [Fintype G] [Fintype F]

def free {V : Type*} [CommRing V] (k : ℕ) (T : Finset V) : Prop :=
  ∀ a d : V, (∀ i : ℕ, i< k → a+(i:V)*d∈T) → d=0

noncomputable def fiber (S : Finset F) (ab : F×F) : Finset F :=
  if ab.1=0 then ∅ else univ.filter fun z => ab.1*z+ab.2∈S

noncomputable def assembly (T : Finset G) (A : G→Finset F) : Finset (G×F) :=
  univ.filter fun w => w.1∈T ∧ w.2∈A w.1

noncomputable def starts {V : Type*} [Add V] (A B : Finset V) (h : V) : Finset V :=
  A.filter fun x => x+h∈B

theorem zz2 {V : Type*} [Add V] (A B : Finset V) (x h : V) :
    x∈starts A B h ↔ x∈A ∧ x+h∈B := by simp [starts]

theorem starts_card_le {V : Type*} [Add V] (A B : Finset V) (h : V) :
    (starts A B h).card≤ A.card := card_filter_le _ _

theorem affine_free {k : ℕ} (hk : 0< k) {S : Finset F} (hf : free k S) (ab : F×F) :
    free k (fiber S ab) := by
  intro a d hall
  by_cases h : ab.1=0
  · have h₀ := hall 0 hk
    simp [fiber,h] at h₀
  · have hm : ab.1*d=0 := hf (ab.1*a+ab.2) (ab.1*d) (fun i hi => by
      have he : ab.1*a+ab.2+(i:F)*(ab.1*d)=ab.1*(a+(i:F)*d)+ab.2 := by ring
      rw [he]
      simpa [fiber,h] using hall i hi)
    exact (mul_eq_zero.mp hm).resolve_left h

omit [CommRing G] [Field F] in
theorem zz7 (T : Finset G) (A : G→Finset F) (w : G×F) :
    w∈assembly T A ↔ w.1∈T ∧ w.2∈A w.1 := by simp [assembly]

theorem assembly_count (T : Finset G) (A : G→Finset F) (e : G) (v : F) :
    (∑ x∈starts T T e, (starts (A x) (A (x+e)) v).card) ≤
      (starts (assembly T A) (assembly T A) (e,v)).card := by
  rw [←card_sigma]
  apply card_le_card_of_injOn (fun z : (x:G) × F => (z.1,z.2))
  · rintro ⟨x,y⟩ hz
    obtain ⟨hb,hf⟩ := mem_sigma.mp hz
    obtain ⟨h₁,h₂⟩ := (zz2 ..).mp hb
    obtain ⟨h₃,h₄⟩ := (zz2 ..).mp hf
    exact (zz2 ..).mpr ⟨(zz7 ..).mpr ⟨h₁,h₃⟩,(zz7 ..).mpr ⟨h₂,h₄⟩⟩
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl

noncomputable def pull {m p : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p)) :
    Finset (ZMod (m*p)) := U.image (ZMod.chineseRemainder hc).symm

theorem pull_mem {m p : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p)) (w : ZMod (m*p)) :
    w∈pull hc U ↔ ZMod.chineseRemainder hc w∈U := by
  constructor
  · intro hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    simpa only [RingEquiv.apply_symm_apply] using hz
  · intro hw
    exact mem_image.mpr ⟨_,hw,RingEquiv.symm_apply_apply _ _⟩

theorem pull_free {m p k : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p))
    (hU : free k U) : free k (pull hc U) := by
  intro a d hall
  let φ := ZMod.chineseRemainder hc
  have H : φ d=0 := hU (φ a) (φ d) (fun i hi => by
    have hi' := (pull_mem hc U _).mp (hall i hi)
    simpa only [φ,map_add,map_mul,map_natCast] using hi')
  exact φ.injective (H.trans φ.map_zero.symm)

theorem pull_count {m p : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p)) (h : ZMod (m*p)) :
    (starts U U (ZMod.chineseRemainder hc h)).card ≤
      (starts (pull hc U) (pull hc U) h).card := by
  let φ := ZMod.chineseRemainder hc
  apply card_le_card_of_injOn φ.symm
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (zz2 ..).mp hx
    refine (zz2 ..).mpr ⟨(pull_mem hc U _).mpr ?_,(pull_mem hc U _).mpr ?_⟩
    · exact (φ.apply_symm_apply x).symm ▸ h₁
    · simpa only [map_add,φ,RingEquiv.apply_symm_apply] using h₂
  · exact φ.symm.injective.injOn

end Erdos142FiberCRT

namespace Erdos142FiberPopulation

open Finset Erdos142FiberCRT Erdos142FiberSampling
open scoped BigOperators Classical

variable {G F Ω : Type*} [CommRing G] [Field F] [Fintype G] [Fintype F] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq G]

def oneCoord (T : Finset G) : ↥T × Unit ↪ G where
  toFun z := z.1.val
  inj' := by rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ he; exact Prod.ext (Subtype.ext he) rfl

end Erdos142FiberPopulation

namespace Erdos142FiberMatching

open Finset Erdos142FiberCRT
open scoped Classical

variable {G : Type*} [CommRing G]

noncomputable def pick (T : Finset G) (h : G) : Finset G :=
  (starts T T h).filter fun x => x-h∉starts T T h

theorem pick_subset (T : Finset G) (h : G) : pick T h ⊆ starts T T h := filter_subset _ _

theorem pick_separated (T : Finset G) (h : G) {x y : G} (hx : x∈pick T h) (hy : y∈pick T h) :
    x≠y+h := by
  intro eq
  obtain ⟨_,h₁⟩ := mem_filter.mp hx
  apply h₁
  simpa only [eq,add_sub_cancel_right] using pick_subset T h hy

theorem no_three_pairs {T : Finset G} (hf : free 4 T) {x h : G} (hne : h≠0)
    (h₀ : x-h-h∈starts T T h) (h₁ : x-h∈starts T T h) (h₂ : x∈starts T T h) : False := by
  apply hne
  apply hf (x-h-h) h
  intro i hi
  interval_cases i
  · simpa only [Nat.cast_zero,zero_mul,add_zero] using ((zz2 ..).mp h₀).1
  · convert ((zz2 ..).mp h₁).1 using 1
    push_cast
    ring
  · convert ((zz2 ..).mp h₂).1 using 1
    push_cast
    ring
  · convert ((zz2 ..).mp h₂).2 using 1
    push_cast
    ring

theorem pick_count {T : Finset G} (hf : free 4 T) {h : G} (hh : h≠0) :
    (starts T T h).card ≤ 2*(pick T h).card := by
  let P := starts T T h
  let S := pick T h
  have sub : P⊆ S ∪ S.image (fun z => z+h) := by
    intro x hx
    by_cases h₁ : x-h∈P
    · have h₂ : x-h-h∉P := fun h₀ => no_three_pairs hf hh h₀ h₁ hx
      have hm : x-h∈S := mem_filter.mpr ⟨h₁,h₂⟩
      exact mem_union_right _ (mem_image.mpr ⟨x-h,hm,sub_add_cancel _ _⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h₁⟩)
  have H := (card_le_card sub).trans (card_union_le _ _)
  have hi : (S.image (fun z => z+h)).card≤ S.card := card_image_le
  change P.card≤2*S.card
  omega

end Erdos142FiberMatching

namespace Erdos142FourPopulation

open Finset Erdos142FiberCRT Erdos142FiberMatching Erdos142FiberSampling Erdos142FiberPopulation
open scoped BigOperators Classical

variable {G F Ω : Type*} [CommRing G] [Field F] [Fintype G] [Fintype F] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq G]

noncomputable def pairCoord (T : Finset G) (h : G) : ↥(pick T h) × Bool ↪ G where
  toFun z := if z.2 then z.1.val+h else z.1.val
  inj' := by
    rintro ⟨⟨x,hx⟩,b⟩ ⟨⟨y,hy⟩,c⟩ eq
    cases b <;> cases c
    · exact Prod.ext (Subtype.ext eq) rfl
    · exact (pick_separated T h hx hy eq).elim
    · exact (pick_separated T h hy hx eq.symm).elim
    · exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl

theorem simultaneous_four_fibers (T : Finset G) (hT : free 4 T) (A : Ω→Finset F)
    (s m : ℝ) (hs : 0< s)
    (hcard : ∀ a, ((A a).card : ℝ)≤ s)
    (same : ∀ v : F, m ≤ (T.card:ℝ) *
      (𝔼 a : Ω, ((starts (A a) (A a) v).card:ℝ)/s))
    (cross : ∀ e : G, e≠0 → ∀ v : F, m ≤ (((starts T T e).card:ℝ)/2) *
      (𝔼 a : Ω×Ω, ((starts (A a.1) (A a.2) v).card:ℝ)/s))
    (budget : (Fintype.card (G×F):ℝ)*Real.exp (-m/4)<1) :
    ∃ u : G→Ω, ∀ e : G, ∀ v : F,
      m*s/4 ≤ ((starts (assembly T (A ∘ u)) (assembly T (A ∘ u)) (e,v)).card:ℝ) := by
  let Y (p q : Ω) (v : F) := ((starts (A p) (A q) v).card:ℝ)/s
  have hY (a b : Ω) (v : F) : Y a b v∈Set.Icc (0:ℝ) 1 := by
    have hle : (starts (A a) (A b) v).card ≤ (A a).card := starts_card_le _ _ _
    exact ⟨div_nonneg (by positivity) hs.le,(div_le_one hs).mpr ((Nat.cast_le.mpr hle).trans (hcard a))⟩
  let Z (u : G→Ω) (d : G×F) := ∑ x∈starts T T d.1,Y (u x) (u (x+d.1)) d.2
  have hLap (d : G×F) : (𝔼 u : G→Ω, Real.exp (-Z u d)) ≤ Real.exp (-m/2) := by
    rcases d with ⟨e,v⟩
    by_cases he : e=0
    · subst e
      let f (_i : ↥T) (a : Unit→Ω) := Y (a ()) (a ()) v
      have E (i : ↥T) : (𝔼 a : Unit→Ω, f i a)=(𝔼 a : Ω,Y a a v) :=
        Fintype.expect_equiv (Equiv.funUnique Unit Ω) _ _ (fun _ => rfl)
      have hzero : starts T T 0=T := by ext x; simp [starts]
      have Hz (u : G→Ω) : Z u (0,v)=∑ j : ↥T, f j (fun k => u (oneCoord T (j,k))) := by
        change (∑ x∈starts T T 0,Y (u x) (u (x+0)) v)=∑ j : ↥T,Y (u j.val) (u j.val) v
        rw [hzero]
        simpa only [add_zero] using (T.sum_coe_sort (fun x => Y (u x) (u x) v)).symm
      have hmean : m≤∑ j : ↥T, 𝔼 a : Unit→Ω, f j a := by
        simpa only [E,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using (same v)
      simp only [Hz]
      apply (zzA (oneCoord T) f (fun j a => hY (a ()) (a ()) v)).trans
      exact Real.exp_le_exp.mpr (by linarith)
    · let R := pick T e
      let f (_i : ↥R) (a : Bool→Ω) := Y (a false) (a true) v
      have E (i : ↥R) : (𝔼 a : Bool→Ω, f i a)=(𝔼 a : Ω×Ω,Y a.1 a.2 v) :=
        Fintype.expect_equiv (Equiv.boolArrowEquivProd Ω) _ _ (fun _ => rfl)
      have Hz (u : G→Ω) : (∑ j : ↥R, f j (fun k => u (pairCoord T e (j,k))))≤ Z u (e,v) := by
        change (∑ j : ↥R,Y (u j.val) (u (j.val+e)) v)≤∑ x∈starts T T e,Y (u x) (u (x+e)) v
        rw [R.sum_coe_sort (fun x => Y (u x) (u (x+e)) v)]
        exact sum_le_sum_of_subset_of_nonneg (pick_subset T e) (fun x _ _ => (hY _ _ _).1)
      have hmean : m≤∑ j : ↥R, 𝔼 a : Bool→Ω, f j a := by
        simp only [E,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
        apply (cross e he v).trans
        have H : ((starts T T e).card:ℝ)≤2*(R.card:ℝ) := by exact_mod_cast pick_count hT he
        exact mul_le_mul_of_nonneg_right (by linarith) (expect_nonneg (fun a _ => (hY a.1 a.2 v).1))
      calc
        _ ≤ 𝔼 u : G→Ω, Real.exp (-(∑ j : ↥R, f j (fun k => u (pairCoord T e (j,k))))) :=
          expect_le_expect (fun u _ => Real.exp_le_exp.mpr (neg_le_neg (Hz u)))
        _ ≤ _ := (zzA (pairCoord T e) f (fun _ a => hY (a false) (a true) v)).trans
          (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨u,hu⟩ := laplace_union Z (fun _ => m) hLap (by simpa using budget)
  refine ⟨u,fun e v => ?_⟩
  have hn := (le_div_iff₀ hs).mp (by
    simpa only [Z,Y,div_eq_mul_inv,←Finset.sum_mul] using hu (e,v) :
      m/4≤(∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ))/s)
  have hh := assembly_count T (A ∘ u) e v
  have hr : (∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ))≤
      ((starts (assembly T (A ∘ u)) (assembly T (A ∘ u)) (e,v)).card:ℝ) := by exact_mod_cast hh
  exact (by linarith : m*s/4≤∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ)).trans hr

omit [DecidableEq G] in
theorem assembly_free_same {k : ℕ} {T : Finset G} (hT : free k T)
    (A : G→Finset F) (hA : ∀ x, free k (A x)) : free k (assembly T A) := by
  intro a d hall
  have h₁ : d.1=0 := hT a.1 d.1 (fun i hi => ((zz7 ..).mp (hall i hi)).1)
  have h₂ : d.2=0 := hA a.1 a.2 d.2 (fun i hi => by
    have h := ((zz7 ..).mp (hall i hi)).2
    change a.2+(i:F)*d.2∈A (a.1+(i:G)*d.1) at h
    simpa only [h₁,mul_zero,add_zero] using h)
  exact Prod.ext h₁ h₂

theorem affine_card_le (S : Finset F) (ab : F×F) : (fiber S ab).card≤ S.card := by
  by_cases ha : ab.1=0
  · simp [fiber,ha]
  · apply card_le_card_of_injOn (fun x : F => ab.1*x+ab.2)
    · intro x hx
      simpa [fiber,ha] using hx
    · intro x _ y _ h
      exact mul_left_cancel₀ ha (add_right_cancel h)

/-- A cyclic four-free label and the two expected intersection bounds deliver the actual
cyclic anchor. The first modulus may be composite. -/
theorem cyclic_anchor {b p : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (m : ℝ) (hs : 0<(S.card:ℝ))
    (same : ∀ v : ZMod p, m ≤ (T.card:ℝ) *
      (𝔼 a : ZMod p × ZMod p, ((starts (fiber S a) (fiber S a) v).card:ℝ)/(S.card:ℝ)))
    (cross : ∀ e : ZMod b, e≠0 → ∀ v : ZMod p, m ≤ (((starts T T e).card:ℝ)/2) *
      (𝔼 a : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        ((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)/(S.card:ℝ)))
    (budget : (Fintype.card (ZMod b × ZMod p):ℝ)*Real.exp (-m/4)<1) :
    ∃ C : Finset (ZMod (b*p)), free 4 C ∧ ∀ h, m*(S.card:ℝ)/4 ≤ ((starts C C h).card:ℝ) := by
  obtain ⟨u,hu⟩ := simultaneous_four_fibers T hT (fiber S) S.card m hs
    (fun a => by exact_mod_cast affine_card_le S a) same cross budget
  let U := assembly T (fiber S ∘ u)
  refine ⟨pull hc U,pull_free hc U (assembly_free_same hT _ (fun x => affine_free (by decide) hS (u x))),?_⟩
  intro h
  let v := ZMod.chineseRemainder hc h
  apply (hu v.1 v.2).trans
  exact_mod_cast pull_count hc U h

end Erdos142FourPopulation

-- Finite affine intersection identities contributed by the event working group.
namespace Erdos142AffineSampling

open Finset
variable {F : Type*} [Field F] [Fintype F]

def ev (ab : F × F) (x : F) := ab.1*x+ab.2

def atOne (x : F) : (F × F) ≃ (F × F) where
  toFun u := (u.1,ev u x)
  invFun b := (b.1,b.2-b.1*x)
  left_inv := by intro u; ext <;> simp [ev]
  right_inv := by intro u; ext <;> simp [ev]

def atTwo (x y : F) (xy : x≠y) : (F × F) ≃ (F × F) where
  toFun u := (ev u x, ev u y)
  invFun w := let a := (w.2-w.1)/(y-x); (a,w.1-a*x)
  left_inv := by
    rintro ⟨a,b⟩
    have hy : y-x≠0 := sub_ne_zero.mpr xy.symm
    ext <;> dsimp [ev] <;> field_simp <;> ring
  right_inv := by
    rintro ⟨a,b⟩
    have hy : y-x≠0 := sub_ne_zero.mpr xy.symm
    ext <;> dsimp [ev] <;> field_simp <;> ring

theorem sum_one (x : F) (f : F → ℝ) :
    ∑ u : F × F, f (ev u x) = Fintype.card F * ∑ z : F, f z := by
  calc
    _ = ∑ w : F × F, f w.2 := (atOne x).sum_comp (fun w => f w.2)
    _ = _ := by simp [Fintype.sum_prod_type]

theorem sum_two {x y : F} (xy : x≠y) (f g : F → ℝ) :
    ∑ u : F × F, f (ev u x)*g (ev u y) = (∑ z : F, f z) * ∑ w : F, g w := by
  calc
    _ = ∑ w : F × F, f w.1 * g w.2 := (atTwo x y xy).sum_comp (fun w => f w.1 * g w.2)
    _ = _ := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

noncomputable def indicator (S : Finset F) (x : F) : ℝ := by
  classical
  exact if x∈S then 1 else 0

omit [Field F] in
theorem zz5 (S : Finset F) : ∑ x : F, indicator S x = (S.card : ℝ) := by
  classical
  simp [indicator]

/-- The selected fiber is empty at zero slope and is an invertible affine
preimage at every other slope. -/
noncomputable def active (S : Finset F) (u : F × F) (x : F) : ℝ := by
  classical
  exact if u.1=0 then 0 else indicator S (ev u x)

omit [Field F] [Fintype F] in
theorem indicator_sq (S : Finset F) (x : F) : indicator S x ^ 2 = indicator S x := by
  classical
  by_cases h : x∈S <;> simp [indicator,h]

theorem sum_active (S : Finset F) (x : F) :
    ∑ u : F × F, active S u x = ((Fintype.card F : ℝ)-1)*S.card := by
  classical
  have split (u : F × F) : active S u x =
      indicator S (ev u x) - (if u.1=0 then indicator S u.2 else 0) := by
    by_cases h : u.1=0 <;> simp [active,h,ev]
  simp only [split,sum_sub_distrib,sum_one,zz5]
  simp [Fintype.sum_prod_type,sub_mul,zz5]

theorem sum_active_two (S : Finset F) {x y : F} (hne : x≠y) :
    ∑ u : F × F, active S u x * active S u y = (S.card : ℝ)^2 - S.card := by
  classical
  have split (u : F × F) :
      active S u x * active S u y = indicator S (ev u x) * indicator S (ev u y) -
        (if u.1=0 then indicator S u.2 else 0) := by
    by_cases h : u.1=0
    · simp [active,h,ev,← sq,indicator_sq]
    · simp [active,h]
  simp only [split,sum_sub_distrib,sum_two hne,zz5]
  simp [Fintype.sum_prod_type,zz5,pow_two]

theorem sum_self_shift (S : Finset F) {v : F} (hv : v≠0) :
    ∑ u : F × F, ∑ x : F, active S u x * active S u (x+v) =
      (Fintype.card F : ℝ) * ((S.card : ℝ)^2-S.card) := by
  classical
  rw [sum_comm]
  have h (x : F) : x ≠ x+v := by simpa using hv
  simp [sum_active_two S (h _),mul_sub]

theorem sum_zero_shift (S : Finset F) :
    ∑ u : F × F, ∑ x : F, active S u x * active S u x =
      (Fintype.card F : ℝ) * (((Fintype.card F : ℝ)-1)*S.card) := by
  classical
  have idemp (u : F × F) (x : F) : active S u x*active S u x=active S u x := by
    by_cases hu : u.1=0 <;> simp [active,hu,←sq,indicator_sq]
  rw [sum_comm]
  simp [idemp,sum_active]

theorem sum_independent_shift (S : Finset F) (v : F) :
    ∑ uv : (F × F) × (F × F), ∑ x : F, active S uv.1 x * active S uv.2 (x+v) =
      (Fintype.card F : ℝ) * (((Fintype.card F : ℝ)-1)*S.card)^2 := by
  classical
  rw [sum_comm]
  have inner (x : F) : (∑ uv : (F × F) × (F × F), active S uv.1 x * active S uv.2 (x+v)) =
      ((Fintype.card F - 1 : ℝ) * S.card)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum, ←sum_mul, sum_active, pow_two]
  simp [inner]

end Erdos142AffineSampling

namespace Erdos142AffineCardMeans

open Finset Erdos142FiberCRT Erdos142FourPopulation
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem indicator_dot (A B : Finset F) (v : F) :
    (∑ x : F, (if x∈A then (1:ℝ) else 0)*(if x+v∈B then 1 else 0))=(starts A B v).card := by
  calc
    _ = ∑ x : F, (if x∈starts A B v then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x∈A <;> by_cases hy : x+v∈B <;> simp [zz2,hx,hy]
    _ = _ := by simp

theorem self_rate (S : Finset F) (hs : 2≤ S.card) (v : F)
    (hzero : (∑ a : F×F, ((starts (fiber S a) (fiber S a) 0).card:ℝ)) =
       (Fintype.card F : ℝ)*(((Fintype.card F : ℝ)-1)*S.card))
    (hpos : v≠0 → (∑ a : F×F, ((starts (fiber S a) (fiber S a) v).card:ℝ)) =
      (Fintype.card F : ℝ)*((S.card:ℝ)^2-S.card)) :
    (S.card:ℝ)/(2*(Fintype.card F:ℝ)) ≤
      𝔼 a : F×F, (((starts (fiber S a) (fiber S a) v).card:ℝ)/(S.card:ℝ)) := by
  let s : ℝ := S.card
  let p : ℝ := Fintype.card F
  have hs2 : 2≤ s := by dsimp [s]; exact_mod_cast hs
  have hsp : s≤ p := by dsimp [s,p]; exact_mod_cast Finset.card_le_univ S
  have hs0 : 0< s := by linarith
  have hp : 0< p := by linarith
  change s/(2*p)≤_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv,←Finset.sum_mul,Fintype.card_prod,Nat.cast_mul]
  by_cases hv : v=0
  · subst v
    rw [hzero]
    change s*(2*p)⁻¹≤ p*((p-1)*s)*s⁻¹*(p*p)⁻¹
    field_simp
    nlinarith
  · rw [hpos hv]
    change s*(2*p)⁻¹≤ p*(s^2-s)*s⁻¹*(p*p)⁻¹
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) hs0.le]

theorem cross_rate (S : Finset F) (hs : 2≤ S.card) (v : F)
    (hsum : (∑ a : (F×F)×(F×F), ((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)) =
      (Fintype.card F : ℝ)*(((Fintype.card F : ℝ)-1)*S.card)^2) :
    (S.card:ℝ)/(4*(Fintype.card F:ℝ)) ≤
      𝔼 a : (F×F)×(F×F), (((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)/(S.card:ℝ)) := by
  let s : ℝ := S.card
  let p : ℝ := Fintype.card F
  have hs2 : 2≤ s := by dsimp [s]; exact_mod_cast hs
  have hsp : s≤ p := by dsimp [s,p]; exact_mod_cast Finset.card_le_univ S
  have hs0 : 0< s := by linarith
  have hp : 0< p := by linarith
  have hp2 : p≤2*(p-1) := by linarith
  have hsq := pow_le_pow_left₀ hp.le hp2 2
  rw [Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv,←Finset.sum_mul,Fintype.card_prod,Nat.cast_mul,hsum]
  change s*(4*p)⁻¹≤ p*((p-1)*s)^2*s⁻¹*(p*p*(p*p))⁻¹
  calc
    _ = (s*p^2)/(4*p^3) := by field_simp
    _ ≤ (s*(2*(p-1))^2)/(4*p^3) := by gcongr
    _ = _ := by field_simp; ring

theorem quantitative_cyclic_anchor {b p : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (hs : 2≤ S.card) (ρ : ℝ) (hρ : 0≤ρ) (hlabels : ∀ e, ρ≤((starts T T e).card:ℝ))
    (same : ∀ v : ZMod p, (S.card:ℝ)/(2*p) ≤
      𝔼 a : ZMod p×ZMod p, (((starts (fiber S a) (fiber S a) v).card:ℝ)/(S.card:ℝ)))
    (cross : ∀ v : ZMod p, (S.card:ℝ)/(4*p) ≤
      𝔼 a : (ZMod p×ZMod p)×(ZMod p×ZMod p),
        (((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)/(S.card:ℝ)))
    (budget : (b:ℝ)*p*Real.exp (-(ρ*S.card/(32*p)))<1) :
    ∃ C : Finset (ZMod (b*p)), free 4 C ∧ ∀ h, ρ*(S.card:ℝ)^2/(32*p) ≤ ((starts C C h).card:ℝ) := by
  let s : ℝ := S.card
  let q : ℝ := p
  have hq : 0< q := by dsimp [q]; exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : 0< s := by dsimp [s]; exact_mod_cast (by omega : 0< S.card)
  let m := ρ*s/(8*q)
  have hm : m/4=ρ*s/(32*q) := by dsimp [m]; ring
  have hm' : m*s/4=ρ*s^2/(32*q) := by dsimp [m]; ring
  have hzero : starts T T 0 = T := by ext; simp [starts]
  have hTρ := hlabels 0
  rw [hzero] at hTρ
  obtain ⟨C,hC,hcounts⟩ := cyclic_anchor hc T hT S hS m hs0 (fun v => by
    calc
      m ≤ ρ*(s/(2*q)) := by
        rw [show m=(ρ*(s/(2*q)))/4 by dsimp [m]; ring]
        linarith [show 0≤ρ*(s/(2*q)) by positivity]
      _ ≤ _ := mul_le_mul hTρ (same v) (by positivity) (by positivity)) (fun e _ v => by
    calc
      m = (ρ/2)*(s/(4*q)) := by dsimp [m]; ring
      _ ≤ _ := mul_le_mul (by exact div_le_div_of_nonneg_right (hlabels e) (by norm_num)) (cross v)
        (by positivity) (by positivity)) (by
    simpa only [Fintype.card_prod,ZMod.card,Nat.cast_mul,neg_div,hm] using budget)
  exact ⟨C,hC,fun h => hm'.ge.trans (hcounts h)⟩

end Erdos142AffineCardMeans

namespace Erdos142AffineCyclicStep

open Finset Erdos142FiberCRT Erdos142AffineSampling Erdos142AffineCardMeans
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem active_fiber (S : Finset F) (u : F×F) (x : F) :
    active S u x = if x∈fiber S u then (1:ℝ) else 0 := by
  by_cases hu : u.1=0
  · simp [active,fiber,hu]
  · by_cases hm : u.1*x+u.2∈S <;> simp [active,indicator,ev,fiber,hu,hm]

theorem count_dot (S : Finset F) (a b : F×F) (v : F) :
    ((starts (fiber S a) (fiber S b) v).card:ℝ)=
      ∑ x : F, active S a x * active S b (x+v) := by
  simp only [active_fiber]
  exact (indicator_dot _ _ _).symm

/-- All constants are numerical. The only growth requirement is the explicit union-bound budget. -/
theorem cyclic_step {b p : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (hs : 2≤ S.card) (ρ : ℝ) (hρ : 0≤ρ) (hlabels : ∀ e, ρ≤((starts T T e).card:ℝ))
    (budget : (b:ℝ)*p*Real.exp (-(ρ*S.card/(32*p)))<1) :
    ∃ C : Finset (ZMod (b*p)), free 4 C ∧ ∀ h, ρ*(S.card:ℝ)^2/(32*p) ≤ ((starts C C h).card:ℝ) := by
  apply quantitative_cyclic_anchor hc T hT S hS hs ρ hρ hlabels _ _ budget
  · intro v
    simpa only [ZMod.card] using self_rate S hs v
      (by simpa only [count_dot,add_zero] using sum_zero_shift S)
      (fun hv => by simpa only [count_dot] using sum_self_shift S hv)
  · intro v
    simpa only [ZMod.card] using cross_rate S hs v
      (by simpa only [count_dot] using sum_independent_shift S v)

end Erdos142AffineCyclicStep

namespace Erdos142DigitPower

open Finset Erdos142FiberCRT
open scoped Classical

def zz1 (b : ℕ) (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t+1 => (range (b*b^t)).filter fun x => x%b∈D ∧ x/b∈zz1 b D t

def startsNat (M : ℕ) (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  A.filter fun x => (x+h)%M∈A

theorem bounded {b t x : ℕ} {D : Finset ℕ} (hx : x∈zz1 b D t) : x< b^t := by
  cases t with
  | zero => simpa [zz1] using hx
  | succ t => simpa only [pow_succ'] using mem_range.mp (mem_filter.mp hx).1

theorem succ_mem (b t x : ℕ) (D : Finset ℕ) :
    x∈zz1 b D (t+1) ↔ x< b*b^t ∧ x%b∈D ∧ x/b∈zz1 b D t := by simp [zz1]

theorem mod_succ_mem {b : ℕ} (hb : 0< b) (t x : ℕ) (D : Finset ℕ) :
    x%(b*b^t)∈zz1 b D (t+1) ↔ x%b∈D ∧ (x/b)%(b^t)∈zz1 b D t := by
  rw [succ_mem,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),Nat.mod_mul_right_div_self]
  simp [Nat.mod_lt _ (Nat.mul_pos hb (pow_pos hb t))]

theorem free_digits {b k : ℕ} (hb : 0< b) {D : Finset ℕ}
    (hD : ∀ a d : ℕ, (∀ i< k,(a+i*d)%b∈D) → d%b=0) (t a d : ℕ)
    (H : ∀ i< k, (a+i*d)%(b^t)∈zz1 b D t) : d%(b^t)=0 := by
  induction t generalizing a d with
  | zero => exact Nat.mod_one _
  | succ t ih =>
    simp only [pow_succ' b t,mod_succ_mem hb] at H
    obtain ⟨e,hde⟩ := Nat.dvd_of_mod_eq_zero (hD a d (fun i hi => (H i hi).1))
    have hh := ih (a/b) e (fun i hi => by
      simpa only [hde,Nat.mul_left_comm i b e,Nat.add_mul_div_left _ _ hb] using (H i hi).2)
    exact Nat.mod_eq_zero_of_dvd (by rw [pow_succ',hde]; exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hh))

theorem count_digits {b ρ : ℕ} (hb : 0< b) {D : Finset ℕ} (hd : ∀ z∈D, z< b)
    (rich : ∀ h, ρ≤(startsNat b D h).card) (t h : ℕ) :
    ρ^t≤(startsNat (b^t) (zz1 b D t) h).card := by
  induction t generalizing h with
  | zero => simp [startsNat,zz1,Nat.mod_one]
  | succ t ih =>
    let L := startsNat b D h
    let K (z : ℕ) := startsNat (b^t) (zz1 b D t) ((z+h)/b)
    calc
      ρ^(t+1) = ρ*ρ^t := pow_succ' _ _
      _ ≤ L.card*ρ^t := Nat.mul_le_mul_right _ (rich h)
      _ = ∑ _z∈L,ρ^t := by simp
      _ ≤ ∑ z∈L,(K z).card := sum_le_sum (fun z _ => ih ((z+h)/b))
      _ = (L.sigma K).card := (card_sigma _ _).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun z : (_ : ℕ) × ℕ => z.1+b*z.2)
        · rintro ⟨z,u⟩ hm
          obtain ⟨hz,hu⟩ := mem_sigma.mp hm
          obtain ⟨hD,hDh⟩ := mem_filter.mp hz
          obtain ⟨hU,hUh⟩ := mem_filter.mp hu
          have lo : z< b := hd z hD
          have hi : u< b^t := bounded hU
          have bound := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hi)
          rw [Nat.mul_succ] at bound
          apply mem_filter.mpr
          constructor
          · change z+b*u∈zz1 b D (t+1)
            apply (succ_mem ..).mpr
            exact ⟨by omega,by simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo] using hD,
              by simpa only [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt lo,Nat.zero_add] using hU⟩
          · rw [pow_succ']
            apply (mod_succ_mem hb ..).mpr
            change (z+b*u+h)%b∈D ∧ (z+b*u+h)/b%b^t∈zz1 b D t
            rw [show z+b*u+h=z+h+b*u by omega,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb]
            exact ⟨hDh,by simpa only [Nat.add_comm] using hUh⟩
        · rintro ⟨x,u⟩ hx ⟨y,v⟩ hy he
          have hx' : x< b := hd x (mem_filter.mp (mem_sigma.mp hx).1).1
          have hy' : y< b := hd y (mem_filter.mp (mem_sigma.mp hy).1).1
          change x+b*u=y+b*v at he
          have low (a z : ℕ) (ha : a< b) : (a+b*z)%b=a := by
            rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
          have loweq : x=y := by
            simpa only [low x u hx',low y v hy'] using congrArg (fun v => v%b) he
          subst y
          obtain rfl : u=v := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
          rfl

noncomputable def zz9 {b : ℕ} (T : Finset (ZMod b)) : Finset ℕ := T.image ZMod.val

theorem residue_iff {b : ℕ} [NeZero b] (T : Finset (ZMod b)) (x : ℕ) :
    x∈zz9 T ↔ x< b ∧ (x:ZMod b)∈T := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨z.val_lt,by simpa only [ZMod.natCast_zmod_val] using hz⟩
  · rintro ⟨hlt,hm⟩
    exact mem_image.mpr ⟨(x:ZMod b),hm,ZMod.val_natCast_of_lt hlt⟩

noncomputable def zz3 {b : ℕ} (T : Finset (ZMod b)) (t : ℕ) : Finset (ZMod (b^t)) :=
  (zz1 b (zz9 T) t).image (fun x : ℕ => (x:ZMod (b^t)))

theorem mem_power {b : ℕ} [NeZero b] (T : Finset (ZMod b)) (t : ℕ) (z : ZMod (b^t)) :
    z∈zz3 T t ↔ z.val∈zz1 b (zz9 T) t := by
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa only [ZMod.val_natCast_of_lt (bounded hx)] using hx
  · intro h
    exact mem_image.mpr ⟨z.val,h,ZMod.natCast_zmod_val z⟩

theorem power_free {b k : ℕ} [NeZero b] {T : Finset (ZMod b)} (hT : free k T) (t : ℕ) :
    free k (zz3 T t) := by
  have hbase (a d : ℕ) (hall : ∀ i< k,(a+i*d)%b∈zz9 T) : d%b=0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff d b).mp
    apply hT (a:ZMod b)
    intro i hi
    simpa only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul] using ((residue_iff T _).mp (hall i hi)).2
  intro a d hall
  have hh := free_digits (NeZero.pos b) hbase t a.val d.val (fun i hi => by
    have h := (mem_power T t _).mp (hall i hi)
    have e : ((a.val+i*d.val : ℕ):ZMod (b^t))=a+(i:ZMod (b^t))*d := by simp
    rwa [← e,ZMod.val_natCast] at h)
  apply ZMod.val_injective (b^t)
  simpa only [ZMod.val_zero,Nat.mod_eq_of_lt d.val_lt] using hh

theorem power_count {b ρ : ℕ} [NeZero b] {T : Finset (ZMod b)}
    (rich : ∀ h, ρ≤(starts T T h).card) (t : ℕ) (h : ZMod (b^t)) :
    ρ^t≤(starts (zz3 T t) (zz3 T t) h).card := by
  have hh (n : ℕ) : ρ≤(startsNat b (zz9 T) n).card := by
    apply (rich (n:ZMod b)).trans
    apply card_le_card_of_injOn (ZMod.val : ZMod b→ℕ)
    · intro z hz
      obtain ⟨h₁,h₂⟩ := (zz2 ..).mp hz
      apply mem_filter.mpr
      exact ⟨mem_image_of_mem _ h₁,(residue_iff T _).mpr ⟨Nat.mod_lt _ (NeZero.pos b),by
        simpa only [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] using h₂⟩⟩
    · exact (ZMod.val_injective b).injOn
  apply (count_digits (NeZero.pos b) (fun z hz => ((residue_iff T z).mp hz).1) hh t h.val).trans
  apply card_le_card_of_injOn (fun x : ℕ => (x:ZMod (b^t)))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    apply (zz2 ..).mpr
    refine ⟨mem_image_of_mem _ h₁,(mem_power _ _ _).mpr ?_⟩
    have e : ((x+h.val : ℕ):ZMod (b^t))=(x:ZMod (b^t))+h := by simp
    rwa [←e,ZMod.val_natCast]
  · intro x hx y hy he
    have h₁ := bounded (mem_filter.mp hx).1
    have h₂ := bounded (mem_filter.mp hy).1
    simpa only [ZMod.val_natCast_of_lt h₁,ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val he

theorem raw_card {b : ℕ} (hb : 0< b) (D : Finset ℕ) (hD : ∀ z∈D,z< b) (t : ℕ) :
    (zz1 b D t).card=D.card^t := by
  induction t with
  | zero => simp [zz1]
  | succ t ih =>
    let X := D ×ˢ zz1 b D t
    let f (z : ℕ×ℕ) := z.1+b*z.2
    have H : X.image f=zz1 b D (t+1) := by
      ext x
      constructor
      · intro hx
        obtain ⟨⟨a,z⟩,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨ha,hu⟩ := mem_product.mp hz
        have lo : a< b := hD a ha
        have hi : z< b^t := bounded hu
        have hlt := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at hlt
        apply (succ_mem ..).mpr
        change a+b*z< b*b^t ∧ (a+b*z)%b∈D ∧ (a+b*z)/b∈zz1 b D t
        exact ⟨by omega,by simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo] using ha,
          by simpa only [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt lo,Nat.zero_add] using hu⟩
      · intro hx
        obtain ⟨_,ha,hu⟩ := (succ_mem _ _ _ _).mp hx
        exact mem_image.mpr ⟨(x%b,x/b),mem_product.mpr ⟨ha,hu⟩,Nat.mod_add_div _ _⟩
    have inj : Set.InjOn f X := by
      rintro ⟨a,z⟩ hx ⟨c,w⟩ hy he
      have ha := hD a (mem_product.mp hx).1
      have hc := hD c (mem_product.mp hy).1
      change a+b*z=c+b*w at he
      have low (u v : ℕ) (hlt : u< b) : (u+b*v)%b=u := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
      obtain rfl : a=c := by simpa only [low a z ha,low c w hc] using congrArg (fun r => r%b) he
      obtain rfl : z=w := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
      rfl
    rw [←H,card_image_of_injOn inj,card_product,ih,pow_succ']

theorem power_card {b : ℕ} [NeZero b] (T : Finset (ZMod b)) (t : ℕ) :
    (zz3 T t).card=T.card^t := by
  have hj : Set.InjOn (fun x : ℕ => (x:ZMod (b^t))) (zz1 b (zz9 T) t) := by
    intro x hx y hy he
    simpa only [ZMod.val_natCast_of_lt (bounded hx),ZMod.val_natCast_of_lt (bounded hy)] using congrArg ZMod.val he
  rw [zz3,card_image_of_injOn hj,raw_card (NeZero.pos b) _ (fun z hz => ((residue_iff T z).mp hz).1),
    zz9,card_image_of_injective _ (ZMod.val_injective b)]

end Erdos142DigitPower

namespace Erdos142Digits17

open Finset Erdos142FiberCRT Erdos142DigitPower

def base : Finset (ZMod 17) := {1,2,4,8,9,13,15,16}

theorem base_card : base.card=8 := by decide

theorem base_free : free 4 base := by
  have check : ∀ a d : ZMod 17, a∈base → a+d∈base → a+2*d∈base → a+3*d∈base → d=0 := by decide
  intro a d h
  exact check a d (by simpa using h 0 (by decide)) (by simpa using h 1 (by decide))
    (by simpa using h 2 (by decide)) (by simpa using h 3 (by decide))

theorem base_count (e : ZMod 17) : 3≤(starts base base e).card := by
  have check : ∀ h : ZMod 17, 3≤(base.filter (fun x => x+h∈base)).card := by decide
  have eq : starts base base e = base.filter (fun x => x+e∈base) := by ext; simp [zz2]
  rw [eq]
  exact check e

theorem digit_power (t : ℕ) :
    ∃ T : Finset (ZMod (17^t)), free 4 T ∧ T.card=8^t ∧ ∀ h, 3^t ≤ (starts T T h).card :=
  ⟨zz3 base t,power_free base_free t,by rw [power_card,base_card],power_count base_count t⟩

end Erdos142Digits17

namespace Erdos142GoodAlphabet

open Finset Erdos142FiberCRT Erdos142AffineCyclicStep

/-- A three-term-free extremizer embeds faithfully in a sufficiently long cyclic group. -/
theorem roth_fiber {N p : ℕ} (h : 2*N< p) :
    ∃ S : Finset (ZMod p), free 4 S ∧ S.card=rothNumberNat N := by
  classical
  obtain ⟨A,hA,hcard,hf⟩ := rothNumberNat_spec N
  have bound {x} (hx : x∈A) : x< N := mem_range.mp (hA hx)
  refine ⟨A.image (fun x : ℕ => (x:ZMod p)),?_,?_⟩
  · intro a d hall
    obtain ⟨x,hx,ex⟩ := mem_image.mp (hall 0 (by decide))
    obtain ⟨y,hy,ey⟩ := mem_image.mp (hall 1 (by decide))
    obtain ⟨z,hz,ez⟩ := mem_image.mp (hall 2 (by decide))
    norm_num at ex ey ez
    have eq : ((x+z:ℕ):ZMod p)=((y+y:ℕ):ZMod p) := by push_cast; rw [ex,ey,ez]; ring
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    have hr : x+z=y+y := by
      have := bound hx
      have := bound hy
      have := bound hz
      simpa only [Nat.mod_eq_of_lt (by omega : x+z< p),Nat.mod_eq_of_lt (by omega : y+y< p)] using hm
    have hxy := hf hx hy hz hr
    rw [←hxy,ex] at ey
    exact (add_left_cancel (show a+d=a+0 by simpa using ey.symm) : d=0)
  · rw [←hcard]
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hm := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    simpa only [Nat.mod_eq_of_lt (by have := bound hx; omega : x< p),
      Nat.mod_eq_of_lt (by have := bound hy; omega : y< p)] using hm

theorem log_two_range : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem roz (m : ℕ) :
    let N : ℕ := 2^(m^2)
    (N:ℝ) ≤ (rothNumberNat N:ℝ) * 2^(8*m) := by
  intro N
  have hlog : Real.log (N:ℝ)=(m:ℝ)^2*Real.log 2 := by simp [N,Real.log_pow]
  have hs := Real.sq_sqrt (Real.log_nonneg (show (1:ℝ)≤ N by
    exact_mod_cast (Nat.one_le_pow _ 2 (by decide) : 1≤2^(m^2))))
  rw [hlog] at hs
  have hsqrt : Real.sqrt (Real.log (N:ℝ)) ≤ m := by
    rw [hlog]
    nlinarith [sq_nonneg (m:ℝ), mul_le_mul_of_nonneg_left log_two_range.2 (sq_nonneg (m:ℝ)),
      Nat.cast_nonneg (α:=ℝ) m, Real.sqrt_nonneg ((m:ℝ)^2 * Real.log 2)]
  have hexp : Real.exp (4*Real.sqrt (Real.log (N:ℝ))) ≤ (2:ℝ)^(8*m) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp,Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right log_two_range.1 (Nat.cast_nonneg (α:=ℝ) m)]
  have h := Behrend.roth_lower_bound (N:=N)
  rw [show -4*Real.sqrt (Real.log (N:ℝ))= -(4*Real.sqrt (Real.log (N:ℝ))) by ring,
    Real.exp_neg,←div_eq_mul_inv] at h
  exact ((div_le_iff₀ (Real.exp_pos _)).mp h).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Every tolerance admits a single finite four-term-free cyclic alphabet whose
minimum difference multiplicity has logarithm arbitrarily close to the logarithm of the period. -/
theorem good_alphabet {η : ℝ} (hη : 0<η) :
    ∃ b ρ : ℕ, 2≤ b ∧ 2≤ρ ∧ ∃ T : Finset (ZMod b),
      free 4 T ∧ (∀ h, ρ≤(starts T T h).card) ∧ Real.log b / Real.log ρ ≤ 1+η := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2048:ℝ) (4096/η))
  have hmR : (2048:ℝ) ≤ m := (le_max_left _ _).trans hm.le
  have hmN : 2048≤ m := by exact_mod_cast hmR
  have wide : (4096:ℝ)≤η*m := by
    have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hm.le)
    linarith
  let N : ℕ := 2^(m^2)
  let a := 64*m
  let C : ℕ := 2^(8*m+2)
  have hCN : C≤ N := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right m hmN])
  have h17 : 17< N := by
    have h : 2^5≤ N := Nat.pow_le_pow_right (by decide) (by nlinarith)
    omega
  obtain ⟨p,hp,pl,pu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have cop : (17^a).Coprime p :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<17) (by omega))).symm).pow_left a
  obtain ⟨S,hS,sc⟩ := roth_fiber pl
  have dn := roz m
  change (N:ℝ) ≤ (rothNumberNat N:ℝ)*2^(8*m) at dn
  rw [←sc] at dn
  have size : (p:ℝ) ≤ S.card*C := by
    have hpN : (p:ℝ) ≤ 4*N := by exact_mod_cast (show p≤4*N by omega)
    have hc : (C:ℝ) = 2^(8*m)*4 := by simp [C,pow_add]
    rw [hc]
    linarith
  have hs : 2≤ S.card := by
    by_contra! h
    have hnat : p≤ S.card*C := by exact_mod_cast size
    have small := Nat.mul_le_mul_right C (show S.card≤1 by omega)
    omega
  have hgain : 32*C^2 ≤ 3^a := by
    calc
      32*C^2 = 2^(5+(8*m+2)*2) := by rw [pow_add 2 5 ((8*m+2)*2),pow_mul 2 (8*m+2) 2]; rfl
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
      _ ≤ 3^a := Nat.pow_le_pow_left (by decide) _
  have gain : 32*(C:ℝ)^2 ≤ (3^a:ℕ) := by exact_mod_cast hgain
  have ppos : (0:ℝ)< p := by exact_mod_cast hp.pos
  have spos : (0:ℝ)< S.card := by exact_mod_cast (show 0< S.card by omega)
  have cpos : (0:ℝ)< C := by dsimp [C]; positivity
  have output : (p:ℝ) ≤ ((3^a:ℕ):ℝ)*S.card^2/(32*p) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ ppos.le size 2,
      mul_le_mul_of_nonneg_right gain (sq_nonneg (S.card:ℝ))]
  have rate : (C:ℝ) ≤ ((3^a:ℕ):ℝ)*S.card/(32*p) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left size (show (0:ℝ)≤32*C by positivity),
      mul_le_mul_of_nonneg_right gain spos.le]
  have logN : Real.log (N:ℝ)=(m:ℝ)^2*Real.log 2 := by simp [N,Real.log_pow]
  have Npos : (0:ℝ)< N := by dsimp [N]; positivity
  have logp : Real.log p ≤ 3 + (m:ℝ)^2 := by
    have hpN : (p:ℝ) ≤ 4*N := by exact_mod_cast (show p≤4*N by omega)
    have hh := Real.log_le_log ppos hpN
    rw [Real.log_mul (by norm_num) Npos.ne',logN] at hh
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_left log_two_range.2 (sq_nonneg (m:ℝ))]
  have Ppos : 0<((17^a:ℕ):ℝ) := by positivity
  have logB : Real.log ((17^a:ℕ):ℝ) ≤ 1024*m := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17))
      (Nat.cast_nonneg (α:=ℝ) a)
    dsimp [a] at *
    push_cast at *
    linarith
  have poly : 4*(m+1)^2 ≤ C := by
    have h₁ := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=m)) 2
    have h₂ : 2^(m*2) ≤ 2^(8*m) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [C]
    rw [pow_add]
    rw [← pow_mul] at h₁
    nlinarith
  have logsmall : Real.log (((17^a:ℕ):ℝ)*p) < C := by
    rw [Real.log_mul Ppos.ne' ppos.ne']
    have hpoly : 4*((m:ℝ)+1)^2≤ C := by exact_mod_cast poly
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (Nat.cast_nonneg (α:=ℝ) m)]
  have budget : ((17^a:ℕ):ℝ)*p*Real.exp (-(((3^a:ℕ):ℝ)*S.card/(32*p))) < 1 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_exp]
    exact logsmall.trans_le rate
  obtain ⟨T,hT,_,rich⟩ := Erdos142Digits17.digit_power a
  obtain ⟨U,hU,counts⟩ := cyclic_step cop T hT S hS hs (3^a:ℕ) (by positivity)
    (fun e => by exact_mod_cast rich e) budget
  have pbig : 2≤ p := hp.two_le
  have bbig : 2≤17^a*p := by
    have := Nat.mul_le_mul_right p (Nat.one_le_pow a 17 (by decide))
    omega
  refine ⟨17^a*p,p,bbig,pbig,U,hU,(fun h => by exact_mod_cast output.trans (counts h)),?_⟩
  have logpbig : 0< Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1< p by omega))
  apply (div_le_iff₀ logpbig).mpr
  rw [Nat.cast_mul,Real.log_mul Ppos.ne' ppos.ne']
  have lower : (m:ℝ)^2/2 ≤ Real.log p := by
    have hn := Real.log_le_log Npos (show (N:ℝ)≤ p by exact_mod_cast (show N≤ p by omega))
    rw [logN] at hn
    nlinarith [mul_le_mul_of_nonneg_left log_two_range.1 (sq_nonneg (m:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left lower hη.le,
    mul_le_mul_of_nonneg_right wide (Nat.cast_nonneg (α:=ℝ) m)]

end Erdos142GoodAlphabet

/- Two disjoint trials per shift turn a weak single-edge error into a square. -/
namespace Erdos142TwoTrial

open Finset Erdos142FiberSampling
open scoped BigOperators Classical

variable {D I K Ω : Type*} [Fintype D] [Fintype I] [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

/-- On the same assignment all tests have a half whose mean error is below one half.
Only the two halves of each single test must use disjoint coordinates. -/
theorem simultaneous (J : D→Type*) [∀ h, Fintype (J h)] [∀ h, Nonempty (J h)]
    (e : ∀ h, Bool × (J h × K) ↪ I)
    (bad : ∀ h, J h → (K→Ω) → ℝ)
    (nonneg : ∀ h j u, 0≤ bad h j u) {ε : ℝ} (err : ∀ h j, (𝔼 u : K→Ω, bad h j u)≤ε)
    (budget : (Fintype.card D:ℝ)*ε^2 < 1/4) :
    ∃ u : I→Ω, ∀ h, ∃ c : Bool, (𝔼 j : J h, bad h j (fun k => u (e h (c,j,k))))<1/2 := by
  classical
  let side (h : D) (v : J h × K→Ω) := 𝔼 j : J h, bad h j (fun k => v (j,k))
  have sidePos (h : D) (v : J h × K→Ω) : 0≤ side h v := expect_nonneg (fun j _ => nonneg ..)
  have sideMean (h : D) : (𝔼 v : J h × K→Ω, side h v)≤ε := by
    dsimp only [side]
    rw [expect_comm]
    calc
      _ ≤ 𝔼 _j : J h, ε := by
        apply expect_le_expect
        intro j _
        let p : K ↪ J h × K := ⟨fun k => (j,k), fun _ _ eq => (Prod.mk.inj eq).2⟩
        exact (uniform_restrict p (bad h j)).le.trans (err h j)
      _ = _ := Fintype.expect_const _
  let W (u : I→Ω) (h : D) := ∏ c : Bool, side h (fun z => u (e h (c,z)))
  have Wpos (u : I→Ω) (h : D) : 0≤ W u h := prod_nonneg (fun c _ => sidePos h (fun z => u (e h (c,z))))
  have single (h : D) : (𝔼 u : I→Ω,W u h)≤ε^2 := by
    rw [show (𝔼 u : I→Ω,W u h)=∏ _c : Bool, 𝔼 v : J h × K→Ω, side h v from
      blocks_product (e h) (fun _ v => side h v),Fintype.prod_bool,←pow_two]
    exact pow_le_pow_left₀ (expect_nonneg (fun v _ => sidePos h v)) (sideMean h) 2
  have total : (𝔼 u : I→Ω, ∑ h, W u h)<1/4 := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun h _ => single h)).trans_lt (by simpa using budget)
  obtain ⟨u,_,hu⟩ := exists_lt_of_expect_lt univ_nonempty total
  refine ⟨u,fun h => ?_⟩
  have wh := (single_le_sum (fun k _ => Wpos u k) (mem_univ h)).trans_lt hu
  dsimp only [W] at wh
  rw [Fintype.prod_bool] at wh
  by_contra! all
  have hfalse := all false
  have htrue := all true
  change 1/2 ≤ side h (fun z => u (e h (false,z))) at hfalse
  change 1/2 ≤ side h (fun z => u (e h (true,z))) at htrue
  nlinarith only [wh,mul_le_mul htrue hfalse (by norm_num : (0:ℝ)≤1/2)
    ((by norm_num : (0:ℝ)≤1/2).trans htrue)]

/-- Constant type specialization keeps the matching shape explicit. -/
theorem finite_rows {m : ℕ} (hm : 0< m)
    (e : D → Bool × (Fin m × K) ↪ I) (bad : D → Fin m → (K→Ω) → ℝ)
    (nonneg : ∀ h j u, 0≤ bad h j u) {ε : ℝ} (err : ∀ h j, (𝔼 u : K→Ω, bad h j u)≤ε)
    (budget : (Fintype.card D:ℝ)*ε^2 < 1/4) :
    ∃ u : I→Ω, ∀ h, ∃ c : Bool, (𝔼 j : Fin m, bad h j (fun k => u (e h (c,j,k))))<1/2 := by
  let : NeZero m := ⟨hm.ne'⟩
  exact simultaneous (fun _ : D => Fin m) e bad nonneg err budget

/-- Split any finite matching into two disjoint copies of a prescribed cardinality. -/
noncomputable def split {R : Type*} [Fintype R] (m : ℕ) (hm : 2*m ≤ Fintype.card R) :
    Bool × Fin m ↪ R :=
  let E : Bool × Fin m ↪ Fin (Fintype.card R) := {
    toFun := fun z => ⟨if z.1 then m+z.2.val else z.2.val, by split_ifs <;> omega⟩
    inj' := by
      rintro ⟨a,i⟩ ⟨b,j⟩ h
      have he := congrArg Fin.val h
      cases a <;> cases b <;> simp at he <;> first | omega | exact Prod.ext rfl (Fin.ext (by omega)) }
  E.trans (Fintype.equivFin R).symm.toEmbedding

end Erdos142TwoTrial

namespace Erdos142ResidualTrials

open Finset Erdos142FiberCRT Erdos142FiberMatching Erdos142FourPopulation
open scoped BigOperators Classical

private theorem sum_emb {J R : Type*} [Fintype J] [Fintype R]
    (e : J↪R) (f : R→ℝ) (nn : ∀r,0≤ f r) :
    (∑ j, f (e j)) ≤ ∑ r,f r := by
  calc
    _ = ∑ r∈univ.map e,f r := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => nn r)

set_option maxHeartbeats 700000 in
/-- After discarding any fixed reserved labels, one assignment works for all nonzero
label differences and all field differences. Each weak edge estimate is needed only once. -/
theorem many_residual {G F Ω : Type*} [CommRing G] [Field F] [Fintype G] [Fintype F]
    [Fintype Ω] [Nonempty Ω] [DecidableEq G]
    (T : Finset G) (hT : free 4 T) (A : Ω→Finset F) (m : ℕ) (hm : 0< m)
    (rich : ∀ e : G, e≠0 → 4*m≤(starts T T e).card)
    {w ε : ℝ} (hw : 0≤ w)
    (edge : ∀v : F, (𝔼 u : Ω×Ω, if ((starts (A u.1) (A u.2) v).card:ℝ)< w then (1:ℝ) else 0)≤ε)
    (budget : (Fintype.card (G×F):ℝ)*ε^2<1/4) :
    ∃ u : G→Ω, ∀ e : G, e≠0 → ∀v : F,
      (m:ℝ)*w/2 ≤ ∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ) := by
  classical
  let D := {d : G×F // d.1≠0}
  let : NeZero m := ⟨hm.ne'⟩
  let rank (d : D) : Bool × Fin m ↪ ↥(pick T d.val.1) :=
    Erdos142TwoTrial.split m (by
      rw [Fintype.card_coe]
      have h := rich d.val.1 d.property
      have h' := pick_count hT d.property
      omega)
  let pos (d : D) : Bool × (Fin m × Bool) ↪ G :=
    ((Equiv.prodAssoc Bool (Fin m) Bool).symm.toEmbedding.trans
      ((rank d).prodMap (Function.Embedding.refl Bool))).trans (pairCoord T d.val.1)
  let bad (d : D) (_j : Fin m) (a : Bool→Ω) : ℝ :=
    if ((starts (A (a false)) (A (a true)) d.val.2).card:ℝ)< w then 1 else 0
  have localErr (d : D) (j : Fin m) : (𝔼 a : Bool→Ω, bad d j a) ≤ ε := by
    apply le_trans _ (edge d.val.2)
    exact (Fintype.expect_equiv (Equiv.boolArrowEquivProd Ω) (bad d j)
      (fun u => if ((starts (A u.1) (A u.2) d.val.2).card:ℝ)< w then (1:ℝ) else 0) (fun _ => rfl)).le
  have cc : Fintype.card D≤ Fintype.card (G×F) := Fintype.card_le_of_injective _ Subtype.val_injective
  have bgt : (Fintype.card D:ℝ)*ε^2<1/4 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cc) (sq_nonneg _)).trans_lt budget
  have badnn (d : D) (j : Fin m) (a : Bool→Ω) : 0≤ bad d j a := by
    change 0 ≤ (if ((starts (A (a false)) (A (a true)) d.val.2).card:ℝ)< w then (1:ℝ) else 0)
    split_ifs <;> norm_num
  have trial := Erdos142TwoTrial.finite_rows (D:=D) (I:=G) (Ω:=Ω) (K:=Bool)
    hm pos bad badnn (ε:=ε) localErr bgt
  obtain ⟨u,all⟩ := trial
  refine ⟨u,fun e he v => ?_⟩
  let d : D := ⟨(e,v),he⟩
  obtain ⟨c,hc⟩ := all d
  let f (x : G) := ((starts (A (u x)) (A (u (x+e))) v).card:ℝ)
  let sel : Fin m ↪ ↥(pick T e) :=
    (show Fin m ↪ Bool × Fin m from ⟨fun j => (c,j), fun _ _ eq => (Prod.mk.inj eq).2⟩).trans (rank d)
  let bad' (j : Fin m) : ℝ := if f (sel j).val< w then 1 else 0
  have err : (𝔼 j : Fin m,bad' j)<1/2 := hc
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin] at err
  have mr : 0<(m:ℝ) := by exact_mod_cast hm
  have half := (div_lt_iff₀ mr).mp err
  have each (j : Fin m) : w*(1-bad' j)≤ f (sel j).val := by
    dsimp [bad']
    split_ifs with hl
    · simp [f]
    · simpa using le_of_not_gt hl
  have allGood := sum_le_sum (s:=univ) (fun j _ => each j)
  have lower : (m:ℝ)*w/2 ≤ ∑ j, f (sel j).val := by
    simp only [←Finset.mul_sum,Finset.sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at allGood
    nlinarith only [allGood,mul_le_mul_of_nonneg_left half.le hw]
  calc
    _ ≤ ∑ j, f (sel j).val := lower
    _ ≤ ∑ j : ↥(pick T e),f j.val := sum_emb sel (fun x => f x.val) (fun x => by dsimp [f]; positivity)
    _ = ∑ x∈pick T e,f x := (pick T e).sum_coe_sort _
    _ ≤ ∑ x∈starts T T e,f x := sum_le_sum_of_subset_of_nonneg (pick_subset T e)
      (fun x _ _ => by dsimp [f]; positivity)

end Erdos142ResidualTrials

namespace Erdos142AffineSampling
open Finset
variable {F : Type*} [Field F] [Fintype F]
/-- Summed squared deviation, using exact pairwise independence of distinct sites. -/
theorem sum_square_centered (T : Finset F) (f : F → ℝ) (h : ∑ z, f z = 0) :
    ∑ u : F × F, (∑ x ∈ T, f (ev u x))^2 =
      T.card * (Fintype.card F * ∑ z : F, (f z)^2) := by
  classical
  have pair (x y : F) :
      ∑ u : F × F, f (ev u x) * f (ev u y) =
        if x=y then Fintype.card F * ∑ z : F, (f z)^2 else 0 := by
    split_ifs with eq
    · subst y
      calc
        _ = ∑ u : F × F, (f (ev u x))^2 := by simp only [pow_two]
        _ = _ := sum_one x (fun z => (f z)^2)
    · rw [sum_two eq, h, zero_mul]
  calc
    _ = ∑ u : F × F, ∑ x ∈ T, ∑ y ∈ T, f (ev u x) * f (ev u y) := by
      simp only [pow_two, sum_mul, mul_sum]
      congr 1
      funext u
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      exact mul_comm _ _
    _ = ∑ x ∈ T, ∑ y ∈ T, ∑ u : F × F, f (ev u x) * f (ev u y) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by simp [pair]

/-- Counting Chebyshev inequality in the unnormalized uniform sample space. -/
theorem large_deviations (T : Finset F) (f : F → ℝ) (h : ∑ z, f z = 0)
    (a : ℝ) (ha : 0 ≤ a) :
    ((univ.filter fun u : F × F => a ≤ |∑ x ∈ T, f (ev u x)|).card : ℝ) * a^2 ≤
      T.card * (Fintype.card F * ∑ z : F, (f z)^2) := by
  classical
  let bad := univ.filter fun u : F × F => a ≤ |∑ x ∈ T, f (ev u x)|
  change (bad.card : ℝ) * a^2 ≤ _
  calc
    _ = ∑ _u ∈ bad, a^2 := by simp
    _ ≤ ∑ u ∈ bad, (∑ x ∈ T, f (ev u x))^2 := by
      apply sum_le_sum
      intro u hu
      have hb := (mem_filter.mp hu).2
      change a ≤ |∑ x ∈ T, f (ev u x)| at hb
      simpa only [sq_abs] using pow_le_pow_left₀ ha hb 2
    _ ≤ ∑ u : F × F, (∑ x ∈ T, f (ev u x))^2 := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := sum_square_centered T f h

theorem centered_indicator (S : Finset F) :
    ∑ x : F, (indicator S x - (S.card : ℝ) / Fintype.card F) = 0 := by
  classical
  have hp : (Fintype.card F : ℝ) ≠ 0 := by positivity
  simp [sum_sub_distrib, zz5]
  field_simp
  ring

theorem indicator_energy (S : Finset F) :
    ∑ x : F, (indicator S x - (S.card : ℝ) / Fintype.card F)^2 ≤ (S.card : ℝ) := by
  classical
  let b := (S.card : ℝ) / Fintype.card F
  have hp : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hmean : (Fintype.card F : ℝ) * b = S.card := by
    dsimp [b]
    field_simp
  have hs (x : F) : (indicator S x)^2 = indicator S x := by
    unfold indicator
    split_ifs <;> norm_num
  calc
    _ = ∑ x : F, (indicator S x - (2*b)*indicator S x + b^2) := by
      apply sum_congr rfl
      intro x _
      change (indicator S x-b)^2 = _
      nlinarith [hs x]
    _ = S.card - (2*b)*S.card + Fintype.card F * b^2 := by
      simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, zz5]
    _ ≤ _ := by
      nlinarith [mul_nonneg (show 0 ≤ (Fintype.card F : ℝ) by positivity) (sq_nonneg b),
        congrArg (fun z : ℝ => z*b) hmean]

/-- At most the usual Chebyshev fraction of random affine maps have far fewer
intersections than expected on a fixed test set. -/
theorem weak_intersections (T S : Finset F) :
    let b := (S.card : ℝ) / Fintype.card F
    let mu := (T.card : ℝ) * b
    ((univ.filter fun u : F × F => (∑ x ∈ T, indicator S (ev u x)) ≤ mu/2).card : ℝ) *
      (mu/2)^2 ≤ T.card * (Fintype.card F * (S.card : ℝ)) := by
  classical
  intro b mu
  let f := fun z : F => indicator S z - b
  have hf : ∑ z : F, f z = 0 := centered_indicator S
  have hmu : 0 ≤ mu/2 := by dsimp [mu,b]; positivity
  have hb : (univ.filter fun u : F × F =>
      (∑ x ∈ T, indicator S (ev u x)) ≤ mu/2) ⊆
      (univ.filter fun u : F × F => mu/2 ≤ |∑ x ∈ T, f (ev u x)|) := by
    intro u hu
    have h := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hh : (∑ x ∈ T, f (ev u x)) = (∑ x ∈ T, indicator S (ev u x))-mu := by
      simp [f,mu,sum_sub_distrib]
    rw [hh]
    exact (by linarith : mu/2 ≤ -((∑ x ∈ T, indicator S (ev u x))-mu)).trans (neg_le_abs _)
  have hcount := Finset.card_le_card hb
  have hr := large_deviations T f hf _ hmu
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (sq_nonneg _)
    _ ≤ _ := hr
    _ ≤ _ := by
      gcongr
      exact indicator_energy S

end Erdos142AffineSampling

namespace Erdos142WeakOverlap
open Finset Erdos142FiberCRT Erdos142AffineSampling
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem invertible_card (S : Finset F) {a : F×F} (ha : a.1≠0) : (fiber S a).card=S.card := by
  classical
  have im : (fiber S a).image (ev a)=S := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simpa [fiber,ha,ev] using hx
    · intro hy
      let x := (y-a.2)/a.1
      have ex : ev a x=y := by dsimp [x,ev]; field_simp; ring
      have hmem : ev a x∈S := ex.symm ▸ hy
      exact mem_image.mpr ⟨x, by simpa [fiber,ha,ev] using hmem,ex⟩
  calc
    _ = ((fiber S a).image (ev a)).card := (card_image_of_injective _
      (fun x y he => mul_left_cancel₀ ha (add_right_cancel he))).symm
    _ = _ := congrArg card im

theorem intersect_sum (A S : Finset F) (v : F) {a : F×F} (ha : a.1≠0) :
    let T := A.map (show F↪F from ⟨fun x => x+v,fun _ _ eq => add_right_cancel eq⟩)
    ∑ z∈T, indicator S (ev a z) = ((starts A (fiber S a) v).card:ℝ) := by
  classical
  intro T
  simp only [T,sum_map,indicator,ev,starts,fiber,if_neg ha,mem_filter,
    mem_univ,true_and]
  exact sum_boole _ _

private theorem sheet (S T : Finset F) (hs : 0< S.card) (ht : T.card=S.card) :
    (𝔼 u : F×F, if (∑ x∈T, indicator S (ev u x))≤(S.card:ℝ)^2/(2*Fintype.card F)
      then (1:ℝ) else 0) ≤ 4*(Fintype.card F:ℝ)/(S.card:ℝ)^2 := by
  classical
  let s : ℝ := S.card
  let p : ℝ := Fintype.card F
  have sp : 0< s := by dsimp [s]; exact_mod_cast hs
  have pp : 0< p := by dsimp [p]; positivity
  have he := weak_intersections T S
  dsimp only at he
  rw [ht] at he
  change ((univ.filter fun u : F×F => (∑ x∈T,indicator S (ev u x))≤ s*(s/p)/2).card:ℝ)*
    (s*(s/p)/2)^2 ≤ s*(p*s) at he
  rw [show s*(s/p)/2=s^2/(2*p) by ring] at he
  let B := univ.filter fun u : F×F => (∑ x∈T,indicator S (ev u x))≤ s^2/(2*p)
  change (B.card:ℝ)*(s^2/(2*p))^2 ≤ s*(p*s) at he
  rw [div_pow,←mul_div_assoc] at he
  have HH := (div_le_iff₀ (by positivity)).mp he
  rw [Fintype.expect_eq_sum_div_card,sum_boole,Fintype.card_prod,Nat.cast_mul]
  change (B.card:ℝ)/(p*p)≤4*p/s^2
  apply (div_le_div_iff₀ (mul_pos pp pp) (sq_pos_of_pos sp)).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos sp)).mp
  nlinarith only [HH]

theorem zero_rate :
    (𝔼 u : F×F, if u.1=0 then (1:ℝ) else 0) = 1/(Fintype.card F:ℝ) := by
  classical
  rw [←univ_product_univ,expect_product]
  change (𝔼 a : F, 𝔼 _b : F, if a=0 then (1:ℝ) else 0) = _
  have inner (a : F) : (𝔼 _b : F, if a=0 then (1:ℝ) else 0)=(if a=0 then 1 else 0) :=
    Fintype.expect_const _
  simp_rw [inner]
  simp

/-- A single random edge has error probability at most six times the reciprocal
of its natural overlap scale, with zero slopes already treated as empty fibers. -/
theorem weak_edge (S : Finset F) (hs : 0< S.card) (v : F) :
    (𝔼 u : (F×F)×(F×F), if ((starts (fiber S u.1) (fiber S u.2) v).card:ℝ)
      < (S.card:ℝ)^2/(2*Fintype.card F) then (1:ℝ) else 0) ≤
      6*(Fintype.card F:ℝ)/(S.card:ℝ)^2 := by
  classical
  let p : ℝ := Fintype.card F
  let s : ℝ := S.card
  let w := s^2/(2*p)
  have sp : 0< s := by dsimp [s]; exact_mod_cast hs
  have pp : 0< p := by dsimp [p]; positivity
  let bad (a b : F×F) : ℝ := if ((starts (fiber S a) (fiber S b) v).card:ℝ)< w then 1 else 0
  let zero (a : F×F) : ℝ := if a.1=0 then 1 else 0
  have zeromean : (𝔼 a : F×F,zero a)=1/p := zero_rate
  have row (a : F×F) : (𝔼 b : F×F,bad a b)≤ zero a+1/p+4*p/s^2 := by
    by_cases ha : a.1=0
    · have h₁ : (𝔼 b : F×F,bad a b)≤1 := by
        calc
          _ ≤ 𝔼 _b : F×F,(1:ℝ) := expect_le_expect (fun b _ => by dsimp [bad]; split <;> norm_num)
          _ = _ := Fintype.expect_const _
      simp only [zero,if_pos ha]
      linarith [one_div_pos.mpr pp,div_nonneg (show 0≤4*p by positivity) (sq_nonneg s)]
    · let T := (fiber S a).map (show F↪F from ⟨fun x => x+v,fun _ _ eq => add_right_cancel eq⟩)
      have ht : T.card=S.card := by simpa [T] using invertible_card S ha
      let raw (b : F×F) : ℝ := if (∑ x∈T,indicator S (ev b x))≤ w then 1 else 0
      have each (b : F×F) : bad a b≤ zero b+raw b := by
        by_cases hb : b.1=0
        · dsimp [bad,zero,raw]
          split_ifs <;> norm_num
        · have eq := intersect_sum (fiber S a) S v hb
          change (∑ z∈T, indicator S (ev b z))=_ at eq
          simp only [zero,if_neg hb,zero_add,raw,eq,bad]
          by_cases hl : ((starts (fiber S a) (fiber S b) v).card:ℝ)< w
          · simp [hl,hl.le]
          · rw [if_neg hl]; split <;> norm_num
      calc
        _ ≤ 𝔼 b : F×F,(zero b+raw b) := expect_le_expect (fun b _ => each b)
        _ = 1/p+𝔼 b : F×F,raw b := by rw [expect_add_distrib,zeromean]
        _ ≤ 1/p+4*p/s^2 := add_le_add_right (sheet S T hs ht) _
        _ = _ := by simp [zero,ha]
  rw [←univ_product_univ,expect_product]
  change (𝔼 a : F×F, 𝔼 b : F×F,bad a b) ≤ 6*p/s^2
  calc
    _ ≤ 𝔼 a : F×F,(zero a+1/p+4*p/s^2) := expect_le_expect (fun a _ => row a)
    _ = 1/p+1/p+4*p/s^2 := by rw [expect_add_distrib,expect_add_distrib,zeromean]; simp
    _ ≤ _ := by
      have hp : s≤ p := by dsimp [s,p]; exact_mod_cast (card_le_univ S)
      have h : 1/p ≤ p/s^2 := (div_le_div_iff₀ pp (sq_pos_of_pos sp)).mpr (by
        nlinarith only [pow_le_pow_left₀ sp.le hp 2])
      calc
        _ ≤ p/s^2+p/s^2+4*p/s^2 := by gcongr
        _ = _ := by ring

end Erdos142WeakOverlap

namespace Erdos142NonzeroShift

open Finset Erdos142FiberCRT Erdos142ResidualTrials Erdos142WeakOverlap
open scoped BigOperators Classical

/-- One random assignment to the unreserved labels supplies all horizontal
nonzero differences and every vertical difference at the same time. -/
theorem all_nonzero {b p : ℕ} [NeZero b] [Fact p.Prime]
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hs : 0< S.card)
    (m : ℕ) (hm : 0< m) (rich : ∀ e : ZMod b, e≠0 → 4*m≤(starts T T e).card)
    (budget : (b:ℝ)*p*(6*p/(S.card:ℝ)^2)^2 < 1/4) :
    ∃ u : ZMod b→ZMod p × ZMod p, ∀ e : ZMod b, e≠0 → ∀ v : ZMod p,
      (m:ℝ)*S.card^2/(4*p) ≤
        ∑ x∈starts T T e, ((starts (fiber S (u x)) (fiber S (u (x+e))) v).card:ℝ) := by
  obtain ⟨u,all⟩ := many_residual T hT (fiber S) m hm rich
    (w:=(S.card:ℝ)^2/(2*p)) (ε:=6*p/(S.card:ℝ)^2) (by positivity)
    (fun v => by simpa only [ZMod.card] using weak_edge S hs v)
    (by simpa only [Fintype.card_prod,ZMod.card,Nat.cast_mul] using budget)
  refine ⟨u,fun e he v => ?_⟩
  convert all e he v using 1
  ring

end Erdos142NonzeroShift

/- Prime fibers for the density comparison, using the interval partition lemmas
in @mucoucah's reduction. -/
namespace Erdos142PrimeFiber
open Erdos142 Finset Erdos142FiniteInterval

/-- In a short arc, an equality of two midpoint sums modulo p is integral. -/
theorem short_midpoint {p L x y z : ℕ} (hL : 2*L < p) (hx : x≤ L) (hy : y≤ L) (hz : z≤ L)
    (he : (x : ZMod p) + z = 2*y) : x+z=2*y := by
  have hs : ((x+z:ℕ) : ZMod p) = ((2*y:ℕ):ZMod p) := by simpa using he
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hs
  simpa only [Nat.mod_eq_of_lt (by omega : x+z< p), Nat.mod_eq_of_lt (by omega : 2*y< p)] using hm

/-- Cast a finite four-term-free subset of a short integer interval to its
cyclic version. The modulus may be composite. -/
theorem short_cyclic {p L : ℕ} (hL : 2*L < p) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 L) (hf : (A : Set ℕ).IsAPOfLengthFree 4) :
    let S := A.image (fun x : ℕ => (x : ZMod p))
    S.card=A.card ∧
      ∀ a d : ZMod p, (∀ i:ℕ, i<4 → a+(i:ZMod p)*d∈S) → d=0 := by
  classical
  intro S
  have bound {x} (hx : x∈A) : x≤ L := (mem_Icc.mp (hA hx)).2
  refine ⟨Finset.card_image_of_injOn (fun x hx y hy h => ?_),?_⟩
  · have hm := (ZMod.natCast_eq_natCast_iff' x y p).mp h
    simpa only [Nat.mod_eq_of_lt (by have := bound hx; omega : x< p),
      Nat.mod_eq_of_lt (by have := bound hy; omega : y< p)] using hm
  · intro a d hall
    obtain ⟨x,hx,ex⟩ := mem_image.mp (hall 0 (by decide))
    obtain ⟨y,hy,ey⟩ := mem_image.mp (hall 1 (by decide))
    obtain ⟨z,hz,ez⟩ := mem_image.mp (hall 2 (by decide))
    obtain ⟨w,hw,ew⟩ := mem_image.mp (hall 3 (by decide))
    norm_num at ex ey ez ew
    have h₁ := short_midpoint hL (bound hx) (bound hy) (bound hz)
      (by rw [ex,ey,ez]; ring)
    have h₂ := short_midpoint hL (bound hy) (bound hz) (bound hw)
      (by rw [ey,ez,ew]; ring)
    have free := (zz8 (by decide : 1<4)).mp hf
    have forward {u v r t : ℕ} (hu : u∈A) (hv : v∈A) (hr : r∈A) (ht : t∈A)
        (h₁ : u+r=2*v) (h₂ : v+t=2*r) (inc : u< v) : False := by
      apply free
      refine ⟨u,v-u,by omega,?_⟩
      intro i hi
      change u+i*(v-u)∈A
      interval_cases i <;> first | (convert hu using 1; omega) | (convert hv using 1; omega) |
        (convert hr using 1; omega) | (convert ht using 1; omega)
    have hxy : x=y := by
      rcases lt_trichotomy x y with lt|eq|gt
      · exact (forward hx hy hz hw h₁ h₂ lt).elim
      · exact eq
      · exact (forward hw hz hy hx (by omega) (by omega) (by omega)).elim
    rw [← hxy, ex] at ey
    exact (add_left_cancel (show a+d=a+0 by simpa using ey.symm) : d=0)

/-- A cyclically four-free fiber retaining a constant fraction of the true extremal density. -/
theorem prime_fiber_large (n p : ℕ) (hp : 8 ≤ p) (hn : p ≤ n) :
    ∃ S : Finset (ZMod p), 2≤ S.card ∧
      (∀ a d : ZMod p, (∀ i:ℕ, i<4 → a+(i:ZMod p)*d∈S) → d=0) ∧
      p * r 4 n ≤ 16*n*S.card := by
  let L := p/4
  have hL : 0< L := by dsimp [L]; omega
  have small : 2*L < p := by dsimp [L]; omega
  obtain ⟨A,hA,hf,hcard⟩ := zz4 (by decide : 1<4) L
  obtain ⟨card,free⟩ := short_cyclic small A hA hf
  have pairfree : ((Icc 1 2 : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
    apply (zz8 (by decide : 1<4)).mpr
    rintro ⟨a,d,hd,terms⟩
    have h₀ := (mem_Icc.mp (terms 0 (by decide))).1
    have h₃ := (mem_Icc.mp (terms 3 (by decide))).2
    omega
  have hcard2 := card_le_r (S:=Icc 1 2) (N:=2) (k:=4) (by rfl) pairfree
  norm_num [Nat.card_Icc] at hcard2
  have two : 2 ≤ r 4 L := hcard2.trans (r_mono (by decide : 1<4) (by dsimp [L]; omega))
  refine ⟨A.image _,by rw [card,←hcard]; exact two,free,?_⟩
  rw [card,←hcard]
  let t := n/L+1
  have cover : n≤ t*L := by
    have hnmod := Nat.mod_lt n hL
    have hh := Nat.mod_add_div n L
    dsimp [t]
    rw [Nat.add_mul,Nat.mul_comm (n/L)]
    omega
  have upper := (r_mono (by decide : 1<4) cover).trans (r_mul_le (by decide : 1<4) L t)
  have ht : t*L ≤ 2*n := by
    have hdiv := Nat.div_mul_le_self n L
    dsimp [t]
    rw [Nat.add_mul]
    have : L≤ n := (Nat.div_le_self _ _).trans hn
    omega
  have hpL : p ≤ 8*L := by dsimp [L]; omega
  calc
    _ ≤ p * (t*r 4 L) := Nat.mul_le_mul_left _ upper
    _ ≤ (8*L)*(t*r 4 L) := Nat.mul_le_mul_right _ hpL
    _ = 8*(t*L)*r 4 L := by ring
    _ ≤ 16*n*r 4 L := Nat.mul_le_mul_right _ (by omega)

/-- The prime can be fitted to the modulus window required by the official geometric lift. -/
theorem bertrand_scale (n K b : ℕ) (hK : 0< K) (hb : 0< b)
    (hn : 4*K*b*max b 32 ≤ n) :
    ∃ p, p.Prime ∧ b.Coprime p ∧ 32≤ p ∧ 2*K*(b*p)≤ n ∧ n≤16*K*(b*p) := by
  let q := n/(4*K*b)
  have hpos : 0<4*K*b := by positivity
  have hq : max b 32 ≤ q := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    simpa [Nat.mul_comm] using hn
  obtain ⟨p,hprime,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have hbq : b≤ q := (le_max_left _ _).trans hq
  have cop := hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb (hbq.trans_lt hlo))
  refine ⟨p,hprime,cop.symm,by omega,?_,?_⟩
  · have hmul := Nat.mul_le_mul_left (2*K*b) hhi
    have hdiv := Nat.div_mul_le_self n (4*K*b)
    change q*(4*K*b)≤ n at hdiv
    calc
      _ = (2*K*b)*p := by ring
      _ ≤ (2*K*b)*(2*q) := hmul
      _ = q*(4*K*b) := by ring
      _ ≤ n := hdiv
  · have h : n < p*(4*K*b) := (Nat.div_lt_iff_lt_mul hpos).mp hlo
    calc
      _ ≤ p*(4*K*b) := h.le
      _ = 4*(K*(b*p)) := by ring
      _ ≤ 16*K*(b*p) := by nlinarith
end Erdos142PrimeFiber

/- The second finite stage at the original interval density. -/
namespace Erdos142PopularScale
open Erdos142 Erdos142FiberCRT Erdos142DigitPower Erdos142PrimeFiber

/-- Round a desired sample count up to a digit power, losing at most one base. -/
theorem power_cover {R X : ℝ} (hR : 1< R) (hX : 1≤ X) :
    ∃ t : ℕ, X≤ R^t ∧ R^t≤ R*X := by
  have existsT : ∃ t : ℕ, X≤ R^t :=
    ((tendsto_pow_atTop_atTop_of_one_lt hR).eventually_ge_atTop X).exists
  let t := Nat.find existsT
  refine ⟨t,Nat.find_spec existsT,?_⟩
  cases ht : t with
  | zero =>
    simp only [pow_zero]
    exact hX.trans (le_mul_of_one_le_left (by linarith) hR.le)
  | succ j =>
    have he : j < Nat.find existsT := by change j< t; omega
    have bound : R^j < X := lt_of_not_ge (Nat.find_min existsT he)
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left bound.le (by linarith)

/-- If the base modulus is at most R^(1+η), the fraction of label
representations remaining after t digits loses at most (R X)^η. -/
theorem digit_loss {B R X η : ℝ} (hB : 0< B) (hr : 1< R) (hX : 1≤ X)
    (heta : 0<η) (base : Real.log B≤(1+η)*Real.log R) :
    ∃ t : ℕ, X≤ R^t ∧ R^t≤ R*X ∧
      B^t≤(R*X)^(1+η) ∧ B^t≤ R^t*(R*X)^η := by
  obtain ⟨t,lo,hi⟩ := power_cover hr hX
  have hr0 : 0< R := by linarith
  have hbr : B≤ R^(1+η) := by
    rw [Real.rpow_def_of_pos hr0,←Real.log_le_iff_le_exp hB]
    linarith
  have pb : B^t≤(R^t:ℝ)^(1+η) := by
    have h := pow_le_pow_left₀ hB.le hbr t
    simpa only [←Real.rpow_natCast,←Real.rpow_mul hr0.le,mul_comm (1+η) (t:ℝ)] using h
  have pbr : (R^t:ℝ)^(1+η)=R^t*(R^t:ℝ)^η := by
    rw [Real.rpow_add (by positivity),Real.rpow_one]
  refine ⟨t,lo,hi,pb.trans (Real.rpow_le_rpow (by positivity) hi (by positivity)),?_⟩
  rw [pbr] at pb
  exact pb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi heta.le) (by positivity))

end Erdos142PopularScale

namespace Erdos142DeterministicSelf

open Finset Erdos142FiberCRT Erdos142AffineSampling Erdos142AffineCardMeans
open scoped Classical
variable {F : Type*} [Field F] [Fintype F]

theorem sum_translate (f : F→ℝ) (a : F) : ∑ x : F, f (x+a) = ∑ x : F, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

set_option maxHeartbeats 1000000 in
theorem shifted_dot (S : Finset F) (v i j : F) :
    (∑ x : F, indicator S (x+i*v)*indicator S (x+j*v)) =
      ((starts S S ((j-i)*v)).card:ℝ) := by
  let h := (j-i)*v
  calc
    _ = ∑ x : F, (fun y => indicator S y*indicator S (y+h)) (x+i*v) := by
      apply sum_congr rfl
      intro x _
      have hh : x+i*v+h=x+j*v := by dsimp [h]; ring
      simp only [hh]
    _ = ∑ y : F, indicator S y*indicator S (y+h) :=
      sum_translate (fun y => indicator S y*indicator S (y+h)) (i*v)
    _ = _ := by simpa only [indicator,h] using indicator_dot S S ((j-i)*v)

/-- Removing the zero-slope diagonal from the L² dilation fibers. -/
theorem dilation_count (S : Finset F) (v i j : F) :
    ((starts (fiber S (j-i,0)) (fiber S (j-i,0)) v).card:ℝ) =
      ((starts S S ((j-i)*v)).card:ℝ) - (if i=j then (S.card:ℝ) else 0) := by
  by_cases eq : i=j
  · subst j
    simp [fiber,starts]
  · have h : j-i≠0 := sub_ne_zero.mpr (fun h => eq h.symm)
    simp only [if_neg eq, sub_zero]
    apply Nat.cast_inj.mpr
    apply Finset.card_bij' (fun x _ => (j-i)*x) (fun y _ => (j-i)⁻¹*y)
    · intro x hx
      simpa [zz2,fiber,h,mul_add] using hx
    · intro x hx
      simpa [zz2,fiber,h,mul_add,←mul_assoc] using hx
    · intro x _
      simp [h]
    · intro x _
      simp [h]

set_option maxHeartbeats 1000000 in
/-- One deterministic list of |I|² slopes supplies every self-shift. -/
theorem all_shifts (I S : Finset F) (size : 2*(Fintype.card F : ℝ) ≤ I.card*(S.card:ℝ))
    (v : F) :
    (I.card:ℝ)^2*(S.card:ℝ)^2/(2*(Fintype.card F:ℝ)) ≤
      ∑ i ∈ I, ∑ j ∈ I, ((starts (fiber S (j-i,0)) (fiber S (j-i,0)) v).card:ℝ) := by
  let L := (I.card:ℝ)
  let s := (S.card:ℝ)
  let p := (Fintype.card F:ℝ)
  let Y := fun x : F => ∑ i ∈ I, indicator S (x+i*v)
  have hy : ∑ x : F, Y x = L*s := by
    dsimp [Y,L,s]
    rw [sum_comm]
    simp [sum_translate,zz5]
  have hy₂ : ∑ x : F, (Y x)^2 =
      ∑ i ∈ I, ∑ j ∈ I, ((starts S S ((j-i)*v)).card:ℝ) := by
    calc
      _ = ∑ x : F, ∑ i ∈ I, ∑ j ∈ I, indicator S (x+i*v)*indicator S (x+j*v) := by
        simp only [Y,pow_two,sum_mul,mul_sum]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x : F, indicator S (x+i*v)*indicator S (x+j*v) := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by simp only [shifted_dot]
  have cs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=Y)
  have bound : (L*s)^2 ≤ p*(∑ x : F,(Y x)^2) := by simpa [p,hy] using cs
  have diag : (∑ i ∈ I, ∑ j ∈ I, (if i=j then (S.card:ℝ) else 0)) = L*s := by
    simp [L,s]
  have eq : (∑ i∈I,∑ j∈I, ((starts (fiber S (j-i,0)) (fiber S (j-i,0)) v).card:ℝ)) =
      (∑ x : F, (Y x)^2)-L*s := by
    simp only [dilation_count,sum_sub_distrib,diag,hy₂]
  rw [eq]
  change L^2*s^2/(2*p) ≤ _
  have hp : 0< p := by dsimp [p]; positivity
  apply (div_le_iff₀ (by positivity : 0<2*p)).mpr
  have sh : 2*p≤ L*s := size
  nlinarith only [bound,mul_nonneg (show 0≤ L*s by dsimp [L,s]; positivity) (sub_nonneg.mpr sh)]
end Erdos142DeterministicSelf

namespace Erdos142MixedAnchors
open Finset Erdos142FiberCRT Erdos142DeterministicSelf
open scoped Classical
variable {G F : Type*} [AddCommGroup G] [Field F] [Fintype F]

/-- Removing D sites destroys at most twice that many starting pairs at each difference. -/
theorem remove_pairs (T D : Finset G) (e : G) :
    (starts T T e).card ≤ (starts (T\D) (T\D) e).card+2*D.card := by
  classical
  have sub : starts T T e ⊆ (starts (T\D) (T\D) e ∪ D) ∪ D.image (fun y => y-e) := by
    intro x hx
    obtain ⟨h₀,h₁⟩ := (zz2 ..).mp hx
    by_cases d₀ : x∈D
    · exact mem_union_left _ (mem_union_right _ d₀)
    by_cases d₁ : x+e∈D
    · exact mem_union_right _ (mem_image.mpr ⟨x+e,d₁,by simp⟩)
    exact mem_union_left _ (mem_union_left _ ((zz2 ..).mpr
      ⟨mem_sdiff.mpr ⟨h₀,d₀⟩,mem_sdiff.mpr ⟨h₁,d₁⟩⟩))
  exact (card_le_card sub).trans (by
    have h₀ := card_union_le (starts (T\D) (T\D) e) D
    have h₁ := card_union_le (starts (T\D) (T\D) e ∪ D) (D.image (fun y => y-e))
    have h₂ := card_image_le (s:=D) (f:=fun y => y-e)
    omega)

noncomputable def weight (A : G→Finset F) (e : G) (v : F) (x : G) : ℝ :=
  (starts (A x) (A (x+e)) v).card

/-- Use a fixed square of dilation fibers for self-shifts, and an independently
chosen assignment on the remaining labels for all nonzero label shifts. -/
theorem mixed (T : Finset G) (I S : Finset F)
    (rich : ∀ e, 8*I.card^2≤(starts T T e).card)
    (size : 2*(Fintype.card F : ℝ)≤ I.card*(S.card:ℝ))
    (sample : ∀ R : Finset G, R⊆T → (∀ e, 4*I.card^2≤(starts R R e).card) →
      ∃ u : G→F×F, ∀ e, e≠0 → ∀ v,
        (I.card:ℝ)^2*(S.card:ℝ)^2/(4*(Fintype.card F:ℝ)) ≤
          ∑ x∈starts R R e, weight (fun x => fiber S (u x)) e v x) :
    ∃ a : G→F×F, ∀ e v, (I.card:ℝ)^2*(S.card:ℝ)^2/(4*(Fintype.card F:ℝ)) ≤
      ∑ x∈starts T T e, weight (fun x => fiber S (a x)) e v x := by
  classical
  have ct : Fintype.card (I × I) ≤ T.card := by
    simp only [Fintype.card_prod,Fintype.card_coe]
    have h := (rich 0).trans (starts_card_le T T 0)
    rw [sq] at h
    omega
  obtain ⟨label,belongs⟩ := Function.Embedding.exists_of_card_le_finset (α := I × I) ct
  let D := univ.map label
  let R := T\D
  have cardD : D.card=I.card^2 := by simp [D,pow_two]
  have subD : D⊆T := by
    intro x hx
    obtain ⟨z,_,hz⟩ := mem_map.mp hx
    exact belongs ⟨z,hz⟩
  have subR : R⊆T := sdiff_subset
  have retained (e : G) : 4*I.card^2 ≤ (starts R R e).card := by
    have raw := remove_pairs T D e
    rw [cardD] at raw
    change _≤(starts R R e).card+_ at raw
    have h := rich e
    omega
  obtain ⟨u,hu⟩ := sample R subR retained
  let fixed := fun z : I × I => (z.2.val-z.1.val,(0:F))
  let a (x : G) : F×F := if h : ∃ z, label z=x then fixed h.choose else u x
  have on (z : I × I) : a (label z)=fixed z := by
    have h : ∃ w, label w = label z := ⟨z,rfl⟩
    simp only [a,dif_pos h]
    rw [label.injective h.choose_spec]
  have off {x : G} (hx : x∈R) : a x=u x := by
    have h : ¬ ∃ z, label z=x := by
      rintro ⟨z,rfl⟩
      exact (mem_sdiff.mp hx).2 (mem_map.mpr ⟨z,mem_univ _,rfl⟩)
    exact dif_neg h
  refine ⟨a,?_⟩
  intro e v
  let W := weight (fun x => fiber S (a x)) e v
  have nonneg (x : G) : 0≤ W x := by dsimp [W,weight]; positivity
  by_cases ez : e=0
  · subst e
    let cf (i j : F) : ℝ := (starts (fiber S (j-i,0)) (fiber S (j-i,0)) v).card
    have eq : (∑ x∈D, W x) = ∑ i∈I, ∑ j∈I, cf i j := by
      simp only [D,sum_map,W,weight,add_zero,on]
      change (∑ z : I×I, cf z.1 z.2) = _
      rw [Fintype.sum_prod_type]
      simp only [I.sum_coe_sort]
      exact I.sum_coe_sort (fun i => ∑ j∈I, cf i j)
    have sub : D ⊆ starts T T 0 := by simpa [starts] using subD
    have det := all_shifts I S size v
    have hp : 0 < (Fintype.card F : ℝ) := by positivity
    calc
      _ ≤ (I.card:ℝ)^2*(S.card:ℝ)^2/(2*(Fintype.card F:ℝ)) := by
        gcongr; linarith
      _ ≤ ∑ i∈I, ∑ j∈I, cf i j := det
      _ = ∑ x∈D,W x := eq.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nonneg x)
  · have same : (∑ x∈starts R R e, weight (fun x => fiber S (u x)) e v x) =
        ∑ x∈starts R R e, W x := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨h₀,h₁⟩ := (zz2 ..).mp hx
      simp only [weight,W,off h₀,off h₁]
    have sub : starts R R e⊆ starts T T e := by
      intro x hx
      obtain ⟨h₀,h₁⟩ := (zz2 ..).mp hx
      exact (zz2 ..).mpr ⟨subR h₀,subR h₁⟩
    exact (hu e ez v).trans (same.le.trans
      (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nonneg x)))
end Erdos142MixedAnchors

/- Behrend provides the room for all auxiliary prime and sampling parameters. -/
namespace Erdos142DensityFloor
open Erdos142 Finset Erdos142FiniteInterval

theorem roth_le_four (N : ℕ) : rothNumberNat N ≤ r 4 N := by
  classical
  obtain ⟨A,ha,hc,hf⟩ := rothNumberNat_spec N
  let S := A.map (addLeftEmbedding 1)
  have hs : S.card = rothNumberNat N := by simpa [S] using hc
  rw [←hs]
  apply card_le_r
  · rintro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    have hb := mem_range.mp (ha hy)
    change 1+y∈Icc 1 N
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [zz8 (by decide : 1<4)]
    rintro ⟨x,d,hd,hap⟩
    have term (i : ℕ) (hi : i<4) : ∃ b∈A, 1+b=x+i*d := mem_map.mp (hap i hi)
    obtain ⟨a,ha,ea⟩ := term 0 (by decide)
    obtain ⟨b,hb,eb⟩ := term 1 (by decide)
    obtain ⟨c,hc,ec⟩ := term 2 (by decide)
    simp only [zero_mul,one_mul,add_zero] at ea eb
    have he := hf ha hb hc (by omega)
    omega

/-- Any fixed multiple of the sixteenth power of reciprocal extremal
density eventually fits inside the interval length. This uses only Behrend. -/
theorem eventual_room (C : ℝ) (hC : 1≤ C) : ∃ n₀:ℕ, ∀ n≥ n₀,
    1< n ∧ 0<(r 4 n:ℝ) ∧ 1≤(n:ℝ)/r 4 n ∧ C*((n:ℝ)/r 4 n)^16< n := by
  have cp : 0< C := lt_of_lt_of_le zero_lt_one hC
  let B := 66+Real.log C
  have cL : 0≤ Real.log C := Real.log_nonneg hC
  have posB : 0≤ B := by dsimp [B]; linarith
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (Real.exp (B^2)+2)
  refine ⟨n₀,?_⟩
  intro n hn
  have nr : (n₀:ℝ)≤ n := by exact_mod_cast hn
  have ne : Real.exp (B^2)<(n:ℝ) := by linarith
  have ng : 1<(n:ℝ) := by linarith [Real.exp_pos (B^2)]
  have np : 0<(n:ℝ) := by linarith
  have hl : B^2 < Real.log (n:ℝ) := (Real.lt_log_iff_exp_lt np).mpr ne
  have logpos := Real.log_nonneg ng.le
  let q := Real.sqrt (Real.log (n:ℝ))
  have qs : q^2 = Real.log (n:ℝ) := Real.sq_sqrt logpos
  have hq : B< q := by
    have := Real.sqrt_nonneg (Real.log (n:ℝ))
    dsimp [q] at *
    nlinarith
  have qaq : Real.log C+64*q < Real.log (n:ℝ) := by
    dsimp [B] at hq
    nlinarith [mul_nonneg (show 0≤ q-1 by linarith) (show 0≤ q-64 by linarith)]
  have root : (n:ℝ)*Real.exp (-4*q) ≤ (r 4 n:ℝ) :=
    (Behrend.roth_lower_bound (N:=n)).trans (by exact_mod_cast roth_le_four n)
  have rp : 0<(r 4 n:ℝ) := lt_of_lt_of_le (mul_pos np (Real.exp_pos _)) root
  have hu : (n:ℝ)/r 4 n ≤ Real.exp (4*q) := by
    apply (div_le_iff₀ rp).mpr
    rw [show -4*q=-(4*q) by ring,Real.exp_neg] at root
    calc
      _ = Real.exp (4*q)*((n:ℝ)*(Real.exp (4*q))⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left root (Real.exp_nonneg _)
  obtain ⟨A,hA,_,ha⟩ := zz4 (by decide : 1<4) n
  have rr : r 4 n≤ n := by simpa [ha] using card_le_card hA
  refine ⟨by exact_mod_cast ng,rp,(one_le_div rp).mpr (by exact_mod_cast rr),?_⟩
  calc
    _ ≤ C*(Real.exp (4*q))^16 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 16) cp.le
    _ = Real.exp (Real.log C+64*q) := by
      have eq : 64*q = ((16:ℕ):ℝ)*(4*q) := by norm_num; ring
      rw [eq,Real.exp_add,Real.exp_log cp,Real.exp_nat_mul]
    _ < n := (Real.lt_log_iff_exp_lt np).mp qaq

end Erdos142DensityFloor

namespace Erdos142ScaleArithmetic

/-- A single polynomial slack in the interval length supplies Bertrand's prime,
the square of reserved labels, and the union bound over all field shifts. -/
theorem prepare {N K A U H L : ℝ} (k : 1≤ K) (a : 1≤ A) (u : 1≤ U)
    (hH : 0< H) (hcap : H≤ A*U^4) (Lpos : 0< L) (Lcap : L≤65*U)
    (room : 1000000000000*K*A^2*U^16< N) :
    4*K*H*max H 32 ≤ N ∧ ∀ p s : ℝ, 0< p → N≤16*K*H*p →
      p≤16*U*s → 64*U≤ L →
      L≤ p ∧ 2*p≤ L*s ∧ 144*H*p^3< s^4 := by
  have kp : 0< K := by linarith
  have ap : 0< A := by linarith
  have up : 0< U := by linarith
  have au : 1≤ A*U^4 := one_le_mul_of_one_le_of_one_le a (one_le_pow₀ u)
  have maxcap : max H 32 ≤ 32*(A*U^4) := max_le (by linarith) (by linarith)
  have roomy {D : ℝ} {i : ℕ} (hd : 0≤ D) (d : D≤1000000000000) (hi : i≤16) :
      D*K*A^2*U^i< N := by
    apply lt_of_le_of_lt _ room
    gcongr
  constructor
  · calc
      _ ≤ 4*K*(A*U^4)*(32*(A*U^4)) := by gcongr
      _ = 128*K*A^2*U^8 := by ring
      _ ≤ _ := (roomy (by norm_num) (by norm_num) (by decide)).le
  · intro p s pp scale density length
    have sp : 0< s := pos_of_mul_pos_right (pp.trans_le density) (by positivity)
    have coarse : 16*K*H*(144*H*(16*U)^4) < N := by
      calc
        _ ≤ 16*K*(A*U^4)*(144*(A*U^4)*(16*U)^4) := by gcongr
        _ = 150994944*K*A^2*U^12 := by ring
        _ < _ := roomy (by norm_num) (by norm_num) (by decide)
    have bigp : 144*H*(16*U)^4 < p :=
      (mul_lt_mul_iff_right₀ (show 0<16*K*H by positivity)).mp (coarse.trans_le scale)
    have lp : L≤ p := by
      apply (mul_le_mul_iff_right₀ (show 0<16*K*H by positivity)).mp
      calc
        _ ≤ 16*K*(A*U^4)*(65*U) := by gcongr
        _ = 1040*K*A*U^5 := by ring
        _ ≤ 1040*K*A^2*U^5 := by gcongr; nlinarith
        _ ≤ N := (roomy (by norm_num) (by norm_num) (by decide)).le
        _ ≤ _ := scale
    refine ⟨lp,by nlinarith [mul_le_mul_of_nonneg_right length sp.le],?_⟩
    have bound := pow_le_pow_left₀ pp.le density 4
    have h := mul_lt_mul_of_pos_right bigp (show 0< p^3 by positivity)
    apply (mul_lt_mul_iff_right₀ (show 0<(16*U)^4 by positivity)).mp
    nlinarith only [bound,h]

/-- Both a coarse polynomial room estimate and the sharp small density loss. -/
theorem label_caps {B R L U η ε : ℝ} (Rbig : 1≤ R) (Lbig : 1≤ L) (ubig : 1≤ U)
    (Lcap : L≤65*U) (ηpos : 0<η) (ηle : η≤1) (ηε : 2*η≤ε)
    (bound : B≤(R*(8*L^2))^(1+η)) :
    let A := (8*R*65^2)^2
    B≤ A*U^4 ∧ B≤ A*L^2*U^ε := by
  intro A
  let V := 8*R*65^2
  have u0 : 0< U := by linarith
  have l0 : 0< L := by linarith
  have r0 : 0< R := by linarith
  have v1 : 1≤ V := by dsimp [V]; nlinarith
  have x1 : 1≤ R*(8*L^2) := by nlinarith [mul_le_mul_of_nonneg_right Rbig (show 0≤8*L^2 by positivity),one_le_pow₀ Lbig (n:=2)]
  have upper : R*(8*L^2)≤ V*U^2 := by
    dsimp [V]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0.le Lcap 2) r0.le]
  constructor
  · calc
      _ ≤ (R*(8*L^2))^(1+η) := bound
      _ ≤ (R*(8*L^2))^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
      _ = (R*(8*L^2))^2 := by norm_num
      _ ≤ (V*U^2)^2 := pow_le_pow_left₀ (by positivity) upper 2
      _ = A*U^4 := by dsimp [A,V]; ring
  · have small : (R*(8*L^2))^η ≤ V*U^ε := by
      calc
        _ ≤ (V*U^2)^η := Real.rpow_le_rpow (by positivity) upper ηpos.le
        _ = V^η*U^(2*η) := by
          rw [Real.mul_rpow (by linarith) (by positivity),Real.rpow_mul u0.le]
          norm_num
        _ ≤ V^ (1:ℝ)*U^ε := by
          gcongr
        _ = _ := by rw [Real.rpow_one]
    have bv : R*8 ≤ V := by dsimp [V]; nlinarith
    calc
      _ ≤ (R*(8*L^2))^(1+η) := bound
      _ = R*(8*L^2)*(R*(8*L^2))^η := by rw [Real.rpow_add (by linarith),Real.rpow_one]
      _ ≤ R*(8*L^2)*(V*U^ε) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = (R*8)*V*L^2*U^ε := by ring
      _ ≤ V*V*L^2*U^ε := by gcongr
      _ = A*L^2*U^ε := by dsimp [A,V]; ring

/-- Convert the absolute pair count to the density at the original interval. -/
theorem final_mass {A H L p s u ε : ℝ} (a : 0< A) (hu : 0< u) (hp : 0< p)
    (hc : H≤ A*L^2*u^ε) (hd : p≤16*u*s) :
    1/(1024*A)*(H*p)*(u⁻¹)^(2+ε) ≤ L^2*s^2/(4*p) := by
  have ue : 0< u^ε := Real.rpow_pos_of_pos hu _
  have sq := pow_le_pow_left₀ hp.le hd 2
  have m := mul_le_mul_of_nonneg_left sq (sq_nonneg L)
  calc
    _ ≤ 1/(1024*A)*((A*L^2*u^ε)*p)*(u⁻¹)^(2+ε) := by gcongr
    _ = L^2*p/(1024*u^2) := by
      rw [Real.inv_rpow hu.le,Real.rpow_add hu,Real.rpow_two]
      field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [m]

end Erdos142ScaleArithmetic

namespace Erdos142FiniteSquare

open Finset Erdos142FiberCRT Erdos142FourPopulation Erdos142MixedAnchors Erdos142NonzeroShift
open scoped BigOperators Classical

/-- A square of prescribed fibers and two independent trials on the remaining labels
give one cyclic four-term-free set with many representations of every difference. -/
theorem pack {b p L : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (hL : 0< L) (hLp : L≤ p) (hs : 0<(S.card:ℝ))
    (hr : ∀e, 8*L^2≤(starts T T e).card)
    (hsize : 2*(p:ℝ)≤(L:ℝ)*S.card)
    (budget : 144*(b:ℝ)*p^3 < (S.card:ℝ)^4) :
    ∃ U : Finset (ZMod (b*p)), free 4 U ∧ ∀h,
      (L:ℝ)^2*(S.card:ℝ)^2/(4*(p:ℝ)) ≤ ((starts U U h).card:ℝ) := by
  classical
  obtain ⟨I,_,cardI⟩ := exists_subset_card_eq (show L≤(univ : Finset (ZMod p)).card by simpa using hLp)
  have bud : (b:ℝ)*p*(6*p/(S.card:ℝ)^2)^2 < 1/4 := by
    rw [div_pow,←mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [budget]
  obtain ⟨a,all⟩ := mixed T I S (by simpa only [cardI] using hr)
    (by simpa only [ZMod.card,cardI] using hsize) (by
      intro R sub retained
      have fr : free 4 R := fun x d h => hT x d (fun i hi => sub (h i hi))
      obtain ⟨u,h⟩ := all_nonzero R fr S (by exact_mod_cast hs) (L^2) (by positivity)
        (fun e _ => by simpa only [cardI] using retained e) bud
      exact ⟨u,fun e he v => by simpa only [weight,cardI,ZMod.card,Nat.cast_pow] using h e he v⟩)
  let A (x : ZMod b) := fiber S (a x)
  let V := assembly T A
  have fr : free 4 V := assembly_free_same hT A (fun x => affine_free (by decide) hS (a x))
  refine ⟨pull hc V,pull_free hc V fr,fun h => ?_⟩
  let d := ZMod.chineseRemainder hc h
  have h₁ := all d.1 d.2
  simp only [weight,cardI,ZMod.card] at h₁
  have h₂ : (∑ x∈starts T T d.1, ((starts (A x) (A (x+d.1)) d.2).card:ℝ))
      ≤ ((starts V V (d.1,d.2)).card:ℝ) := by exact_mod_cast assembly_count T A d.1 d.2
  exact (h₁.trans h₂).trans (by exact_mod_cast pull_count hc V h)

end Erdos142FiniteSquare

/- Dense cyclic four-term-free sets with uniformly many pairs at every shift. -/
namespace Erdos142AsymptoticAnchor
open Erdos142 Erdos142FiberCRT Erdos142DigitPower Erdos142PrimeFiber
open Erdos142ScaleArithmetic Erdos142PaletteAnchor

/-- Every sufficiently large interval gives a comparable cyclic anchor;
only an arbitrary positive power of its extremal density is lost. -/
theorem anchors (K : ℕ) (hk : 0< K) : ZModAnchorFamily K := by
  intro ε he
  let η := min 1 (ε/2)
  have ep : 0<η := lt_min (by norm_num) (by positivity)
  have e1 : η≤1 := min_le_left _ _
  have e2 : 2*η≤ε := by linarith [show η≤ε/2 from min_le_right _ _]
  obtain ⟨b,R,hb,hR,T,hfree,rich,ratio⟩ := Erdos142GoodAlphabet.good_alphabet ep
  have br : 0<(b:ℝ) := by exact_mod_cast (by omega : 0< b)
  have rr : 1<(R:ℝ) := by exact_mod_cast (by omega : 1< R)
  let A : ℝ := (8*(R:ℝ)*65^2)^2
  let C : ℝ := 1000000000000*(K:ℝ)*A^2
  have ka : 1≤(K:ℝ) := by exact_mod_cast hk
  have a1 : 1≤ A := by
    apply one_le_pow₀
    nlinarith
  have apos : 0< A := by linarith
  have c1 : 1≤ C := by
    dsimp only [C]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) ka) (one_le_pow₀ a1)
  obtain ⟨n₀,ready⟩ := Erdos142DensityFloor.eventual_room C c1
  refine ⟨1/(1024*A),by positivity,n₀,?_⟩
  intro n hn
  obtain ⟨ng,rpos,ubig,slack⟩ := ready n hn
  let u : ℝ := (n:ℝ)/r 4 n
  have u1 : 1≤ u := ubig
  have up : 0< u := by linarith
  let L : ℕ := ⌈64*u⌉₊
  have llo : 64*u≤(L:ℝ) := Nat.le_ceil _
  have lhi : (L:ℝ)≤65*u := by
    have h : (L:ℝ)<64*u+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have l1 : 1≤(L:ℝ) := by linarith
  have lpos : 0< L := by exact_mod_cast (show 0<(L:ℝ) by linarith)
  have x1 : 1≤8*(L:ℝ)^2 := by nlinarith [one_le_pow₀ l1 (n:=2)]
  obtain ⟨t,cover,_,growth,_⟩ := Erdos142PopularScale.digit_loss br rr x1 ep
    ((div_le_iff₀ (Real.log_pos rr)).mp ratio)
  let H := b^t
  have hpos : 0< H := pow_pos (by omega) t
  have hpr : 0<(H:ℝ) := by exact_mod_cast hpos
  have caps := label_caps rr.le l1 u1 lhi ep e1 e2 growth
  have hc : (H:ℝ)≤ A*u^4 := by simpa only [H,Nat.cast_pow,A] using caps.1
  have hloss : (H:ℝ)≤ A*L^2*u^ε := by simpa only [H,Nat.cast_pow,A] using caps.2
  have scale := prepare ka a1 u1 hpr hc (by exact_mod_cast lpos) lhi slack
  have bound : 4*K*H*max H 32 ≤ n := by exact_mod_cast scale.1
  obtain ⟨p,hp,cop,p32,lb,ub⟩ := bertrand_scale n K H hk hpos bound
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero b := ⟨by omega⟩
  let : NeZero H := ⟨by omega⟩
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have pn : p≤ n := (Nat.le_mul_of_pos_left p hpos).trans
    ((Nat.le_mul_of_pos_left (H*p) (by positivity : 0<2*K)).trans lb)
  obtain ⟨S,hs2,hS,cs⟩ := prime_fiber_large n p (by omega) pn
  have den : (p:ℝ)≤16*u*(S.card:ℝ) := by
    have raw : (p:ℝ)*(r 4 n:ℝ)≤16*(n:ℝ)*(S.card:ℝ) := by exact_mod_cast cs
    dsimp only [u]
    field_simp
    linarith only [raw]
  have ub' : (n:ℝ)≤16*(K:ℝ)*(H:ℝ)*p := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using
      (show (n:ℝ)≤((16*K*(H*p):ℕ):ℝ) by exact_mod_cast ub)
  obtain ⟨lp,size,budget⟩ := scale.2 p S.card pp ub' den llo
  have labels : 8*L^2≤ R^t := by exact_mod_cast cover
  have hspos : 0<(S.card:ℝ) := by exact_mod_cast (by omega : 0< S.card)
  obtain ⟨U,hU,pairs⟩ := Erdos142FiniteSquare.pack cop (zz3 T t)
    (power_free hfree t) S hS lpos (by exact_mod_cast lp) hspos
    (fun e => labels.trans (power_count rich t e)) size budget
  refine ⟨H*p,U,Nat.mul_pos hpos hp.pos,lb,ub,hU,?_⟩
  intro h
  have mass := final_mass apos up pp hloss den
  have inv : u⁻¹=(r 4 n:ℝ)/n := by simp [u]
  rw [inv] at mass
  rw [Nat.cast_mul]
  apply (mass.trans (pairs h)).trans
  exact_mod_cast Finset.card_le_card (by
    intro x hx
    exact Finset.mem_filter.mpr ((zz2 U U x h).mp hx))

end Erdos142AsymptoticAnchor

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2.H1 :=
  Erdos142Palette29.official_h1_of_zmod_anchors (Erdos142AsymptoticAnchor.anchors 65537 (by decide))

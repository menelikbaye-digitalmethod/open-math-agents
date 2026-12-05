import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Finite differences are compressed into a short interval and blocked with a sphere coloring. The compression, sphere cover and pullback lemmas below are taken from the merged sibling reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1. -/

namespace FiniteDifference

open Erdos142 Real Finset

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

private theorem free_of_three {A : Finset ℕ} (h : ThreeAPFree (A : Set ℕ)) :
    (A : Set ℕ).IsAPOfLengthFree 3 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,mem⟩
  have h₀ : a ∈ A := by simpa using mem 0 (by decide)
  have h₁ : a+d ∈ A := by simpa using mem 1 (by decide)
  have h₂ := mem 2 (by decide)
  have := h h₀ h₁ h₂ (by omega)
  omega

/-- An explicit palette. Each base-(2b-1) digit is split into a high bit and
a remainder below b. The high bits and the squared norm of the remainders
determine a translated progression-free sphere. -/
theorem sphere_cover (k b n : ℕ) (hb : 2 ≤ b) (hn : n ≤ (2*b-1)^k) :
    ∃ B : Fin (2^k * (k*(b-1)^2 + 1)) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let R := 2*b-1
  let Colors := (Fin k → Fin 2) × Fin (k*(b-1)^2+1)
  let offset (u : Fin k → Fin 2) := 1 + Behrend.map R (fun i => (u i : ℕ)*b)
  let shell (w : ℕ) := (Behrend.sphere k b w).image (Behrend.map R)
  let cells (c : Colors) := (Icc 1 n).filter (fun x => ∃ y ∈ shell c.2, x = offset c.1 + y)
  have covers x (hx : x ∈ Icc 1 n) : ∃ c, x ∈ cells c := by
    obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hx
    let v : Fin (R^k) := ⟨x-1,by dsimp [R]; omega⟩
    let digits := finFunctionFinEquiv.symm v
    let u (i : Fin k) : Fin 2 := ⟨(digits i : ℕ)/b, by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
      have h := (digits i).isLt
      change (digits i : ℕ) < 2*b-1 at h
      omega⟩
    let low (i : Fin k) : ℕ := digits i % b
    have lowBox : low ∈ Behrend.box k b := Behrend.mem_box.2 (fun i => Nat.mod_lt _ (by omega))
    let w := ∑ i, low i ^ 2
    let c : Colors := (u, ⟨w, Nat.lt_succ_of_le (Behrend.sum_sq_le_of_mem_box lowBox)⟩)
    refine ⟨c,mem_filter.mpr ⟨hx, Behrend.map R low, ?_, ?_⟩⟩
    · exact mem_image.mpr ⟨low,mem_filter.mpr ⟨lowBox,rfl⟩,rfl⟩
    · have repr : Behrend.map R (fun i => (digits i : ℕ)) = x-1 := by
        change (∑ i, (digits i : ℕ)*R^(i:ℕ)) = v.val
        rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
      have split : (fun i => (digits i : ℕ)) = (fun i => (u i : ℕ)*b) + low := by
        funext i
        exact (Nat.div_add_mod' _ _).symm
      rw [split, map_add] at repr
      change x = (1 + Behrend.map R (fun i => (u i : ℕ)*b)) + Behrend.map R low
      omega
  have proper (c : Colors) : ThreeAPFree ((cells c : Finset ℕ) : Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨x',hx',ex⟩ := (mem_filter.mp hx).2
    obtain ⟨y',hy',ey⟩ := (mem_filter.mp hy).2
    obtain ⟨z',hz',ez⟩ := (mem_filter.mp hz).2
    have H : ThreeAPFree ((shell c.2 : Finset ℕ) : Set ℕ) := Behrend.threeAPFree_image_sphere
    have := H hx' hy' hz' (by omega)
    omega
  let e := Fintype.equivFinOfCardEq (α := Colors)
    (show Fintype.card Colors = 2^k * (k*(b-1)^2+1) by simp [Colors])
  refine ⟨fun i => cells (e.symm i), ?_, fun i => ⟨filter_subset _ _,free_of_three (proper _)⟩⟩
  intro x hx
  obtain ⟨c,hc⟩ := covers x hx
  exact mem_biUnion.mpr ⟨e c,mem_univ _,by simpa using hc⟩

theorem compress_steps (D : Finset ℕ) (positive : ∀ s ∈ D, 0 < s) :
    ∃ h : ℕ → ℕ, ∃ tag : ℕ → Fin 2 × Fin 2,
      (∀ a s, s ∈ D → h a ≠ h (a+s)) ∧ (∀ x, h x < 8*(D.card+1)) ∧
      ∀ x y z : ℕ, x+z = y+y → tag x = tag y → tag z = tag y →
        h x+h z = h y+h y := by
  classical
  let M := 4*(D.card+1)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max (D.sup id+1) (2*M+3))
  have hP : 2*M+3 ≤ p := le_trans (le_max_right ..) hl
  have below (x : ℕ) (hx : x ∈ D) : x < p := by
    have hx' : x ≤ D.sup id := le_sup (f := id) hx
    have := le_trans (le_max_left ..) hl
    omega
  let : Fact p.Prime := ⟨hp⟩
  let w := p/M
  have hw : 0 < w := Nat.div_pos (by omega) hM
  have wm : w*M ≤ p := Nat.div_mul_le_self .. 
  have large : p < (w+1)*M := by
    have h := Nat.mod_add_div p M
    have hr := Nat.mod_lt p hM
    dsimp [w]
    nlinarith only [h,hr]
  let near := (range w).image (fun a : ℕ => (a : ZMod p)) ∪
    (range w).image (fun a : ℕ => -(a : ZMod p))
  have sizeNear : near.card ≤ 2*w := by
    apply (card_union_le ..).trans
    have h := card_image_le (s := range w) (f := fun a : ℕ => (a : ZMod p))
    have h' := card_image_le (s := range w) (f := fun a : ℕ => -(a : ZMod p))
    simp only [card_range] at h h'
    omega
  let bad (s : ℕ) := univ.filter (fun r : ZMod p => r*(s:ZMod p) ∈ near)
  have count (s : ℕ) (hs : s ∈ D) : (bad s).card ≤ 2*w := by
    have nonzero : (s:ZMod p) ≠ 0 := by
      intro eq
      have he := (ZMod.natCast_eq_natCast_iff' s 0 p).mp (by simpa using eq)
      have hs₀ := positive s hs
      rw [Nat.mod_eq_of_lt (below s hs),Nat.zero_mod] at he
      omega
    apply le_trans _ sizeNear
    apply card_le_card_of_injOn (fun r : ZMod p => r*(s:ZMod p))
    · exact fun r hr => (mem_filter.mp hr).2
    · exact fun _ _ _ _ eq => mul_right_cancel₀ nonzero eq
  have forbidden : (D.biUnion bad).card < (univ : Finset (ZMod p)).card := calc
    _ ≤ ∑ s ∈ D, (bad s).card := card_biUnion_le
    _ ≤ ∑ _ ∈ D, 2*w := sum_le_sum count
    _ = D.card*(2*w) := by simp
    _ < w*M := by dsimp [M]; nlinarith only [hw,Nat.zero_le (w*D.card)]
    _ ≤ p := wm
    _ = _ := by simp
  obtain ⟨r,-,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card forbidden
  let u (x : ℕ) := (r*(x : ZMod p)).val
  let h (x : ℕ) := u x/w
  let bit (x : ℕ) : Fin 2 := ⟨x%2,Nat.mod_lt _ (by decide)⟩
  let tag (x : ℕ) := (bit (u x),bit (h x))
  have castU (x : ℕ) : ((u x : ℕ) : ZMod p) = r*(x:ZMod p) := by simp [u]
  have uLt (x : ℕ) : u x < p := ZMod.val_lt _
  have dist {a b : ℕ} (bin : a/w=b/w) : (a:ZMod p)-(b:ZMod p) ∈ near := by
    have ha := Nat.mod_add_div a w
    have hb := Nat.mod_add_div b w
    have ra := Nat.mod_lt a hw
    have rb := Nat.mod_lt b hw
    rw [bin] at ha
    rcases le_total b a with hab | hab
    · exact mem_union_left _ (mem_image.mpr ⟨a-b,mem_range.mpr (by omega),Nat.cast_sub hab⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨b-a,mem_range.mpr (by omega),by rw [Nat.cast_sub hab]; abel⟩)
  refine ⟨h,tag,?_,?_,?_⟩
  · intro a s hs eq
    apply hr
    refine mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have sep := dist (a := u (a+s)) (b := u a) eq.symm
    simpa only [castU,Nat.cast_add,mul_add,add_sub_cancel_left] using sep
  · intro x
    have hw₁ : w+1 ≤ 2*w := by omega
    have len : p < w*(8*(D.card+1)) := calc
      _ < (w+1)*M := large
      _ ≤ (2*w)*M := Nat.mul_le_mul_right _ hw₁
      _ = _ := by dsimp [M]; ring
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    simpa only [Nat.mul_comm] using (uLt x).trans len
  · intro x y z eq t₁ t₂
    have parity (v v' : ℕ) (ht : tag v = tag v') :
        u v % 2 = u v' % 2 ∧ h v % 2 = h v' % 2 :=
      ⟨congrArg (fun s : Fin 2 × Fin 2 => s.1.val) ht,congrArg (fun s : Fin 2 × Fin 2 => s.2.val) ht⟩
    obtain ⟨a₁,b₁⟩ := parity _ _ t₁
    obtain ⟨a₂,b₂⟩ := parity _ _ t₂
    have modP : Nat.ModEq p (u x+u z) (u y+u y) := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [Nat.cast_add,Nat.cast_add,castU,castU,castU,← mul_add,← mul_add,
        ← Nat.cast_add,← Nat.cast_add,eq]
    have modTwo : Nat.ModEq 2 (u x+u z) (u y+u y) := Nat.ModEq.add a₁ a₂
    have co : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have full := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨modP,modTwo⟩
    have eqU : u x+u z = u y+u y := full.eq_of_lt_of_lt (by have := uLt x; have := uLt z; omega)
      (by have := uLt y; omega)
    have rep (v : ℕ) : u v%w + w*h v = u v := Nat.mod_add_div .. 
    have rangeR (v : ℕ) : u v%w < w := Nat.mod_lt _ hw
    have two : Nat.ModEq 2 (h x+h z) (h y+h y) := Nat.ModEq.add b₁ b₂
    change (h x+h z)%2 = (h y+h y)%2 at two
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · have gap : h x+h z+2 ≤ h y+h y := by omega
      have hg := Nat.mul_le_mul_left w gap
      nlinarith only [hg,eqU,rep x,rep y,rep z,rangeR x,rangeR z,Nat.zero_le (u y%w)]
    · have gap : h y+h y+2 ≤ h x+h z := by omega
      have hg := Nat.mul_le_mul_left w gap
      nlinarith only [hg,eqU,rep x,rep y,rep z,rangeR y,Nat.zero_le (u x%w),Nat.zero_le (u z%w)]

private theorem pull_back_midpoint_map {N t k : ℕ} (P : ℕ → ℕ → Prop) (h : ℕ → ℕ)
    (tag : ℕ → Fin 2 × Fin 2) (sep : ∀ a d, P a d → h a ≠ h (a+d))
    (below : ∀ x, h x < N) (mid : ∀ x y z : ℕ, x+z=y+y → tag x=tag y → tag z=tag y →
      h x+h z=h y+h y) (budget : 4*t ≤ k) (B : Fin t → Finset ℕ)
    (cover : Icc 1 N ⊆ univ.biUnion B)
    (free : ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ c : ℕ → Fin k, ∀ a d, P a d → c a = c (a+d) → c (a+d) = c (a+2*d) → False := by
  classical
  have colors (x : ℕ) : ∃ i, h x+1 ∈ B i := by
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp (cover (mem_Icc.mpr ⟨by omega,by have := below x; omega⟩ :
      h x+1 ∈ Icc 1 (N)))
    exact ⟨i,hi⟩
  choose col mem using colors
  let idx := Fintype.equivFinOfCardEq (α := (Fin 2 × Fin 2) × Fin t) (n := 4*t) (by simp)
  let c (x : ℕ) := Fin.castLE budget (idx (tag x,col x))
  have labels {x y : ℕ} (hc : c x = c y) : (tag x,col x) = (tag y,col y) :=
    idx.injective (Fin.ext (congrArg (fun v : Fin k => v.val) hc))
  refine ⟨c,fun a d hd h₁ h₂ => ?_⟩
  have t₁ := labels h₁
  have t₂ := labels h₂
  have hm := mid a (a+d) (a+2*d) (by omega) (congrArg Prod.fst t₁) (congrArg Prod.fst t₂.symm)
  have injne := sep a d hd
  let i := col (a+d)
  have p₁ : h a+1 ∈ B i := by
    have hi : col a = i := congrArg Prod.snd t₁
    rw [← hi]
    exact mem a
  have p₂ : h (a+d)+1 ∈ B i := mem _
  have p₃ : h (a+2*d)+1 ∈ B i := by
    have hi : col (a+2*d) = i := congrArg Prod.snd t₂.symm
    rw [← hi]
    exact mem _
  have blocked (u v z : ℕ) (hu : u ∈ B i) (hv : v ∈ B i) (hz : z ∈ B i)
      (he : u+z = v+v) (lt : u < v) : False := by
    apply no_positive_step (by decide : 1 < 3) (free i)
    refine ⟨u,v-u,by omega,fun j hj => ?_⟩
    interval_cases j
    · simpa using hu
    · simpa [show u+(v-u)=v by omega] using hv
    · simpa [show u+2*(v-u)=z by omega] using hz
  rcases lt_or_gt_of_ne injne with hl | hr
  · exact blocked _ _ _ p₁ p₂ p₃ (by omega) (by omega)
  · exact blocked _ _ _ p₃ p₂ p₁ (by omega) (by omega)

/-- A palette for a short interval excludes every translate of every selected step. -/
theorem color_selected_steps (D : Finset ℕ) (positive : ∀ s ∈ D, 0 < s) {t k : ℕ}
    (budget : 4*t ≤ k) (B : Fin t → Finset ℕ) (cover : Icc 1 (8*(D.card+1)) ⊆ univ.biUnion B)
    (free : ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ c : ℕ → Fin k, ∀ a s, s ∈ D → c a = c (a+s) → c (a+s) = c (a+2*s) → False := by
  obtain ⟨h,tag,sep,below,mid⟩ := compress_steps D positive
  exact pull_back_midpoint_map (fun _ s => s ∈ D) h tag sep below mid budget B cover free


private theorem capacity_scale (k : ℕ) (hk : 8 ≤ k) : 4 * 8 ^ k ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

/-- The short modular image fits a digit box whose sphere palette meets the stated budget. -/
theorem palette_bounds (s : ℕ) (hs : 3 ≤ s) :
    ∃ b : ℕ, 2 ≤ b ∧ 4 * 2 ^ (2*s^2) ≤ (2*b-1)^(2*s) ∧
      4 * (2^(2*s) * (2*s*(b-1)^2+1)) ≤ 2*((2*s+1)*2^(4*s)) := by
  by_cases h : s = 3
  · subst s
    exact ⟨6, by decide, by decide, by decide⟩
  let u := 2^(s-3)
  have hu : 0 < u := by dsimp [u]; positivity
  have scale : 2^s = 8*u := by
    dsimp [u]
    conv_lhs => rw [show s = 3+(s-3) by omega, pow_add]
    rfl
  refine ⟨5*u+1, by omega, ?_, ?_⟩
  · have p : 2^(2*s^2) = (2^s)^(2*s) := by rw [←pow_mul]; congr 1; ring
    rw [p, scale, mul_pow, ← Nat.mul_assoc]
    calc
      _ ≤ (10:ℕ)^(2*s)*u^(2*s) := Nat.mul_le_mul_right _ (capacity_scale _ (by omega))
      _ = (10*u)^(2*s) := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  · have p : 2^(4*s) = 2^(2*s)*(2^s)^2 := by rw [←pow_mul, ←pow_add]; congr 1; ring
    rw [p, scale, Nat.add_sub_cancel]
    have small : 4*(2*s*(5*u)^2+1) ≤ 2*((2*s+1)*(8*u)^2) := by
      nlinarith [Nat.zero_le (s*u^2), sq_pos_of_pos hu]
    calc
      _ = 2^(2*s)*(4*(2*s*(5*u)^2+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
      _ = _ := by ring

end FiniteDifference

open FiniteDifference Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1.H2 := by
  intro s D hs positive size
  by_cases large : 3 ≤ s
  · obtain ⟨b, hb, capacity, budget⟩ := palette_bounds s large
    have box : 8*(D.card+1) ≤ 4*2^(2*s^2) := by
      obtain ⟨e, he⟩ : ∃ e, 2*s^2 = e+1 := ⟨2*s^2-1, by have := sq_pos_of_pos hs; omega⟩
      rw [he, pow_succ] at size ⊢
      omega
    obtain ⟨B, cover, free⟩ := sphere_cover (2*s) b _ hb (box.trans capacity)
    exact color_selected_steps D positive budget B cover fun i => (free i).2
  · obtain ⟨h, _, sep, below, _⟩ := compress_steps D positive
    have bound : 8*(D.card+1) ≤ 2*((2*s+1)*2^(4*s)) := by
      interval_cases s <;> norm_num at * <;> omega
    refine ⟨fun a => ⟨h a, (below a).trans_le bound⟩, ?_⟩
    intro a d hd eq
    exact (sep a d hd (congrArg Fin.val eq)).elim

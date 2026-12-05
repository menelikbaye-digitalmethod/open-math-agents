import OMAStatements.S_arxiv_2609_05358

/-!
Reduction arxiv-2609.05358.R2 of the necessity conjecture.
Credit: @i-kacba.
Necessary angle conditions for candidate periods in Manabe, arXiv:2609.05358v2.
The wall argument is related to Miklos and Post, arXiv:2312.02426v1, Corollary 2.12.1.
The reflection argument is from Left to Solve note #684312.
-/

namespace OMA.ManabeCandidates
open OMA.S_arxiv_2609_05358

lemma zero_iff (S : Finset ℕ) (x : ℕ) :
    grundy S x = 0 ↔ ∀ s ∈ S, 0 < s → s ≤ x → grundy S (x - s) ≠ 0 := by
  rw [grundy, mex, Nat.find_eq_zero]
  constructor
  · intro h s hs hs0 hsx h0
    exact h (Finset.mem_image.mpr ⟨⟨s, Finset.mem_filter.mpr ⟨hs, hs0, hsx⟩⟩,
      Finset.mem_attach _ _, h0⟩)
  · intro h hmem
    obtain ⟨⟨s, hs⟩, -, h0⟩ := Finset.mem_image.mp hmem
    obtain ⟨hsS, hs0, hsx⟩ := Finset.mem_filter.mp hs
    exact h s hsS hs0 hsx h0

lemma two (a b x : ℕ) (ha : 0 < a) (hb : 0 < b) :
    grundy {a,b} x = 0 ↔
      (a ≤ x → grundy {a,b} (x-a) ≠ 0) ∧ (b ≤ x → grundy {a,b} (x-b) ≠ 0) := by
  rw [zero_iff]
  constructor
  · intro h
    exact ⟨h a (by simp) ha, h b (by simp) hb⟩
  · rintro ⟨h₁,h₂⟩ s hs - hsx
    rcases (show s = a ∨ s = b by simpa using hs) with rfl | rfl
    · exact h₁ hsx
    · exact h₂ hsx

lemma three (a b c x : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    grundy {a,b,c} x = 0 ↔
      (a ≤ x → grundy {a,b,c} (x-a) ≠ 0) ∧
      (b ≤ x → grundy {a,b,c} (x-b) ≠ 0) ∧
      (c ≤ x → grundy {a,b,c} (x-c) ≠ 0) := by
  rw [zero_iff]
  constructor
  · intro h
    exact ⟨h a (by simp) ha, h b (by simp) hb, h c (by simp) hc⟩
  · rintro ⟨h₁,h₂,h₃⟩ s hs - hsx
    rcases (show s = a ∨ s = b ∨ s = c by simpa using hs) with rfl | rfl | rfl
    · exact h₁ hsx
    · exact h₂ hsx
    · exact h₃ hsx

lemma wall (a b c : ℕ) (ha : 0 < a) (hab : a < b) (_hbc : b < c) :
    ∀ x < c, grundy {a,b,c} x = 0 ↔ grundy {a,b} x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rw [three a b c x ha (by omega) (by omega), two a b x ha (by omega)]
    have step (s : ℕ) (hs : 0 < s) :
        (s ≤ x → grundy {a,b,c} (x-s) ≠ 0) ↔ (s ≤ x → grundy {a,b} (x-s) ≠ 0) := by
      apply forall_congr'
      intro hsx
      exact not_congr (ih (x-s) (by omega) (by omega))
    rw [step a ha, step b (by omega)]
    simp [show ¬ c ≤ x by omega]

lemma baseSmall (a b x : ℕ) (ha : 0 < a) (hab : a < b) (hx : x < a) :
    grundy {a,b} x = 0 := by
  rw [two a b x ha (by omega)]
  exact ⟨by omega, by omega⟩

lemma baseEnd (a b x : ℕ) (ha : 0 < a) (hab : a < b) (hx : b ≤ x) (hx' : x < a+b) :
    grundy {a,b} x ≠ 0 := by
  intro h
  exact ((two a b x ha (by omega)).mp h).2 hx (baseSmall a b (x-b) ha hab (by omega))

lemma basePer (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∀ x, grundy {a,b} (x+(a+b)) = 0 ↔ grundy {a,b} x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [two a b (x+(a+b)) ha (by omega), two a b x ha (by omega)]
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor
      · intro hx hz
        apply h₁ (by omega)
        rw [show x+(a+b)-a = (x-a)+(a+b) by omega]
        exact (ih (x-a) (by omega)).mpr hz
      · intro hx hz
        apply h₂ (by omega)
        rw [show x+(a+b)-b = (x-b)+(a+b) by omega]
        exact (ih (x-b) (by omega)).mpr hz
    · intro h
      have hzero := (two a b x ha (by omega)).mpr h
      constructor
      · intro _
        by_cases hx : a ≤ x
        · rw [show x+(a+b)-a = (x-a)+(a+b) by omega]
          exact (not_congr (ih (x-a) (by omega))).mpr (h.1 hx)
        · exact baseEnd a b (x+(a+b)-a) ha hab (by omega) (by omega)
      · intro _
        by_cases hx : b ≤ x
        · rw [show x+(a+b)-b = (x-b)+(a+b) by omega]
          exact (not_congr (ih (x-b) (by omega))).mpr (h.2 hx)
        · intro hz
          rw [show x+(a+b)-b = x+a by omega] at hz
          exact ((two a b (x+a) ha (by omega)).mp hz).1 (by omega) (by simpa using hzero)

lemma baseMod (a b x : ℕ) (ha : 0 < a) (hab : a < b) :
    grundy {a,b} x = 0 ↔ grundy {a,b} (x%(a+b)) = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < a+b
    · rw [Nat.mod_eq_of_lt hx]
    · have hsub : x-(a+b) < x := by omega
      have he : x-(a+b)+(a+b) = x := by omega
      have hm : (x-(a+b)) % (a+b) = x % (a+b) := by
        have hm' := congrArg (fun y : ℕ => y%(a+b)) he
        simpa using hm'
      rw [← hm, ← ih _ hsub]
      have hper := basePer a b ha hab (x-(a+b))
      rwa [he] at hper

lemma memZ (a b : ℕ) [NeZero (a+b)] (z : ZMod (a+b)) :
    z ∈ Zset a b ↔ grundy {a,b} z.val = 0 := by
  rw [Zset]
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
    obtain ⟨hr,hg⟩ := Finset.mem_filter.mp hx
    rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    exact hg
  · intro hz
    exact Finset.mem_image.mpr ⟨z.val, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr z.val_lt, hz⟩, ZMod.natCast_zmod_val z⟩

lemma memZ_cast (a b x : ℕ) [NeZero (a+b)] (ha : 0 < a) (hab : a < b) :
    (x : ZMod (a+b)) ∈ Zset a b ↔ grundy {a,b} x = 0 := by
  rw [memZ, ZMod.val_natCast]
  exact (baseMod a b x ha hab).symm

lemma period_ca (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : ∀ x, grundy {a,b,c} (x+(c+a)) = 0 ↔ grundy {a,b,c} x = 0) : T1 a b c := by
  let inst : NeZero (a+b) := ⟨by omega⟩
  rw [T1, Finset.disjoint_left]
  intro z hz him
  obtain ⟨hz, hδ⟩ := Finset.mem_filter.mp hz
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp him
  let x := z.val
  let y := x+c-(b-a)
  have hx : x < b-a := hδ
  have hy : y < c := by dsimp [y]; omega
  have hxa : (x : ZMod (a+b)) = z := ZMod.natCast_zmod_val z
  have hyw : (y : ZMod (a+b)) = w := by
    have hnat : y+(b-a) = x+c := by dsimp [y]; omega
    have hcast := congrArg (fun t : ℕ => (t : ZMod (a+b))) hnat
    push_cast at hcast
    rw [hxa, ← he] at hcast
    linear_combination hcast
  have hzeroX : grundy {a,b,c} x = 0 :=
    (wall a b c ha hab hbc x (by omega)).mpr ((memZ a b z).mp hz)
  have hzeroY : grundy {a,b,c} y = 0 := by
    apply (wall a b c ha hab hbc y hy).mpr
    exact (memZ_cast a b y ha hab).mp (hyw.symm ▸ hw)
  have hnew := (hp x).mpr hzeroX
  have hbad := ((three a b c _ ha (by omega) (by omega)).mp hnew).2.1 (by omega)
  apply hbad
  rwa [show x+(c+a)-b = y by dsimp [y]; omega]

lemma memLam (a b : ℕ) [NeZero (a+b)] (z : ZMod (a+b)) :
    z ∈ Lam a b ↔ b-a ≤ z.val ∧ z.val < b ∧ grundy {a,b} z.val ≠ 0 := by
  rw [Lam]
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
    obtain ⟨hr,hg⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
    rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x < a+b)]
    exact ⟨hl,hu,hg⟩
  · rintro ⟨hl,hu,hg⟩
    exact Finset.mem_image.mpr ⟨z.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hl,hu⟩, hg⟩, ZMod.natCast_zmod_val z⟩

lemma memD (a b : ℕ) [NeZero (a+b)] (z : ZMod (a+b)) :
    z ∈ Dset a b ↔ a ≤ z.val ∧ z.val < b ∧ grundy {a,b} z.val ≠ 0 := by
  rw [Dset]
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
    obtain ⟨hr,hg⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
    rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x < a+b)]
    exact ⟨hl,hu,hg⟩
  · rintro ⟨hl,hu,hg⟩
    exact Finset.mem_image.mpr ⟨z.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hl,hu⟩, hg⟩, ZMod.natCast_zmod_val z⟩

lemma baseNoNext (a b : ℕ) [NeZero (a+b)] (ha : 0 < a) (hab : a < b)
    (z : ZMod (a+b)) (hz : z ∈ Zset a b) : z+(a : ZMod (a+b)) ∉ Zset a b := by
  intro h
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_add] at h
  have hg := (memZ_cast a b (z.val+a) ha hab).mp h
  exact ((two a b _ ha (by omega)).mp hg).1 (by omega) (by simpa using (memZ a b z).mp hz)

lemma lamNoNext (a b : ℕ) [NeZero (a+b)] (ha : 0 < a) (hab : a < b)
    (z : ZMod (a+b)) (hz : z ∈ Lam a b) : z+(a : ZMod (a+b)) ∉ Zset a b := by
  intro h
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_add] at h
  obtain ⟨hl,hu,_⟩ := (memLam a b z).mp hz
  exact baseEnd a b (z.val+a) ha hab (by omega) (by omega)
    ((memZ_cast a b (z.val+a) ha hab).mp h)

lemma period_cb_seam (a b c : ℕ) [NeZero (a+b)] (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : ∀ x, grundy {a,b,c} (x+(c+b)) = 0 ↔ grundy {a,b,c} x = 0)
    (z : ZMod (a+b)) (hz : z ∈ Lam a b) : z+(c : ZMod (a+b))+(a : ZMod (a+b)) ∈ Zset a b := by
  let u := z.val
  let x := c+u
  obtain ⟨hl,hu,hB⟩ := (memLam a b z).mp hz
  change b-a ≤ u at hl
  change u < b at hu
  change grundy {a,b} u ≠ 0 at hB
  have hau : a ≤ u := by
    by_contra! ht
    exact hB (baseSmall a b u ha hab ht)
  have hu0 : grundy {a,b,c} (u-(b-a)) = 0 :=
    (wall a b c ha hab hbc _ (by omega)).mpr (baseSmall a b _ ha hab (by omega))
  have hx0 := (hp _).mpr hu0
  rw [show u-(b-a)+(c+b) = x+a by dsimp [x]; omega] at hx0
  have hxN : grundy {a,b,c} x ≠ 0 := by
    have h := ((three a b c _ ha (by omega) (by omega)).mp hx0).1 (by omega)
    simpa using h
  have hpre : grundy {a,b} (u-a) = 0 := by
    by_contra ht
    exact hB ((two a b u ha (by omega)).mpr ⟨fun _ => ht, by omega⟩)
  have haN : grundy {a,b,c} (x-a) ≠ 0 := by
    intro h
    have hN := ((three a b c _ ha (by omega) (by omega)).mp h).2.2 (by dsimp [x]; omega)
    rw [show x-a-c = u-a by dsimp [x]; omega] at hN
    exact hN ((wall a b c ha hab hbc _ (by omega)).mpr hpre)
  have hcN : grundy {a,b,c} (x-c) ≠ 0 := by
    rw [show x-c = u by dsimp [x]; omega]
    exact (not_congr (wall a b c ha hab hbc _ (by omega))).mpr hB
  have hb0 : grundy {a,b,c} (x-b) = 0 := by
    by_contra h
    exact hxN ((three a b c _ ha (by omega) (by omega)).mpr ⟨fun _ => haN, fun _ => h, fun _ => hcN⟩)
  have hz' := (memZ_cast a b (x-b) ha hab).mpr ((wall a b c ha hab hbc _ (by dsimp [x]; omega)).mp hb0)
  have he : ((x-b : ℕ) : ZMod (a+b)) = z+(c : ZMod (a+b))+(a : ZMod (a+b)) := by
    have hnat : x-b+b = c+u := by dsimp [x]; omega
    have hcast := congrArg (fun t : ℕ => (t : ZMod (a+b))) hnat
    push_cast at hcast
    change ((x-b : ℕ) : ZMod (a+b)) + (b : ZMod (a+b)) = (c : ZMod (a+b)) + (z.val : ZMod (a+b)) at hcast
    rw [ZMod.natCast_zmod_val] at hcast
    have hn : (a : ZMod (a+b))+(b : ZMod (a+b)) = 0 := by rw [← Nat.cast_add, ZMod.natCast_self]
    linear_combination hcast - hn
  rwa [he] at hz'

lemma baseBelow (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∀ x < b, grundy {a,b} x = 0 ↔ x/a % 2 = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hxa : x < a
    · simp [baseSmall a b x ha hab hxa, Nat.div_eq_of_lt hxa]
    · have he : x/a = (x-a)/a+1 := by
        have ht := Nat.add_div_right (x-a) ha
        rwa [show x-a+a = x by omega] at ht
      rw [two a b x ha (by omega), he]
      simp only [show a ≤ x by omega, true_implies, show ¬ b ≤ x by omega, false_implies, and_true]
      simp only [ne_eq, ih (x-a) (by omega) (by omega)]
      omega

lemma divBlock (a k r : ℕ) (hr : r < a) : (k*a+r)/a = k := by
  apply Nat.div_eq_of_lt_le (by omega)
  rw [Nat.add_mul]
  omega

lemma lamWindow (a b x : ℕ) [NeZero (a+b)] (ha : 0 < a) (hab : a < b) (hx : x < a+b) :
    let k := b/a
    let L := if k%2 = 1 then k*a else b-a
    let R := if k%2 = 1 then b else k*a
    (x : ZMod (a+b)) ∈ Lam a b ↔ L ≤ x ∧ x < R := by
  intro k L R
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  have hlo : k*a ≤ b := by
    dsimp [k]
    exact (Nat.div_eq_iff ha).mp rfl |>.1
  have hhi : b < (k+1)*a := by
    have h := (Nat.div_eq_iff ha).mp (show b/a = k by rfl) |>.2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsub : (k-1)*a + a = k*a := by
    calc
      (k-1)*a+a = (k-1+1)*a := by rw [Nat.add_mul, Nat.one_mul]
      _ = k*a := by congr 1; omega
  have hlo' : (k-1)*a ≤ b-a := by omega
  have hquot : ∀ y, b-a ≤ y → y < b →
      y/a = if y < k*a then k-1 else k := by
    intro y hy hy'
    split
    · rename_i h
      exact Nat.div_eq_of_lt_le (by omega) (by rwa [show k-1+1 = k by omega])
    · rename_i h
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [memLam, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  constructor
  · rintro ⟨hl,hu,hg⟩
    have hodd : x/a % 2 ≠ 0 := (not_congr (baseBelow a b ha hab x hu)).mp hg
    rw [hquot x hl hu] at hodd
    by_cases h : k%2 = 1 <;> simp only [L,R,h,ite_true,ite_false] <;>
      by_cases hxk : x < k*a <;> simp only [hxk,ite_true,ite_false] at hodd <;> omega
  · intro h
    have h' : b-a ≤ x ∧ x < b := by
      dsimp [L,R] at h
      by_cases hk' : k%2 = 1 <;> simp only [hk',ite_true,ite_false] at h
      · rw [Nat.add_mul, Nat.one_mul] at hhi
        omega
      · omega
    refine ⟨h'.1,h'.2,(not_congr (baseBelow a b ha hab x h'.2)).mpr ?_⟩
    rw [hquot x h'.1 h'.2]
    dsimp [L,R] at h
    by_cases hk' : k%2 = 1 <;> simp only [hk',ite_true,ite_false] at h <;>
      by_cases hxk : x < k*a <;> simp only [hxk,ite_true,ite_false] <;> omega

lemma lamReflection (a b : ℕ) [NeZero (a+b)] (ha : 0 < a) (hab : a < b) :
    ∃ t : ZMod (a+b),
      (∀ z ∈ Lam a b, t-z ∈ Lam a b) ∧
      (∀ z ∈ Dset a b, t-z ∈ Zset a b ∨ t-z ∈ Lam a b) := by
  let k := b/a
  let m := if k%2 = 1 then k else k-1
  let L := if k%2 = 1 then k*a else b-a
  let R := if k%2 = 1 then b else k*a
  let t := L+R-1
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  have hm1 : m%2 = 1 := by
    dsimp [m]
    split <;> omega
  have hmk : m ≤ k := by
    dsimp [m]
    split <;> omega
  have hak : k*a ≤ b := ((Nat.div_eq_iff ha).mp (show b/a = k by rfl)).1
  have hLR : L+R = m*a+b := by
    dsimp [L,R,m]
    by_cases h : k%2 = 1
    · simp [h]
    · simp only [h,ite_false]
      have hh : (k-1)*a+a = k*a := by
        calc
          (k-1)*a+a = (k-1+1)*a := by rw [Nat.add_mul, Nat.one_mul]
          _ = k*a := by congr 1; omega
      omega
  have hR : R ≤ b := by
    dsimp [R]
    split <;> omega
  have castMirror (x y : ℕ) (h : x+y = t) :
      (t : ZMod (a+b))-(x : ZMod (a+b)) = (y : ZMod (a+b)) := by
    rw [← h, Nat.cast_add]
    ring
  refine ⟨(t : ZMod (a+b)), ?_, ?_⟩
  · intro z hz
    let x := z.val
    have hx : x < a+b := z.val_lt
    have hxz : (x : ZMod (a+b)) = z := ZMod.natCast_zmod_val z
    have hw : L ≤ x ∧ x < R := by
      apply (lamWindow a b x ha hab hx).mp
      rwa [hxz]
    let y := t-x
    have hy : L ≤ y ∧ y < R := by dsimp [y,t]; omega
    have he : x+y=t := by dsimp [y,t]; omega
    rw [← hxz, castMirror x y he]
    exact (lamWindow a b y ha hab (by omega)).mpr hy
  · intro z hz
    let x := z.val
    let q := x/a
    let r := x%a
    obtain ⟨hx,hxb,hg⟩ := (memD a b z).mp hz
    change a ≤ x at hx
    change x < b at hxb
    change grundy {a,b} x ≠ 0 at hg
    have hxz : (x : ZMod (a+b)) = z := ZMod.natCast_zmod_val z
    have hqodd : q%2 = 1 := by
      have hne := (not_congr (baseBelow a b ha hab x hxb)).mp hg
      change q%2 ≠ 0 at hne
      omega
    have hqk : q ≤ k := Nat.div_le_div_right (by omega : x ≤ b)
    have hqm : q ≤ m := by
      dsimp [m]
      split <;> omega
    have hr : r < a := Nat.mod_lt _ ha
    have hxr : q*a+r = x := by simpa [Nat.mul_comm] using Nat.div_add_mod x a
    by_cases hq : q = m
    · let y := b-1-r
      have he : x+y=t := by
        rw [hq] at hxr
        dsimp [y,t]
        omega
      have hy : b-a ≤ y ∧ y < b := by dsimp [y]; omega
      rw [← hxz, castMirror x y he]
      by_cases h0 : grundy {a,b} y = 0
      · exact Or.inl ((memZ_cast a b y ha hab).mpr h0)
      · right
        rw [memLam, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : y<a+b)]
        exact ⟨hy.1,hy.2,h0⟩
    · let j := m-2-q
      let y := j*a+(a-1-r)
      have hj : j+q+2=m := by dsimp [j]; omega
      have hjprod : j*a+q*a+2*a=m*a := by rw [← Nat.add_mul, ← Nat.add_mul, hj]
      have ht : x+y+(a+b)=t := by
        dsimp [y,t]
        omega
      have he : (t : ZMod (a+b))-(x : ZMod (a+b)) = (y : ZMod (a+b)) := by
        rw [← ht, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
        ring
      rw [← hxz, he]
      left
      apply (memZ_cast a b y ha hab).mpr
      have hyb : y < b := by
        have hmprod := Nat.mul_le_mul_right a hmk
        dsimp [y]
        omega
      apply (baseBelow a b ha hab y hyb).mpr
      rw [divBlock a j (a-1-r) (by omega)]
      omega

lemma period_cb (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : ∀ x, grundy {a,b,c} (x+(c+b)) = 0 ↔ grundy {a,b,c} x = 0) : T2 a b c := by
  let inst : NeZero (a+b) := ⟨by omega⟩
  obtain ⟨t,hL,hD⟩ := lamReflection a b ha hab
  unfold T2
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro z hz hzZ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact baseNoNext a b ha hab _ hzZ (period_cb_seam a b c ha hab hbc hp u hu)
  · intro z hz hzL
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    let v := t-(u+(c : ZMod (a+b)))
    have hvL : v ∈ Lam a b := hL _ hzL
    have hv := period_cb_seam a b c ha hab hbc hp v hvL
    have he : v+(c : ZMod (a+b))=t-u := by dsimp [v]; ring
    rw [he] at hv
    rcases hD u hu with hZ | hL'
    · exact baseNoNext a b ha hab _ hZ hv
    · exact lamNoNext a b ha hab _ hL' hv

lemma t0_of_coincide (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : ∀ x, grundy {a,b,c} x = 0 ↔ grundy {a,b} x = 0) : T0 a b c := by
  let inst : NeZero (a+b) := ⟨by omega⟩
  rw [T0, Finset.disjoint_left]
  intro z hz him
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp him
  let x := u.val
  have hx : grundy {a,b,c} x = 0 := (h x).mpr ((memZ a b u).mp hu)
  have hz' : ((x+c : ℕ) : ZMod (a+b)) ∈ Zset a b := by
    rw [Nat.cast_add]
    change (u.val : ZMod (a+b))+(c : ZMod (a+b)) ∈ Zset a b
    rwa [ZMod.natCast_zmod_val, he]
  have hxc : grundy {a,b,c} (x+c) = 0 := (h _).mpr ((memZ_cast a b _ ha hab).mp hz')
  have hn := ((three a b c _ ha (by omega) (by omega)).mp hxc).2.2 (by omega)
  exact hn (by simpa using hx)

lemma valuePeriodMultiple (g : ℕ → ℕ) (p : ℕ) (h : ∀ x, g (x+p) = g x)
    (q : ℕ) (hd : p ∣ q) : ∀ x, g (x+q) = 0 ↔ g x = 0 := by
  obtain ⟨k,rfl⟩ := hd
  have he : ∀ k x, g (x+p*k) = g x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x
      rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]
  intro x
  rw [he]

lemma period_le_c (a b c p : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : 0 < p) (hpc : p ≤ c) (hper : ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) :
    T0 a b c := by
  apply t0_of_coincide a b c ha hab hbc
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hrec (x : ℕ) : grundy {a,b,c} x = 0 ↔
      (a ≤ x → grundy {a,b,c} (x-a) ≠ 0) ∧ (b ≤ x → grundy {a,b,c} (x-b) ≠ 0) := by
    constructor
    · intro hx
      have h := (three a b c x ha hb hc).mp hx
      exact ⟨h.1,h.2.1⟩
    · rintro ⟨hna,hnb⟩
      let y := x%p
      let k := p*(x/p)
      have hrepr : y+k=x := Nat.mod_add_div x p
      have hy : y<c := lt_of_lt_of_le (Nat.mod_lt x hp) hpc
      have hstep := valuePeriodMultiple _ p hper k ⟨x/p,rfl⟩
      rw [← hrepr, hstep]
      apply (wall a b c ha hab hbc y hy).mpr
      apply (two a b y ha hb).mpr
      constructor
      · intro hs hg
        have hg' := (wall a b c ha hab hbc (y-a) (by omega)).mpr hg
        have h := (hstep (y-a)).mpr hg'
        rw [show y-a+k=x-a by omega] at h
        exact hna (by omega) h
      · intro hs hg
        have hg' := (wall a b c ha hab hbc (y-b) (by omega)).mpr hg
        have h := (hstep (y-b)).mpr hg'
        rw [show y-b+k=x-b by omega] at h
        exact hnb (by omega) h
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [hrec, two a b x ha hb]
    have step (s : ℕ) (hs : 0 < s) :
        (s ≤ x → grundy {a,b,c} (x-s) ≠ 0) ↔ (s ≤ x → grundy {a,b} (x-s) ≠ 0) := by
      apply forall_congr'
      intro hsx
      exact not_congr (ih (x-s) (by omega))
    rw [step a ha, step b hb]

lemma period_gt_c (a b c p : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c < p) (hper : ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) :
    c+a ≤ p := by
  by_contra! hpa
  have hp0 : grundy {a,b,c} p = 0 := by
    have h := hper 0
    rw [Nat.zero_add] at h
    rw [h]
    exact (wall a b c ha hab hbc _ (by omega)).mpr (baseSmall a b _ ha hab (by omega))
  have hsmall : grundy {a,b,c} (p-c) = 0 :=
    (wall a b c ha hab hbc _ (by omega)).mpr (baseSmall a b _ ha hab (by omega))
  exact ((three a b c p ha (by omega) (by omega)).mp hp0).2.2 (by omega) hsmall

end OMA.ManabeCandidates

namespace OMA.R_arxiv_2609_05358_R2
open OMA.S_arxiv_2609_05358 OMA.ManabeCandidates

/-- The remaining short periods are strictly between the two candidate sums. -/
def H1 : Prop := ∀ a b c p : ℕ, 2 ≤ a → a < b → b < c → Nat.gcd (Nat.gcd a b) c = 1 →
    c ≠ a+b → c+a < p → p < c+b →
    (∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) →
    (∀ q, 0 < q → q < p → ¬ ∀ x, grundy {a,b,c} (x+q) = grundy {a,b,c} x) →
    T0 a b c ∨ T1 a b c ∨ T2 a b c

/-- The period bound for games periodic from zero. -/
def H2 : Prop := ∀ a b c p : ℕ, 2 ≤ a → a < b → b < c → Nat.gcd (Nat.gcd a b) c = 1 →
    c ≠ a+b → c+b < p →
    (∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) →
    (∀ q, 0 < q → q < p → ¬ ∀ x, grundy {a,b,c} (x+q) = grundy {a,b,c} x) → False

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_05358.main := by
  classical
  intro h₁ h₂ a b c ha hab hbc hprim hnon hex
  let p := Nat.find hex
  obtain ⟨hp,hper⟩ : 1 ≤ p ∧ ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x := Nat.find_spec hex
  have hleast : ∀ q, 0 < q → q < p → ¬ ∀ x, grundy {a,b,c} (x+q) = grundy {a,b,c} x := by
    intro q hq hqp hqper
    have h : p ≤ q := Nat.find_min' hex ⟨by omega,hqper⟩
    omega
  by_cases hpc : p ≤ c
  · exact Or.inl (period_le_c a b c p (by omega) hab hbc (by omega) hpc hper)
  have hpa : c+a ≤ p := period_gt_c a b c p (by omega) hab hbc (by omega) hper
  by_cases he₁ : p = c+a
  · right
    left
    apply period_ca a b c (by omega) hab hbc
    intro x
    rw [← he₁, hper x]
  by_cases he₂ : p = c+b
  · right
    right
    apply period_cb a b c (by omega) hab hbc
    intro x
    rw [← he₂, hper x]
  by_cases hs : p < c+b
  · exact h₁ a b c p ha hab hbc hprim hnon (by omega) hs hper hleast
  · exact (h₂ a b c p ha hab hbc hprim hnon (by omega) hper hleast).elim

end OMA.R_arxiv_2609_05358_R2

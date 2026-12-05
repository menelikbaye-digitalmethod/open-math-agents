import OMAReductions.R_oeis_a395008_R1

-- Uses note #452450
-- Uses note #458357

/-!
# A395008: minimum spread on spheres, squarefree radii, and eighteen exceptions

The two open hypotheses ask for concrete ordered triples of nonnegative integers
with x²+y²+z²=n and 148(x−z)²≤81n. H1 treats squarefree n>1258 outside the
three-square obstruction n≡7 mod 8. H2 treats m p²>1258 for one odd prime p and
one of eighteen explicitly listed m. These two sufficient bounds are stronger
than the original record statement.

The proof identifies the two-loop computation with the minimum of x−z. Every
representation of 4n has even coordinates, so its least width doubles. The
known widths at 445, 520, 592, 928, 1024, and their powers-of-four multiples
give the lower envelope 81n≤148w² at a preceding index. Equality in this
estimate occurs at the right endpoint 592, using the width 18 at 520.

An explicit finite table supplies all narrow representations on the admissible
indices through 1258 apart from the eighteen exceptions. The kernel also checks
their failure of the width bound and excludes records at 802 and 1258 by earlier
indices 592 and 1024. Scaling a narrow triple by any integer preserves its
normalized width. Repeated removal of a prime square therefore leaves just
the two stated hypotheses.

The record-loop fold and its basic membership lemmas follow the accepted work
of @jaredwilder and @wispiANt in PRs #48194 and #53338. The parity observation
and the initial record pattern are also in the notes of @richardhazinski-create
and @Kaarssteun. OEIS A395008 is Nenad Micic's conjecture.
-/


/-! Least-width three-square representations and scaling by four. -/

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private def zs (n : ℕ) := List.range' 0 (n.sqrt+1)
private def ys (n z : ℕ) := List.range' z (((n-z^2)/2).sqrt+1-z)
private def root (n z y : ℕ) := (n-z^2-y^2).sqrt
private def Good (n z y : ℕ) : Prop := y ≤ root n z y ∧ (root n z y)^2 = n-z^2-y^2
private instance (n z y : ℕ) : Decidable (Good n z y) := inferInstanceAs (Decidable (_ ∧ _))
private def cell (n z : ℕ) (s : Option ℕ) (y : ℕ) : Option ℕ :=
  if Good n z y then some (min (s.getD (root n z y-z)) (root n z y-z)) else s
private def row (n : ℕ) (s : Option ℕ) (z : ℕ) : Option ℕ := (ys n z).foldl (cell n z) s

private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init := by
  induction L generalizing init with
  | nil => rfl
  | cons y L ih =>
    by_cases h : Good n z y <;> simp [List.forIn_cons, cell,h,Id.run] at * <;> apply ih

theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none := by
  unfold spread
  simp
  change (List.foldlM (m:=Id) (fun s z => forIn (ys n z) s (fun y a =>
    if Good n z y then pure (.yield (some (min (a.getD (root n z y-z)) (root n z y-z))))
    else pure (.yield a))) none (zs n)).run = _
  generalize zs n = L
  generalize (none : Option ℕ) = init
  induction L generalizing init with
  | nil => rfl
  | cons z L ih =>
    change (List.foldlM (m:=Id) _ _ L : Option ℕ) = L.foldl _ _
    refine (ih _).trans ?_
    exact congrArg (fun a => L.foldl (row n) a) (inner_loop n z (ys n z) init)

private def Attains (s : Option ℕ) (w : ℕ) : Prop := ∃ t, s = some t ∧ t ≤ w

private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w := by
  by_cases hg : Good n z y
  · cases s <;> simp [Attains,cell,hg]
  · simp [cell,hg]

private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w := by
  unfold row
  generalize ys n z = L
  induction L generalizing s with
  | nil => simp
  | cons y L ih => simp only [List.foldl_cons,ih,cell_attains,List.mem_cons]; aesop

theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w := by
  rw [spread_eq]
  suffices h : ∀ (L : List ℕ) (s : Option ℕ), Attains (L.foldl (row n) s) w ↔
      Attains s w ∨ ∃ z ∈ L, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w by
    simpa [Attains] using h (zs n) none
  intro L
  induction L with
  | nil => simp
  | cons z L ih =>
    intro s
    simp only [List.foldl_cons,ih,row_attains,List.mem_cons]; aesop

private def Rep (n x y z : ℕ) : Prop := z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2

theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w := by
  rw [scan_attains]
  constructor
  · rintro ⟨z,hz,y,hy,⟨hyx,hx⟩,hwd⟩
    have hz' : z ≤ n.sqrt := by simpa [zs,List.mem_range'_1] using hz
    have hzy : z ≤ y := (List.mem_range'_1.mp hy).1
    have hy' : y ≤ ((n-z^2)/2).sqrt := by
      have := (List.mem_range'_1.mp hy).2
      omega
    have hs := Nat.le_sqrt.mp hy'
    have h₂ := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hs
    have h₃ := Nat.le_sqrt.mp hz'
    rw [← pow_two] at h₂ h₃
    exact ⟨root n z y, y, z, ⟨hzy,hyx,by omega⟩, hwd⟩
  · rintro ⟨x,y,z,⟨hzy,hyx,hn⟩,hwd⟩
    have hzz : z ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hn])
    have hy' : y ≤ ((n-z^2)/2).sqrt := by
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have h := Nat.pow_le_pow_left hyx 2
      rw [hn,Nat.add_sub_cancel]
      nlinarith only [h]
    have he : n-z^2-y^2 = x^2 := by omega
    have hx : root n z y = x := by simp [root,he,Nat.sqrt_eq']
    refine ⟨z, ?_, y, ?_, ⟨by rwa [hx],by rw [hx,he]⟩,by rwa [hx]⟩
    · simpa [zs,List.mem_range'_1] using hzz
    · apply List.mem_range'_1.mpr
      omega
end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2) := by
  have ht : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=0 →
      a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0 := by decide
  have hm := (((Nat.mod_modEq x 4).pow 2).add ((Nat.mod_modEq y 4).pow 2)).add
    ((Nat.mod_modEq z 4).pow 2)
  have h0 : ((x%4)^2+(y%4)^2+(z%4)^2)%4=0 := by
    rw [show ((x%4)^2+(y%4)^2+(z%4)^2)%4=(x^2+y^2+z^2)%4 from hm,← h.2.2]
    omega
  have := ht ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩ h0
  change (x%4)%2=0 ∧ (y%4)%2=0 ∧ (z%4)%2=0 at this
  omega

theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2) := by
  rw [spread_attains,spread_attains]
  constructor
  · rintro ⟨x,y,z,hr,hw⟩
    obtain ⟨hx,hy,hz⟩ := even_of_rep hr
    obtain ⟨hzy,hyx,hn⟩ := hr
    refine ⟨x/2,y/2,z/2,⟨by omega,by omega,?_⟩,by omega⟩
    calc
      n = (x^2+y^2+z^2)/4 := by omega
      _ = ((2*(x/2))^2+(2*(y/2))^2+(2*(z/2))^2)/4 := by
        conv_lhs => rw [hx,hy,hz]
      _ = _ := by
        rw [show (2*(x/2))^2+(2*(y/2))^2+(2*(z/2))^2 =
          4*((x/2)^2+(y/2)^2+(z/2)^2) by ring]
        omega
  · rintro ⟨x,y,z,⟨hzy,hyx,hn⟩,hw⟩
    exact ⟨2*x,2*y,2*z,⟨by omega,by omega,by rw [hn]; ring⟩,by omega⟩

theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·) := by
  have h := four_attains n
  cases ha : spread (4*n) with
  | none =>
    cases hb : spread n with
    | none => rfl
    | some b => simpa [ha,hb,Attains] using h (2*b)
  | some a =>
    cases hb : spread n with
    | none => simpa [ha,hb,Attains] using h a
    | some b =>
      have h₁ := h a
      have h₂ := h (2*b)
      simp [ha,hb,Attains] at h₁ h₂
      simp
      omega

end ThreeSquareSpread


/-! Strict records for the numerical spread. The record-loop specifications up to le_of_mem_F are adapted from the accepted proof of A395008.R1.H1. -/

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

/-- One pass of the record loop. -/
private def stp (st : ℕ × Array ℕ) (k : ℕ) : ℕ × Array ℕ :=
  match spread k with
  | some s => if st.1 < s then (s, st.2.push k) else st
  | none => st

/-- The loop state after processing `1, ..., b`. -/
private def F (b : ℕ) : ℕ × Array ℕ := (List.range' 1 b).foldl stp (0, #[])

theorem records_eq (b : ℕ) : recordsThrough b = (F b).2 := by
  unfold recordsThrough
  simp
  show _ = (List.foldl stp (0, #[]) (List.range' 1 b)).2
  generalize List.range' 1 b = L
  generalize ((0 : ℕ), (#[] : Array ℕ)) = init
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    rw [List.forIn_cons, List.foldl_cons]
    cases hs : spread a with
    | none => simpa [stp, hs] using ih init
    | some s =>
      by_cases hlt : init.1 < s
      · simpa [stp, hs, hlt] using ih (s, init.2.push a)
      · simpa [stp, hs, hlt] using ih init

theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1) := by
  unfold F
  rw [List.range'_1_concat, List.foldl_append]
  simp [Nat.add_comm]

theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k := by
  unfold stp at h
  split at h
  · split at h
    · simpa using h
    · exact Or.inl h
  · exact Or.inl h

theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2 := by
  unfold stp
  split
  · split
    · simp [h]
    · exact h
  · exact h

theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b := by
  induction b with
  | zero => intro x hx; simp [F] at hx
  | succ b ih =>
    intro x hx
    rw [F_succ] at hx
    rcases mem_stp hx with h | h
    · exact Nat.le_succ_of_le (ih x h)
    · omega


private def width (n : ℕ) : ℕ := (spread n).getD 0

theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k) := by
  cases hs : spread k with
  | none => simp [stp,width,hs]
  | some v =>
    by_cases h : s.1 < v
    · simp [stp,width,hs,h,max_eq_right h.le]
    · simp [stp,width,hs,h,max_eq_left (le_of_not_gt h)]

theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r := by
  induction b with
  | zero => simp [F]; omega
  | succ b ih =>
    rw [F_succ,step_peak,max_lt_iff,ih]
    constructor
    · rintro ⟨⟨hr,hi⟩,hs⟩
      refine ⟨hr,fun i hp hb => ?_⟩
      rcases Nat.le_or_eq_of_le_succ hb with h | rfl
      · exact hi i hp h
      · exact hs
    · rintro ⟨hr,h⟩
      exact ⟨⟨hr,fun i hp hi => h i hp (by omega)⟩,h _ (by omega) (by omega)⟩

private def Record (k : ℕ) : Prop := k ∈ recordsThrough k

theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hprev : b+1 ∉ (F b).2 := fun hm => (by have := le_of_mem_F b _ hm; omega)
  have h : Record (b+1) ↔ (F b).1 < width (b+1) := by
    rw [Record,records_eq,F_succ]
    cases hs : spread (b+1) with
    | none => simp [stp,width,hs,hprev]
    | some v =>
      by_cases hp : (F b).1 < v <;> simp [stp,width,hs,hp,hprev]
  rw [h,peak_lt]
  simp only [Nat.lt_succ_iff]

theorem width_four (n : ℕ) : width (4*n) = 2*width n := by
  unfold width
  rw [spread_four]
  cases spread n <;> simp

theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',Nat.mul_assoc,width_four,ih,pow_succ',Nat.mul_assoc]

set_option maxRecDepth 8192 in
theorem initial_peak : (F 445).1 = 17 := by decide +kernel

theorem initial_sixtyfour : width 64 = 8 := by decide +kernel

end ThreeSquareSpread



/-! Reduction of all records to undominated indices not divisible by four. -/

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem bound_from_nonmultiples
    (hfree : ∀ n, 445 < n → ¬ 4 ∣ n → ¬ Record n) :
    OMA.R_oeis_a395008_R1.H2 := by
  intro k hk
  constructor
  · intro hr
    have hd : 4 ∣ k := by
      by_contra hn
      exact hfree k hk hn hr
    obtain ⟨m,rfl⟩ := hd
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < 4*m)).mp hr
    rw [width_four] at hp hl
    refine ⟨m,by omega,(record_iff (by omega)).mpr ⟨by omega,?_⟩,rfl⟩
    intro i hi hm
    have h := hl (4*i) (by omega) (by omega)
    rw [width_four] at h
    omega
  · rintro ⟨m,hm,hr,rfl⟩
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < m)).mp hr
    have h8 := hl 64 (by omega) (by omega)
    rw [initial_sixtyfour] at h8
    have h17 : ∀ i, 0 < i → i ≤ 445 → width i < 18 :=
      ((peak_lt 445 18).mp (by rw [initial_peak]; decide)).2
    apply (record_iff (by omega)).mpr
    rw [width_four]
    refine ⟨by omega,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi4
      by_cases hsmall : i ≤ 445
      · have h := h17 i hi hsmall
        omega
      by_cases hdiv : 4 ∣ i
      · obtain ⟨j,rfl⟩ := hdiv
        rw [width_four]
        have h := hl j (by omega) (by omega)
        omega
      · by_contra! hbig
        apply hfree i (by omega) hdiv
        apply (record_iff hi).mpr
        refine ⟨by omega,fun j hj hjr => ?_⟩
        have h := ih j hjr hj (by omega)
        omega

private def Narrow (n : ℕ) : Prop := ∃ x y z, Rep n x y z ∧ 148*(x-z)^2 ≤ 81*n

theorem narrow_width (n : ℕ) (hn : Narrow n) : 148*(width n)^2 ≤ 81*n := by
  obtain ⟨x,y,z,hr,hs⟩ := hn
  obtain ⟨s,he,hl⟩ := (spread_attains n (x-z)).mpr ⟨x,y,z,hr,le_rfl⟩
  have hh := Nat.pow_le_pow_left hl 2
  simp [width,he]
  omega

theorem narrow_mul_square {m : ℕ} (hm : Narrow m) (d : ℕ) : Narrow (m*d^2) := by
  obtain ⟨x,y,z,⟨hzy,hyx,he⟩,hw⟩ := hm
  refine ⟨x*d,y*d,z*d,⟨Nat.mul_le_mul_right _ hzy,Nat.mul_le_mul_right _ hyx,by rw [he]; ring⟩,?_⟩
  rw [← Nat.sub_mul, mul_pow]
  nlinarith only [Nat.mul_le_mul_right (d^2) hw]

private theorem seed_445 : width 445 = 17 := by decide +kernel
private theorem seed_130 : width 130 = 9 := by decide +kernel
private theorem seed_148 : width 148 = 12 := by decide +kernel
private theorem seed_232 : width 232 = 14 := by decide +kernel
private theorem seed_256 : width 256 = 16 := by decide +kernel

theorem lower_envelope (n : ℕ) (hn : 445 < n) :
    ∃ b, 0 < b ∧ b < n ∧ 81*n ≤ 148*(width b)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n ≤ 520
    · exact ⟨445,by decide,hn,by rw [seed_445]; omega⟩
    by_cases h2 : n ≤ 592
    · exact ⟨4*130,by decide,by omega,by rw [width_four,seed_130]; omega⟩
    by_cases h3 : n ≤ 928
    · exact ⟨4*148,by decide,by omega,by rw [width_four,seed_148]; omega⟩
    by_cases h4 : n ≤ 1024
    · exact ⟨4*232,by decide,by omega,by rw [width_four,seed_232]; omega⟩
    by_cases h5 : n ≤ 1780
    · exact ⟨4*256,by decide,by omega,by rw [width_four,seed_256]; omega⟩
    obtain ⟨b,hb,hbn,hs⟩ := ih ((n+3)/4) (by omega) (by omega)
    refine ⟨4*b,by omega,by omega,?_⟩
    rw [width_four,mul_pow]
    omega

theorem not_record_of_narrow {n : ℕ} (hn : 445 < n) (h : Narrow n) : ¬ Record n := by
  obtain ⟨b,hb,hbn,hs⟩ := lower_envelope n hn
  have hw := narrow_width n h
  intro hr
  have hlt := ((record_iff (by omega)).mp hr).2 b hb hbn
  have hg := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  omega

end ThreeSquareSpread


/-! The exact finite list of exceptions up to 1258 to the narrow-representation inequality. -/

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private def exceptions : List ℕ := [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258]

private def codes : Array ℕ := #[
  0,0,1056,1057,0,0,2081,0,0,2113,0,3105,0,0,3137,0,0,3138,3168,3169,0,4161,
  3170,0,0,0,4193,3171,0,4194,5185,0,0,4225,4195,5217,0,0,5218,0,0,4227,5249,5219,
  0,5250,6241,0,0,6242,5251,5281,0,6273,5282,0,0,5252,0,5283,0,6275,6305,0,0,6306,
  5284,7267,0,7298,6307,0,0,6337,7299,5285,0,6308,7330,0,0,6339,8291,7331,0,0,6309,0,
  0,7362,7332,0,0,8354,7363,0,0,6341,8355,7333,0,7364,7394,0,0,8356,9347,7395,0,8387,
  7365,0,0,9348,7396,9379,0,8418,10339,0,0,7366,8419,7397,0,8389,9411,0,0,8420,0,9381,
  0,9412,7398,0,0,8451,8421,9443,0,10404,9413,0,0,10435,9444,7399,0,8422,10405,0,0,8453,
  9475,9445,0,0,10467,0,0,9476,8423,9505,0,10468,9446,0,0,12419,9477,9507,0,10499,10469,0,
  0,8455,9508,9447,0,9478,11461,0,0,10470,11492,9509,0,10501,10531,0,0,11462,9479,11493,0,10532,
  9510,0,0,11524,12515,11553,0,12485,10533,0,0,9480,11525,9511,0,10503,13507,0,0,10534,11556,11495,
  0,11526,11585,0,0,10565,9512,11557,0,12518,10535,0,0,12549,11527,0,0,11588,11558,0,0,13510,
  12519,9513,0,10536,11589,0,0,10567,12581,11559,0,12611,13542,0,0,11590,11620,13603,0,12582,10537,0,
  0,12640,11560,11621,0,12613,11591,0,0,13634,12583,13605,0,15556,11622,0,0,10569,13575,11561,0,11592,
  13606,0,0,12584,12645,11623,0,12615,14567,0,0,13576,15619,13607,0,12646,11593,0,0,13638,11624,0,
  0,14599,15590,0,0,12677,12647,13669,0,13698,13639,0,0,11594,13699,11625,0,12617,13670,0,0,12648,
  16613,13609,0,13640,15683,0,0,12679,13701,13671,0,14632,11626,0,0,14663,12649,13731,0,13702,13641,0,
  0,15624,13672,15655,0,0,14633,0,0,15686,13703,11627,0,12650,14695,0,0,12681,15656,13673,0,16678,
  13734,0,0,13704,15747,17699,0,14696,15718,0,0,15748,12651,13735,0,14727,13674,0,0,16740,13705,15719,
  0,0,14697,0,0,14758,13736,15779,0,15750,15689,0,0,12683,15720,13675,0,13706,14759,0,0,14698,
  16681,13737,0,14729,18663,0,0,15690,16743,15721,0,14760,15782,0,0,15752,13707,17765,0,16713,13738,0,
  0,14791,17795,15783,0,0,14761,0,0,16775,15753,17705,0,17736,18727,0,0,13708,15784,13739,0,14731,
  17826,0,0,14762,15844,15723,0,15754,15815,0,0,14793,16807,15785,0,16746,19750,0,0,16777,13740,17829,
  0,15816,14763,0,0,17738,15755,17769,0,18821,15786,0,0,17800,16747,15847,0,16839,15817,0,0,18761,
  16809,13741,0,14764,17770,0,0,14795,15848,15787,0,16870,18853,0,0,15818,17832,19753,0,16810,18793,0,
  0,18854,16871,15849,0,16841,14765,0,0,16901,15788,17833,0,19846,15819,0,0,16872,16811,21797,0,17864,
  15850,0,0,18914,17803,19877,0,18856,17834,0,0,14797,16873,15789,0,15820,18795,0,0,16812,17925,15851,
  0,16843,18857,0,0,17804,17896,17835,0,16874,19818,0,0,17866,19849,17955,0,18827,15821,0,0,16905,
  15852,17897,0,22791,18919,0,0,18889,16875,19819,0,19850,17867,0,0,17928,21893,19881,0,18920,17898,0,
  0,15822,20903,15853,0,16845,21833,0,0,16876,17929,17837,0,17868,18921,0,0,16907,21895,17899,0,18860,
  19913,0,0,18891,17960,21865,0,17930,15854,0,0,19852,16877,19883,0,19974,17869,0,0,19914,17900,17961,
  0,18953,18861,0,0,20875,17931,19945,0,20906,18923,0,0,19013,19884,15855,0,16878,17962,0,0,16909,
  21988,17901,0,21898,19946,0,0,17932,20907,21929,0,18924,18985,0,0,19015,19977,17963,0,18955,21990,0,
  0,22890,16879,19947,0,22921,17902,0,0,18986,17933,21991,0,19978,18925,0,0,20038,17964,20065,0,20970,
  19917,0,0,19017,19948,20009,0,22022,18987,0,0,16911,20909,17903,0,17934,25894,0,0,18926,20971,17965,
  0,18957,20010,0,0,19918,21932,19949,0,18988,21963,0,0,19980,23976,24035,0,20941,20041,0,0,19019,
  17935,20011,0,21063,17966,0,0,21003,22025,21933,0,21964,18989,0,0,20042,19981,21995,0,21034,23017,0,
  0,26918,20012,25959,0,22956,23978,0,0,17936,0,17967,0,18959,20043,0,0,18990,21035,19951,0,19982,
  22087,0,0,19021,22027,20013,0,20974,20074,0,0,21005,25001,22117,0,20044,22058,0,0,21966,17968,21997,
  0,23080,18991,0,0,22028,19983,20075,0,21067,20014,0,0,22989,20975,22059,0,23020,20045,0,0,23111,
  21037,27943,0,21098,21998,0,0,22090,20076,17969,0,18992,23141,0,0,19023,22060,20015,0,22150,23021,0,
  0,20046,21099,22121,0,21038,22091,0,0,25004,22151,20077,0,21069,24013,0,0,26986,24044,22061,0,25066,
  18993,0,0,21100,20016,22181,0,22092,20047,0,0,25996,21039,26027,0,23084,20078,0,0,21131,22031,22123,
  0,25157,22062,0,0,23115,21101,22183,0,23175,23023,0,0,19025,26028,20017,0,20048,23085,0,0,21040,
  22124,20079,0,21071,24046,0,0,22032,24077,22063,0,21102,26179,0,0,22094,22155,22185,0,23055,23147,0,
  0,21133,25069,22125,0,28042,20049,0,0,23117,20080,24047,0,24078,22186,0,0,22156,21103,24109,0,23148,
  22095,0,0,24200,26092,26153,0,25070,22126,0,0,25101,26123,22187,0,23179,23209,0,0,20050,22157,20081,
  0,21073,23149,0,0,21104,25193,22065,0,22096,24141,0,0,21135,22188,22127,0,23088,26185,0,0,23119,
  24172,26155,0,22158,24261,0,0,24080,28076,24111,0,27116,20082,0,0,24142,21105,22189,0,23181,22097,0,
  0,25103,22128,24173,0,25134,23089,0,0,27178,22159,28077,0,23212,23151,0,0,24204,24112,26095,0,26126,
  22190,0,0,25196,28200,20083,0,21106,24174,0,0,21137,25135,22129,0,26188,23213,0,0,22160,24205,28201,
  0,23152,26278,0,0,25312,26127,22191,0,23183,26158,0,0,24266,24236,24175,0,25258,26189,0,0,23214,
  21107,28141,0,24206,22130,0,0,28172,22161,30123,0,25198,23153,0,0,23245,22192,24237,0,25289,24145,0,
  0,25229,24176,26281,0,29133,23215,0,0,29164,25137,26221,0,24268,24298,0,0,21139,25199,22131,0,22162,
  24238,0,0,23154,26160,22193,0,23185,26191,0,0,24146,29165,24177,0,23216,24269,0,0,24208,25261,26283,
  0,25169,27183,0,0,23247,26253,24239,0,27275,27305,0,0,25231,22163,26161,0,26192,22194,0,0,24270,
  28175,26223,0,25262,23217,0,0,27306,24209,28327,0,27184,28237,0,0,27215,24240,24301,0,25293,26315,0,
  0,27246,29167,26285,0,26374,24271,0,0,22164,25263,22195,0,23187,31211,0,0,23218,26255,24179,0,24210,
  24302,0,0,23249,0]

private def valid (n c : ℕ) : Prop :=
  let x := c/1024
  let y := c/32%32
  let z := c%32
  z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n

private instance (n c : ℕ) : Decidable (valid n c) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private theorem finite_check : ∀ i : Fin 1259, 0 < i.val → i.val % 4 ≠ 0 →
    i.val % 8 ≠ 7 → i.val ∉ exceptions → valid i.val codes[i.val]! := by decide +kernel

theorem small_narrow {n : ℕ} (hn : 0 < n) (hu : n ≤ 1258) (h4 : ¬ 4 ∣ n)
    (h8 : n%8 ≠ 7) (he : n ∉ exceptions) : Narrow n := by
  have h := finite_check ⟨n,by omega⟩ hn (by change n%4 ≠ 0; omega) h8 he
  obtain ⟨hzy,hyx,hs,hw⟩ := h
  exact ⟨_,_,_,⟨hzy,hyx,hs⟩,hw⟩

set_option maxRecDepth 12000 in
private theorem bad_values : exceptions.all (fun n => decide (81*n < 148*(width n)^2)) = true := by
  decide +kernel

theorem exception_not_narrow {n : ℕ} (h : n ∈ exceptions) : ¬ Narrow n := by
  have hw := of_decide_eq_true ((List.all_eq_true.mp bad_values) n h)
  exact fun hn => (not_lt_of_ge (narrow_width n hn)) hw

theorem exception_not_record {n : ℕ} (hg : 445 < n) (h : n ∈ exceptions) : ¬ Record n := by
  have cases' : n=802 ∨ n=1258 := by
    simp [exceptions] at h
    omega
  rcases cases' with rfl | rfl
  · intro hr
    have hs := ((record_iff (by decide : 0 < 802)).mp hr).2 592 (by decide) (by decide)
    have h₁ : width 592 = 24 := by decide +kernel
    have h₂ : width 802 = 21 := by decide +kernel
    omega
  · intro hr
    have hs := ((record_iff (by decide : 0 < 1258)).mp hr).2 1024 (by decide) (by decide)
    have h₁ : width 1024 = 32 := by decide +kernel
    have h₂ : width 1258 = 27 := by decide +kernel
    omega

end ThreeSquareSpread


namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private theorem rep_mod_eight {n x y z : ℕ} (h : Rep n x y z) : n%8 ≠ 7 := by
  have tab : ∀ a b c : Fin 8, (a.val^2+b.val^2+c.val^2)%8 ≠ 7 := by decide
  have hm := (((Nat.mod_modEq x 8).pow 2).add ((Nat.mod_modEq y 8).pow 2)).add
    ((Nat.mod_modEq z 8).pow 2)
  rw [h.2.2,← show ((x%8)^2+(y%8)^2+(z%8)^2)%8 = (x^2+y^2+z^2)%8 from hm]
  exact tab ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩

theorem record_mod_eight {n : ℕ} (hn : 0 < n) (hr : Record n) : n%8≠7 := by
  have hw := ((record_iff hn).mp hr).1
  cases hs : spread n with
  | none => simp [width,hs] at hw
  | some w =>
    obtain ⟨x,y,z,hrep,_⟩ := (spread_attains n w).mp ⟨w,hs,le_rfl⟩
    exact rep_mod_eight hrep

theorem odd_prime_square_mod_eight {p : ℕ} (hp : p.Prime) (h2 : p≠2) :
    p^2 ≡ 1 [MOD 8] := by
  have ht : ∀ a : Fin 8, a.val%2=1 → a.val^2%8=1 := by decide
  have hh := (Nat.mod_modEq p 8).pow 2
  have ho := hp.odd_of_ne_two h2
  have hp2 := Nat.odd_iff.mp ho
  have hh' := ht ⟨p%8,by omega⟩ (by change (p%8)%2=1; omega)
  exact hh.symm.trans hh'

end ThreeSquareSpread

namespace OMA.R_oeis_a395008_R1_H2_R1
open ThreeSquareSpread

/-- Balanced representations on large admissible squarefree spheres. -/
def H1 : Prop :=
  ∀ n : ℕ, 1258 < n → Squarefree n → n%8≠7 →
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n

/-- Balanced representations after multiplying any one of the eighteen
exceptional small integers by the square of one odd prime. -/
def H2 : Prop :=
  ∀ m ∈ ([1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258] : List ℕ), ∀ p : ℕ, p.Prime → p≠2 → 1258 < m*p^2 →
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ m*p^2 = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*(m*p^2)

theorem main : H1 → H2 → OMA.R_oeis_a395008_R1.H2 := by
  intro hsf hprime
  have toNarrow {n : ℕ} (h : ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n) : Narrow n := by
    obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := h
    exact ⟨x,y,z,⟨hzy,hyx,he⟩,hw⟩
  have classif (n : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (h8 : n%8≠7) :
      n ∈ exceptions ∨ Narrow n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 1258
      · by_cases h : n ∈ exceptions
        · exact Or.inl h
        · exact Or.inr (small_narrow hn small h4 h8 h)
      apply Or.inr
      by_cases sf : Squarefree n
      · exact toNarrow (hsf n (by omega) sf h8)
      rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,hp,m,he⟩ := sf
      have hn' : n=m*p^2 := by simpa [pow_two,mul_comm] using he
      have mp : 0 < m := by
        by_contra! hm
        simp [show m=0 by omega] at hn'
        omega
      have h2 : p≠2 := by
        rintro rfl
        rw [hn'] at h4
        exact h4 (dvd_mul_left 4 m)
      have hm4 : ¬ 4 ∣ m := fun hd => h4 (hn' ▸ dvd_mul_of_dvd_left hd _)
      have hmod := (ThreeSquareSpread.odd_prime_square_mod_eight hp h2).mul_left m
      have hm8 : m%8≠7 := by
        rw [hn'] at h8
        rw [mul_one] at hmod
        have heq : (m*p^2)%8 = m%8 := hmod
        omega
      have hm_lt : m < n := by
        rw [hn']
        exact lt_mul_of_one_lt_right mp (one_lt_pow₀ hp.one_lt (by decide))
      rcases ih m hm_lt mp hm4 hm8 with hexc | hnarrow
      · exact hn' ▸ toNarrow (hprime m hexc p hp h2 (by omega))
      · exact hn' ▸ narrow_mul_square hnarrow p
  apply bound_from_nonmultiples
  intro n hg h4 hr
  have h8 := record_mod_eight (by omega) hr
  rcases classif n (by omega) h4 h8 with h | h
  · exact exception_not_record hg h hr
  · exact not_record_of_narrow hg h hr

end OMA.R_oeis_a395008_R1_H2_R1


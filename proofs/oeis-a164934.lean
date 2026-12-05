import OMAStatements.S_oeis_a164934

/-!
# Equal-sum triples of disjoint nonempty subsets

Vaclav Kotesovec's asymptotic for OEIS A164934 follows from Fourier inversion
for four labelled colours. Every unordered triple has six labellings, and
there is one empty colouring. The characteristic function has a Gaussian
limit when both frequencies are multiplied by n^(-3/2). A uniform sine-square
bound controls the part of the inversion integral outside the central square.
The limiting Gaussian has mass 24π/√3.

The sequence and conjecture are from OEIS A164934. Its registered Lean
statement and original problem credit are in the imported source.
-/


section A164934Part1

/-! Counting labelled colours for Kotesovec's A164934 conjecture.
Colour zero is unused. The all-zero colouring accounts for the constant term. -/
namespace OMA.A164934.Count

open Finset
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Fin 4

def total {n : ℕ} (w : Word n) (c : Fin 3) : ℕ :=
  ∑ i : Fin n, if w i = c.succ then i.val + 1 else 0

private def position (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' _ _ h := Fin.ext (Nat.add_right_cancel h)

private def part {n : ℕ} (w : Word n) (c : Fin 3) : Finset ℕ :=
  (univ.filter (fun i => w i = c.succ)).map (position n)

private lemma in_part {n : ℕ} (w : Word n) (c : Fin 3) (i : Fin n) :
    i.val + 1 ∈ part w c ↔ w i = c.succ := by
  change position n i ∈ (univ.filter _).map _ ↔ _
  simp

private lemma bounded {n : ℕ} (w : Word n) (c : Fin 3) :
    part w c ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  have hi := i.isLt
  change i.val + 1 ∈ Icc 1 n
  rw [mem_Icc]
  omega

private lemma part_sum {n : ℕ} (w : Word n) (c : Fin 3) :
    ∑ x ∈ part w c, x = total w c := by
  simp only [part, total, sum_map, sum_filter]
  rfl

private lemma apart {n : ℕ} (w : Word n) {c d : Fin 3} (h : c ≠ d) :
    Disjoint (part w c) (part w d) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  have e := (in_part w d i).mp hy
  exact h (Fin.succ_inj.mp ((mem_filter.mp hi).2.symm.trans e))

private def Good {n : ℕ} (w : Word n) := ∀ c d, total w c = total w d

private lemma nonempty_parts {n : ℕ} {w : Word n} (h : Good w) (nz : w ≠ 0)
    (c : Fin 3) : (part w c).Nonempty := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! z
    exact nz (funext z)
  obtain ⟨d, hd⟩ := Fin.eq_succ_of_ne_zero hi
  have hm := (in_part w d i).mpr hd
  have hpos : 0 < ∑ x ∈ part w d, x := by
    have e := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hm
    omega
  by_contra hn
  have hempty : part w c = ∅ := not_nonempty_iff_eq_empty.mp hn
  rw [part_sum, ← h c d, ← part_sum, hempty, sum_empty] at hpos
  omega

private lemma distinct_parts {n : ℕ} {w : Word n} (h : Good w) (nz : w ≠ 0) :
    Function.Injective (part w) := by
  intro c d e
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_parts h nz c
  exact disjoint_left.mp (apart w hne) hx (e ▸ hx)

private def family {n : ℕ} (w : Word n) := univ.image (part w)

private def selections (n : ℕ) :=
  (Icc 1 n).powerset.powerset.filter fun F =>
    F.card = 3 ∧ (∀ A ∈ F, A.Nonempty) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
      (∀ A ∈ F, ∀ B ∈ F, ∑ i ∈ A, i = ∑ i ∈ B, i)

private lemma family_mem {n : ℕ} {w : Word n} (h : Good w) (nz : w ≠ 0) :
    family w ∈ selections n := by
  have mem : ∀ A, A ∈ family w ↔ ∃ c, part w c = A := by
    simp [family]
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨c, rfl⟩ := (mem _).mp hA
    exact mem_powerset.mpr (bounded w c)
  · simp [family, card_image_of_injective _ (distinct_parts h nz)]
  · intro A hA
    obtain ⟨c, rfl⟩ := (mem _).mp hA
    exact nonempty_parts h nz c
  · intro A hA B hB ne
    obtain ⟨c, rfl⟩ := (mem _).mp hA
    obtain ⟨d, rfl⟩ := (mem _).mp hB
    exact apart w fun e => ne (congrArg _ e)
  · intro A hA B hB
    obtain ⟨c, rfl⟩ := (mem _).mp hA
    obtain ⟨d, rfl⟩ := (mem _).mp hB
    simpa only [part_sum] using h c d

private noncomputable def paint {n : ℕ} {F : Finset (Finset ℕ)}
    (e : Fin 3 ≃ F) : Word n := fun i =>
  if h : ∃ c, i.val + 1 ∈ (e c).val then h.choose.succ else 0

private lemma paint_color {n : ℕ} {F : Finset (Finset ℕ)} (hF : F ∈ selections n)
    (e : Fin 3 ≃ F) (c : Fin 3) (i : Fin n) :
    paint e i = c.succ ↔ i.val + 1 ∈ (e c).val := by
  have hd := (mem_filter.mp hF).2.2.2.1
  unfold paint
  split_ifs with h
  · obtain hmem := h.choose_spec
    rw [Fin.succ_inj]
    constructor
    · rintro rfl
      exact hmem
    · intro hc
      by_contra hn
      have hne : (e h.choose).val ≠ (e c).val :=
        fun he => hn (e.injective (Subtype.ext he))
      exact disjoint_left.mp (hd _ (e h.choose).prop _ (e c).prop hne) hmem hc
  · exact iff_of_false (Fin.succ_ne_zero c).symm fun hc => h ⟨c, hc⟩

private lemma paint_part {n : ℕ} {F : Finset (Finset ℕ)} (hF : F ∈ selections n)
    (e : Fin 3 ≃ F) (c : Fin 3) : part (paint (n := n) e) c = (e c).val := by
  have hb := mem_powerset.mp ((mem_powerset.mp (mem_filter.mp hF).1) (e c).prop)
  ext x
  by_cases h : x ∈ Icc 1 n
  · obtain ⟨hx, hxn⟩ := mem_Icc.mp h
    let i : Fin n := ⟨x-1, by omega⟩
    have hi : i.val + 1 = x := by dsimp [i]; omega
    rw [← hi, in_part, paint_color hF]
  · exact iff_of_false (fun hm => h (bounded _ _ hm)) (fun hm => h (hb hm))

private lemma eq_of_parts {n : ℕ} {u v : Word n} (h : ∀ c, part u c = part v c) : u = v := by
  funext i
  have he (c : Fin 3) : u i = c.succ ↔ v i = c.succ := by
    rw [← in_part, ← in_part, h]
  by_cases hu : u i = 0
  · by_contra ne
    have hv : v i ≠ 0 := fun hv => ne (hu.trans hv.symm)
    obtain ⟨c, hc⟩ := Fin.eq_succ_of_ne_zero hv
    exact (Fin.succ_ne_zero c) (((he c).mpr hc).symm.trans hu)
  · obtain ⟨c, hc⟩ := Fin.eq_succ_of_ne_zero hu
    exact hc.trans ((he c).mp hc).symm

private noncomputable def label {n : ℕ} {F : Finset (Finset ℕ)} {w : Word n}
    (h : Good w) (nz : w ≠ 0) (hf : family w = F) : Fin 3 ≃ F :=
  Equiv.ofBijective (fun c => ⟨part w c, hf ▸ mem_image_of_mem _ (mem_univ c)⟩) (by
    constructor
    · intro i j e
      exact distinct_parts h nz (congrArg Subtype.val e)
    · rintro ⟨A, hA⟩
      rw [← hf] at hA
      obtain ⟨c, _, hc⟩ := mem_image.mp hA
      exact ⟨c, Subtype.ext hc⟩)

private lemma paint_family {n : ℕ} {F : Finset (Finset ℕ)} (hF : F ∈ selections n)
    (e : Fin 3 ≃ F) : family (paint (n := n) e) = F := by
  ext A
  constructor
  · intro hm
    obtain ⟨c, _, rfl⟩ := mem_image.mp hm
    rw [paint_part hF]
    exact (e c).prop
  · intro ha
    obtain ⟨c,hc⟩ := e.surjective ⟨A,ha⟩
    exact mem_image.mpr ⟨c, mem_univ _, (paint_part hF e c).trans (congrArg Subtype.val hc)⟩

private lemma six {n : ℕ} {F : Finset (Finset ℕ)} (hF : F ∈ selections n) :
    (((univ.filter (Good (n := n))).erase 0).filter (fun w => family w = F)).card = 6 := by
  have he : Nonempty (Fin 3 ≃ F) :=
    ⟨(Fintype.equivFinOfCardEq (by simpa using (mem_filter.mp hF).2.1)).symm⟩
  have hcard : (univ : Finset (Fin 3 ≃ F)).card = 6 := by
    rw [card_univ, Fintype.card_equiv he.some]
    decide
  rw [← hcard]
  symm
  apply card_bij (fun e _ => paint e)
  · intro e _
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, paint_family hF e⟩
    · intro hz
      have hh := (mem_filter.mp hF).2.2.1 _ (e 0).prop
      rw [← paint_part hF e, hz] at hh
      simp [part] at hh
    · intro c d
      rw [← part_sum, ← part_sum, paint_part hF, paint_part hF]
      exact (mem_filter.mp hF).2.2.2.2 _ (e c).prop _ (e d).prop
  · intro e _ f _ heq
    apply Equiv.ext
    intro c
    apply Subtype.ext
    rw [← paint_part hF e c, ← paint_part hF f c, heq]
  · intro w hw
    obtain ⟨hm,hfam⟩ := mem_filter.mp hw
    obtain ⟨nz,hg⟩ := mem_erase.mp hm
    let e := label (mem_filter.mp hg).2 nz hfam
    refine ⟨e, mem_univ _, eq_of_parts fun c => ?_⟩
    exact paint_part hF e c

/-- The all-unused colouring and six labellings for each registered selection. -/
theorem card_good (n : ℕ) :
    (univ.filter (fun w : Word n => ∀ c d : Fin 3, total w c = total w d)).card =
      1 + 6 * OMA.S_oeis_a164934.a n := by
  let all := univ.filter (Good (n := n))
  have hz : (0 : Word n) ∈ all := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro c d
    simp [total, Ne.symm (Fin.succ_ne_zero c), Ne.symm (Fin.succ_ne_zero d)]
  have hm : Set.MapsTo (family (n := n)) (all.erase 0 : Finset (Word n)) (selections n) := by
    intro w hw
    obtain ⟨nz,h⟩ := mem_erase.mp hw
    exact family_mem (mem_filter.mp h).2 nz
  have hs := card_eq_sum_card_fiberwise hm
  have hsum : (all.erase 0).card = (selections n).card * 6 := by
    calc
      _ = _ := hs
      _ = ∑ _ ∈ selections n, 6 := sum_congr rfl fun _ hF => six hF
      _ = _ := by simp
  have ha := card_erase_add_one hz
  have reg : OMA.S_oeis_a164934.a n = (selections n).card := by
    unfold OMA.S_oeis_a164934.a selections
    apply congrArg Finset.card
    ext F
    simp
  rw [reg]
  have hg : (univ.filter (fun w : Word n => ∀ c d : Fin 3, total w c = total w d)) = all := by
    ext w
    simp [all, Good]
  rw [hg]
  omega

end OMA.A164934.Count

end A164934Part1

section A164934Part2

open scoped BigOperators
open Finset Complex Filter Topology

namespace OMA.A164934.Fourier

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)
noncomputable def phi (x y : ℝ) : ℂ := (1 + phase x + phase y + phase (-(x+y))) / 4
noncomputable def quad (x y : ℝ) : ℝ := (x^2+x*y+y^2)/4

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]

lemma norm_phi_le (x y : ℝ) : ‖phi x y‖ ≤ 1 := by
  have h₁ := norm_add_le (1 : ℂ) (phase x)
  have h₂ := norm_add_le (1 + phase x) (phase y)
  have h₃ := norm_add_le (1 + phase x + phase y) (phase (-(x+y)))
  simp only [norm_one,norm_phase] at h₁ h₂ h₃
  simpa [phi, norm_div] using (show ‖1 + phase x + phase y + phase (-(x+y))‖ / 4 ≤ 1 by linarith)

lemma quad_nonneg (x y : ℝ) : 0 ≤ quad x y := by
  unfold quad
  nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

private noncomputable def poly (u : ℝ) : ℂ := 1+(u:ℂ)*I-(u:ℂ)^2/2

private lemma phase_error {u : ℝ} (hu : |u| ≤ 1) :
    ‖phase u - poly u‖ ≤ |u|^3 := by
  have hn : ‖(u:ℂ)*I‖ = |u| := by simp
  have he := Complex.exp_bound (n:=3) (x:=(u:ℂ)*I) (by simpa [hn] using hu) (by decide)
  have hp : (∑ m ∈ range 3, ((u:ℂ)*I)^m / (m.factorial:ℂ)) = poly u := by
    norm_num [sum_range_succ,poly, Nat.factorial, mul_pow, Complex.I_sq]
    ring
  rw [hn,hp] at he
  norm_num [Nat.factorial] at he
  change ‖Complex.exp ((u:ℂ)*I) - poly u‖ ≤ |u|^3
  nlinarith [abs_nonneg u, pow_nonneg (abs_nonneg u) 3]

lemma phi_error {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hst : |s+t| ≤ 1) :
    ‖phi s t - (1-(quad s t : ℂ))‖ ≤ (|s|^3 + |t|^3 + |s+t|^3)/4 := by
  have h₁ := phase_error hs
  have h₂ := phase_error ht
  have h₃ := phase_error (u:=-(s+t)) (by rw [abs_neg]; exact hst)
  rw [abs_neg] at h₃
  have E : phi s t - (1-(quad s t : ℂ)) =
      ((phase s - poly s) + (phase t - poly t) + (phase (-(s+t)) - poly (-(s+t))))/4 := by
    unfold phi quad poly
    push_cast
    ring
  rw [E, norm_div]
  norm_num only [Complex.norm_ofNat]
  gcongr
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans
    (add_le_add (add_le_add h₁ h₂) h₃))

lemma product_error {ι : Type*} (F : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ F, ‖f i‖ ≤ 1) (hg : ∀ i ∈ F, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ F, f i) - ∏ i ∈ F, g i‖ ≤ ∑ i ∈ F, ‖f i-g i‖ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hgS : ∀ i ∈ S, ‖g i‖ ≤ 1 := fun i hi => hg i (mem_insert_of_mem hi)
    have hgp : ‖∏ i ∈ S, g i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) hgS
    have hi := ih (fun i h => hf i (mem_insert_of_mem h)) hgS
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    have E : f a * (∏ i ∈ S, f i) - g a * (∏ i ∈ S, g i) =
        (f a - g a) * (∏ i ∈ S, g i) + f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) := by ring
    rw [E]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hgp (norm_nonneg _)).trans_eq (mul_one _))
      (((mul_le_mul_of_nonneg_right (hf a (mem_insert_self _ _)) (norm_nonneg _)).trans_eq
        (one_mul _)).trans hi)

lemma phi_gaussian_error {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hst : |s+t| ≤ 1) (hq : quad s t ≤ 1) :
    ‖phi s t - Complex.exp (-(quad s t : ℂ))‖ ≤
      (|s|^3+|t|^3+|s+t|^3)/4 + (quad s t)^2 := by
  have hn : ‖-(quad s t : ℂ)‖ = quad s t := by simp [abs_of_nonneg (quad_nonneg _ _)]
  have he := Complex.norm_exp_sub_one_sub_id_le (x:=-(quad s t : ℂ)) (by rwa [hn])
  rw [hn] at he
  have E : ‖(1-(quad s t : ℂ)) - Complex.exp (-(quad s t : ℂ))‖ ≤ (quad s t)^2 := by
    rw [norm_sub_rev]
    have eq : Complex.exp (-(quad s t : ℂ)) - (1-(quad s t : ℂ)) =
        Complex.exp (-(quad s t : ℂ)) - 1 - (-(quad s t : ℂ)) := by ring
    rwa [eq]
  have htriangle := dist_triangle (phi s t) (1-(quad s t : ℂ)) (Complex.exp (-(quad s t : ℂ)))
  simp only [dist_eq_norm] at htriangle
  exact htriangle.trans
    (add_le_add (phi_error hs ht hst) E)

lemma scaled_error (x y : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : |u*x| ≤ 1) (hy : |u*y| ≤ 1) (hxy : |u*(x+y)| ≤ 1)
    (hq : u^2 * quad x y ≤ 1) :
    ‖phi (u*x) (u*y) - Complex.exp (-((u^2 * quad x y : ℝ) : ℂ))‖ ≤
        u^3 * ((|x|^3+|y|^3+|x+y|^3)/4 + (quad x y)^2) := by
  have hscale : quad (u*x) (u*y) = u^2*quad x y := by unfold quad; ring
  have H := phi_gaussian_error hx hy (by simpa [mul_add] using hxy) (by simpa [hscale] using hq)
  rw [hscale] at H
  apply H.trans
  rw [← mul_add,abs_mul,abs_mul,abs_mul,abs_of_nonneg hu]
  nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hu 3)
    (sq_nonneg (quad x y))) (sub_nonneg.mpr hu1)]

lemma gaussian_product {ι : Type*} (F : Finset ι) (w : ι → ℝ) (x y δ : ℝ)
    (hw : ∀ j ∈ F, 0 ≤ w j ∧ w j ≤ δ) (hδ1 : δ ≤ 1)
    (hx : δ*|x| ≤ 1) (hy : δ*|y| ≤ 1) (hxy : δ*|x+y| ≤ 1)
    (hq : δ^2*quad x y ≤ 1) :
    ‖(∏ j ∈ F, phi (w j*x) (w j*y)) -
        Complex.exp (-(quad x y : ℂ) * (↑(∑ j ∈ F, (w j)^2) : ℂ))‖ ≤
        F.card * δ^3 * ((|x|^3+|y|^3+|x+y|^3)/4 + (quad x y)^2) := by
  let C : ℝ := (|x|^3+|y|^3+|x+y|^3)/4 + (quad x y)^2
  let g (j : ι) : ℂ := Complex.exp (-((w j^2 * quad x y : ℝ) : ℂ))
  have hg (j : ι) (_ : j ∈ F) : ‖g j‖ ≤ 1 := by
    simp only [g, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (quad_nonneg _ _))
  have hgprod : (∏ j ∈ F, g j) =
      Complex.exp (-(quad x y : ℂ) * (↑(∑ j ∈ F, (w j)^2) : ℂ)) := by
    unfold g
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have cc : 0 ≤ C := by dsimp [C]; positivity
  have err (j : ι) (hj : j ∈ F) : ‖phi (w j*x) (w j*y) - g j‖ ≤ δ^3*C := by
    obtain ⟨hw0,hw1⟩ := hw j hj
    have hbound (v : ℝ) (hv : δ*|v| ≤ 1) : |w j*v| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg hw0]
      exact (mul_le_mul_of_nonneg_right hw1 (abs_nonneg v)).trans hv
    have hquad : (w j)^2*quad x y ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hw1 2) (quad_nonneg _ _)).trans hq
    exact (scaled_error x y hw0 (hw1.trans hδ1) (hbound _ hx) (hbound _ hy) (hbound _ hxy)
      hquad).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hw1 3) cc)
  rw [← hgprod]
  apply (product_error F _ g (fun _ _ => norm_phi_le _ _) hg).trans
  calc
    _ ≤ ∑ _j ∈ F, δ^3*C := sum_le_sum err
    _ = _ := by simp [C, mul_assoc]

private lemma sum_weights_poly (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1)^2) = n*(n+1)*(2*(n:ℝ)+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

noncomputable def weight (n j : ℕ) : ℝ := ((j:ℝ)+1)/((n:ℝ)*Real.sqrt n)
noncomputable def delta (n : ℕ) : ℝ := (Real.sqrt (n:ℝ))⁻¹

private lemma sum_weights_sq {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range n, weight n j ^2 = (1+1/(n:ℝ))*(2+1/(n:ℝ))/6 := by
  have n0 : (n:ℝ) ≠ 0 := by positivity
  have s0 : Real.sqrt (n:ℝ) ≠ 0 := by positivity
  simp only [weight, div_pow, ← sum_div, sum_weights_poly, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

private lemma weight_bounds {n j : ℕ} (hn : 0 < n) (hj : j ∈ range n) :
    0 ≤ weight n j ∧ weight n j ≤ delta n := by
  have hjn : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (mem_range.mp hj)
  have hpn : (0:ℝ)<n := by exact_mod_cast hn
  constructor
  · dsimp [weight]; positivity
  · dsimp [weight,delta]
    rw [div_le_iff₀ (by positivity)]
    rwa [mul_left_comm, inv_mul_cancel₀ (show Real.sqrt (n:ℝ) ≠ 0 by positivity),mul_one]

private lemma tendsto_delta : Tendsto delta atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma error_scale {n : ℕ} (hn : 0 < n) : (n:ℝ)*delta n ^3 = delta n := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have hs0 : Real.sqrt (n:ℝ) ≠ 0 := by positivity
  unfold delta
  field_simp
  exact hs.symm

theorem pointwise_gaussian (x y : ℝ) :
    Tendsto (fun n : ℕ => ∏ j ∈ range n, phi (weight n j*x) (weight n j*y))
      atTop (𝓝 (Complex.exp (-(((x^2+x*y+y^2)/12:ℝ):ℂ)))) := by
  let C : ℝ := (|x|^3+|y|^3+|x+y|^3)/4+(quad x y)^2
  let g (n : ℕ) : ℂ := Complex.exp (-(quad x y : ℂ) *
    (↑((1+1/(n:ℝ))*(2+1/(n:ℝ))/6) : ℂ))
  have hδ (t : ℝ) : ∀ᶠ n in atTop, delta n * t ≤ 1 := by
    have ht : Tendsto (fun n => delta n*t) atTop (𝓝 (0*t)) :=
      tendsto_delta.mul tendsto_const_nhds
    exact (ht.eventually_le_const (by norm_num))
  have hquad : ∀ᶠ n in atTop, delta n ^2 * quad x y ≤ 1 := by
    have ht : Tendsto (fun n => delta n^2*quad x y) atTop (𝓝 (0^2*quad x y)) :=
      (tendsto_delta.pow 2).mul tendsto_const_nhds
    exact ht.eventually_le_const (by norm_num)
  have hclose : Tendsto (fun n : ℕ =>
      ‖(∏ j ∈ range n, phi (weight n j*x) (weight n j*y)) - g n‖) atTop (𝓝 0) := by
    refine squeeze_zero' (g:=fun n => delta n*C) (Eventually.of_forall fun n => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0,hδ 1,hδ |x|,hδ |y|,hδ |x+y|,hquad]
        with n hn h1 hx hy hxy hq
      have H := gaussian_product (range n) (weight n) x y (delta n)
        (fun j hj => weight_bounds hn hj) (by simpa using h1) hx hy hxy hq
      rw [card_range,error_scale hn,sum_weights_sq hn] at H
      exact (show _ ≤ delta n*C from H)
    · simpa using (tendsto_delta.mul (tendsto_const_nhds (x:=C)))
  have hinv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hcoef : Tendsto (fun n : ℕ => (1+1/(n:ℝ))*(2+1/(n:ℝ))/6) atTop (𝓝 ((1+0)*(2+0)/6)) :=
    ((tendsto_const_nhds.add hinv).mul (tendsto_const_nhds.add hinv)).div_const _
  have hg := Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds (x:=-(quad x y : ℂ)) |>.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hcoef))
  have hgauss : Tendsto g atTop (𝓝 (Complex.exp (-(((x^2+x*y+y^2)/12:ℝ):ℂ)))) := by
    have eq : -(quad x y : ℂ) * (↑(((1+0)*(2+0)/6):ℝ) : ℂ) =
        -(((x^2+x*y+y^2)/12:ℝ):ℂ) := by unfold quad; push_cast; ring
    rw [← eq]
    exact hg
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr hclose
  simpa using hd.add hgauss

end OMA.A164934.Fourier

end A164934Part2

section A164934Part3

/-! A uniform finite trigonometric estimate for the Fourier inversion in A164934. -/

namespace OMA.A164934Tail

open Finset Real

/-- The sum on indices 1 through n. -/
noncomputable def sineSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, Real.sin (((i:ℝ)+1)*t/2)^2

private theorem half_chord {x : ℝ} (hx : 0≤x) (hpi : x≤π/2) :
    x/2 ≤ Real.sin x := by
  have h : (1/2:ℝ) ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  calc x/2 = (1/2)*x := by ring
       _ ≤ (2/π)*x := mul_le_mul_of_nonneg_right h hx
       _ ≤ Real.sin x := Real.mul_le_sin hx hpi

private theorem shifted_sum_le {f : ℕ → ℝ} (hf : ∀ i,0≤f i) {m n : ℕ} (le : m≤n) :
    (∑ i ∈ range (n-m), f (m+i)) ≤ ∑ i ∈ range n, f i := by
  have split := sum_range_add f m (n-m)
  rw [Nat.add_sub_of_le le] at split
  rw [split]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => hf i)

set_option maxHeartbeats 1200000 in
/-- The small-angle contribution from the final half of the indices. -/
theorem near {n : ℕ} {t : ℝ} (ht : 0≤t) (h : n*t≤π) :
    (n:ℝ)^3*t^2/128 ≤ sineSum n t := by
  let m := n/2
  have hm : m ≤ n := Nat.div_le_self _ _
  let f (i : ℕ) : ℝ := Real.sin (((i:ℝ)+1)*t/2)^2
  have term (i : ℕ) (hi : i ∈ range (n-m)) : ((n:ℝ)*t/8)^2 ≤ f (m+i) := by
    have hi' := mem_range.mp hi
    have hi1 : m+i+1≤n := by omega
    have hi2 : n≤2*(m+i+1) := by dsimp [m]; omega
    have r1 : (m:ℝ)+i+1≤n := by exact_mod_cast hi1
    have r2 : (n:ℝ)≤2*((m:ℝ)+i+1) := by exact_mod_cast hi2
    have chord := half_chord (by positivity : 0≤((m:ℝ)+i+1)*t/2)
      (show ((m:ℝ)+i+1)*t/2≤π/2 by linarith only [h,mul_le_mul_of_nonneg_right r1 ht])
    have z : (n:ℝ)*t/8 ≤ Real.sin (((m:ℝ)+i+1)*t/2) := by
      linarith only [chord,mul_le_mul_of_nonneg_right r2 ht]
    simpa [f] using pow_le_pow_left₀ (by positivity) z 2
  have count : (n:ℝ)/2 ≤ ((n-m:ℕ):ℝ) := by
    have nat : n ≤ 2*(n-m) := by dsimp [m]; omega
    have rr : (n:ℝ)≤2*((n-m:ℕ):ℝ) := by exact_mod_cast nat
    linarith
  calc
    _ = ((n:ℝ)/2)*((n:ℝ)*t/8)^2 := by ring
    _ ≤ ((n-m:ℕ):ℝ)*((n:ℝ)*t/8)^2 := mul_le_mul_of_nonneg_right count (sq_nonneg _)
    _ ≤ ∑i∈range (n-m),f (m+i) := by simpa using sum_le_sum (s:=range (n-m)) term
    _ ≤ sineSum n t := shifted_sum_le (f:=f) (fun i => sq_nonneg _) hm

private theorem sine_difference (x y : ℝ) :
    Real.sin (y-x)^2 ≤ 2*(Real.sin x^2+Real.sin y^2) := by
  have tri : |Real.sin (y-x)| ≤ |Real.sin y| + |Real.sin x| := by
    rw [Real.sin_sub,sub_eq_add_neg]
    calc
      _ ≤ abs (Real.sin y*Real.cos x) + abs (-(Real.cos y*Real.sin x)) := abs_add_le _ _
      _ = |Real.sin y| * |Real.cos x| + |Real.cos y| * |Real.sin x| := by rw [abs_mul,abs_neg,abs_mul]
      _ ≤ |Real.sin y| * 1+1* |Real.sin x| := by gcongr <;> apply Real.abs_cos_le_one
      _ = _ := by ring
  have sq := pow_le_pow_left₀ (abs_nonneg _) tri 2
  rw [sq_abs] at sq
  nlinarith only [sq,sq_nonneg (|Real.sin x| - |Real.sin y|),sq_abs (Real.sin x),sq_abs (Real.sin y)]

private theorem sine_middle {x : ℝ} (hx : 1/2≤x) (hr : 1/2≤π-x) : 1/4≤ Real.sin x := by
  by_cases small : x≤π/2
  · linarith [half_chord (by linarith : 0≤x) small]
  · have hc := half_chord (by linarith : 0≤π-x) (show π-x≤π/2 by linarith)
    rw [Real.sin_pi_sub] at hc
    linarith

/-- A fixed shift of the indices detects a positive fraction of n at larger angles. -/
theorem far {n : ℕ} {t : ℝ} (hn : 6≤n) (ht : 0≤t) (hpi : t≤π) (h : π≤n*t) :
    (n:ℝ)/128 ≤ sineSum n t := by
  have tp : 0<t := by
    apply lt_of_le_of_ne ht
    rintro rfl
    linarith [pi_pos]
  let k := ⌈1/t⌉₊
  have below : 1/t ≤ (k:ℝ) := Nat.le_ceil _
  have above : (k:ℝ)<1/t+1 := Nat.ceil_lt_add_one (by positivity)
  have hkt : 1 ≤ (k:ℝ)*t := (div_le_iff₀ tp).mp below
  have hku : (k:ℝ)*t≤1+t := by
    have hh := mul_lt_mul_of_pos_right above tp
    rw [add_mul,div_mul_cancel₀ _ tp.ne',one_mul] at hh
    exact hh.le
  have nr : (6:ℝ)≤n := by exact_mod_cast hn
  have inrange : 1/t ≤ (n:ℝ)/3 := (div_le_iff₀ tp).mpr (by linarith [pi_gt_three])
  have half : 2*k ≤ n := by
    exact_mod_cast (show 2*(k:ℝ) ≤ n by linarith)
  have mid : 1/4≤ Real.sin ((k:ℝ)*t/2) :=
    sine_middle (by linarith) (by linarith [pi_gt_three])
  let f (i : ℕ) : ℝ := Real.sin (((i:ℝ)+1)*t/2)^2
  have per (i : ℕ) : (1/32:ℝ)≤f i+f (k+i) := by
    have diff := sine_difference (((i:ℝ)+1)*t/2) (((k:ℝ)+i+1)*t/2)
    rw [show ((k:ℝ)+i+1)*t/2-((i:ℝ)+1)*t/2=k*t/2 by ring] at diff
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) mid 2
    dsimp [f]; push_cast
    nlinarith only [diff,sq]
  have total := sum_le_sum (s:=range (n-k)) (fun i _ => per i)
  simp only [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at total
  have initial := sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono (Nat.sub_le n k))
    (fun i _ _ => sq_nonneg _)
  have shifted := shifted_sum_le (f:=f) (fun i => sq_nonneg _) (show k≤n by omega)
  have hn2 : n ≤ 2*(n-k) := by omega
  have r : (n:ℝ) ≤ 2*((n-k:ℕ):ℝ) := by exact_mod_cast hn2
  change _ ≤ ∑i∈range n,f i
  linarith only [total,initial,shifted,r]

/-- Uniform tail estimate, with both the crossover angle and the constant explicit. -/
theorem sine_sum_lower {n : ℕ} (hn : 6 ≤ n) {t : ℝ} (h : |t| ≤ π) :
    min ((n:ℝ)^3*t^2) (n:ℝ) / 128 ≤ sineSum n t := by
  have symm : sineSum n |t| = sineSum n t := by
    by_cases sign : 0 ≤ t
    · rw [abs_of_nonneg sign]
    · rw [abs_of_neg (lt_of_not_ge sign)]
      unfold sineSum
      apply sum_congr rfl
      intro i _
      rw [mul_neg,neg_div,Real.sin_neg,neg_sq]
  rw [←symm]
  by_cases small : (n:ℝ)* |t|≤π
  · have est := near (abs_nonneg t) small
    rw [sq_abs] at est
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans est
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans
      (far hn (abs_nonneg t) h (le_of_not_ge small))

end OMA.A164934Tail

end A164934Part3

section A164934Part4

namespace OMA.A164934.Fourier

open Complex Real Finset

private theorem pair_norms (x y z : ℂ) :
    Complex.normSq (1+x+y+z) + Complex.normSq (1-x) + Complex.normSq (1-y) +
      Complex.normSq (1-z) + Complex.normSq (x-y) + Complex.normSq (x-z) +
      Complex.normSq (y-z) = 4*(1+Complex.normSq x+Complex.normSq y+Complex.normSq z) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  ring

private theorem chord_squared (s : ℝ) :
    Complex.normSq (1-phase s) = 4*Real.sin (s/2)^2 := by
  rw [← Complex.sq_norm,norm_sub_rev]
  have chord : ‖phase s-1‖ = ‖2*Real.sin (s/2)‖ := by
    simpa only [phase,mul_comm (s:ℂ) Complex.I] using Complex.norm_exp_I_mul_ofReal_sub_one s
  rw [chord,Real.norm_eq_abs,sq_abs]
  ring

/-- Discard four nonnegative squared distances from the variance identity
for four points on the complex unit circle. -/
theorem phi_damping (s t : ℝ) :
    ‖phi s t‖ ≤ Real.exp (-(Real.sin (s/2)^2+Real.sin (t/2)^2)/8) := by
  let z := phase (-(s+t))
  have unit (u : ℝ) : Complex.normSq (phase u) = 1 := by
    rw [← Complex.sq_norm,norm_phase]; norm_num
  have eq := pair_norms (phase s) (phase t) z
  have zu : Complex.normSq z = 1 := unit _
  rw [unit s,unit t,zu,chord_squared s,chord_squared t] at eq
  have reduced : Complex.normSq (1+phase s+phase t+z) ≤ 16-4*(Real.sin (s/2)^2+Real.sin (t/2)^2) := by
    linarith only [eq,Complex.normSq_nonneg (1-z),Complex.normSq_nonneg (phase s-phase t),
      Complex.normSq_nonneg (phase s-z),Complex.normSq_nonneg (phase t-z)]
  have norm_phi : ‖phi s t‖ = ‖1+phase s+phase t+z‖/4 := by simp [phi,z]
  let w := Real.sin (s/2)^2+Real.sin (t/2)^2
  have sq : ‖phi s t‖^2 ≤ 1-w/4 := by
    rw [norm_phi,div_pow,Complex.sq_norm]
    change _ ≤ 1-(Real.sin (s/2)^2+Real.sin (t/2)^2)/4
    linarith only [reduced]
  have exp_power : Real.exp (-w/8)^2=Real.exp (-w/4) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have esq : ‖phi s t‖^2 ≤ Real.exp (-w/8)^2 := by
    rw [exp_power]
    linarith only [sq,Real.add_one_le_exp (-w/4)]
  exact le_of_sq_le_sq esq (Real.exp_pos _).le

end OMA.A164934.Fourier

end A164934Part4

section A164934Part5

namespace OMA.A164934.Fourier

open Finset OMA.A164934Tail

/-- Uniform damping on the two-dimensional Fourier square. -/
theorem product_damping {n : ℕ} (hn : 6≤n) {s t : ℝ} (hs : |s|≤Real.pi) (ht : |t|≤Real.pi) :
    ‖∏ i∈range n,phi (((i:ℝ)+1)*s) (((i:ℝ)+1)*t)‖ ≤
      Real.exp (-(min ((n:ℝ)^3*s^2) n + min ((n:ℝ)^3*t^2) n)/1024) := by
  rw [norm_prod]
  have product := prod_le_prod (s:=range n)
    (fun i _ => norm_nonneg (phi (((i:ℝ)+1)*s) (((i:ℝ)+1)*t)))
    (fun i _ => phi_damping (((i:ℝ)+1)*s) (((i:ℝ)+1)*t))
  rw [← Real.exp_sum] at product
  apply product.trans
  apply Real.exp_le_exp.mpr
  simp only [neg_div,Finset.sum_neg_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  change -((sineSum n s + sineSum n t)/8) ≤ _
  linarith only [sine_sum_lower hn hs,sine_sum_lower hn ht]

private theorem scale_square (n : ℕ) (x : ℝ) :
    (n:ℝ)^3*x^2 = (n:ℝ)*((n:ℝ)*|x|)^2 := by rw [mul_pow,sq_abs]; ring

/-- Gaussian majorant on the shrinking central square. -/
theorem product_damping_near {n : ℕ} (hn : 6≤n) {s t : ℝ} (hs : |s|≤Real.pi)
    (ht : |t|≤Real.pi) (xs : (n:ℝ)*|s|≤1) (xt : (n:ℝ)*|t|≤1) :
    ‖∏ i∈range n,phi (((i:ℝ)+1)*s) (((i:ℝ)+1)*t)‖ ≤ Real.exp (-((n:ℝ)^3*(s^2+t^2))/1024) := by
  have bound (x : ℝ) (hx : (n:ℝ)*|x|≤1) : (n:ℝ)^3*x^2 ≤ n := by
    rw [scale_square]
    have h2 := pow_le_pow_left₀ (by positivity) hx 2
    simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)
  have main := product_damping hn hs ht
  rwa [min_eq_left (bound s xs),min_eq_left (bound t xt),←mul_add] at main

/-- Exponential majorant on the rest of the Fourier square. -/
theorem product_damping_far {n : ℕ} (hn : 6≤n) {s t : ℝ} (hs : |s|≤Real.pi)
    (ht : |t|≤Real.pi) (outside : 1≤(n:ℝ)*|s| ∨ 1≤(n:ℝ)*|t|) :
    ‖∏ i∈range n,phi (((i:ℝ)+1)*s) (((i:ℝ)+1)*t)‖ ≤ Real.exp (-(n:ℝ)/1024) := by
  have bound (x : ℝ) (hx : 1≤(n:ℝ)*|x|) : (n:ℝ) ≤ (n:ℝ)^3*x^2 := by
    rw [scale_square]
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hx 2
    simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)
  apply (product_damping hn hs ht).trans
  apply Real.exp_le_exp.mpr
  have positive (x : ℝ) : 0 ≤ min ((n:ℝ)^3*x^2) (n:ℝ) := le_min (by positivity) (by positivity)
  rcases outside with xs|xt
  · rw [min_eq_right (bound s xs)]; linarith only [positive t]
  · rw [min_eq_right (bound t xt)]; linarith only [positive s]

end OMA.A164934.Fourier

end A164934Part5

section A164934Part6

open scoped BigOperators Real
open Finset Complex MeasureTheory OMA.A164934.Count

namespace OMA.A164934.Fourier

/-- Orthogonality of integral characters on a complete period. -/
theorem integral_phase_int (m : ℤ) :
    (∫ t in -Real.pi..Real.pi, phase ((m : ℝ) * t)) =
      if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase, Complex.real_smul]
    ring
  rw [if_neg hm]
  have ex (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (((m : ℂ) * I) * t) := by
    unfold phase
    push_cast
    ring_nf
  simp_rw [ex]
  rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm) I_ne_zero)]
  have eq : Complex.exp (((m : ℂ) * I) * Real.pi) =
      Complex.exp (((m : ℂ) * I) * (-Real.pi : ℝ)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨m, ?_⟩
    push_cast
    ring
  rw [eq, sub_self, zero_div]

private def mass (j : ℕ) (c : Fin 4) (d : Fin 3) : ℕ := if c = d.succ then j else 0

private def freq {n : ℕ} (w : Word n) (d : Fin 3) : ℤ := (total w d : ℤ) - total w 2

private noncomputable def tone (j : ℕ) (c : Fin 4) (s t : ℝ) : ℝ :=
  ((mass j c 0 : ℝ) - mass j c 2) * s + ((mass j c 1 : ℝ) - mass j c 2) * t

private lemma phi_eq_tones (j : ℕ) (s t : ℝ) :
    phi (j*s) (j*t) = (∑ c : Fin 4, phase (tone j c s t)) / 4 := by
  simp [phi, Fin.sum_univ_succ, tone, mass, phase]
  ring_nf

private lemma phase_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  simp [phase, ← Complex.exp_sum, ← Finset.sum_mul]

private lemma sum_tone {n : ℕ} (w : Word n) (s t : ℝ) :
    (∑ i : Fin n, tone (i.val+1) (w i) s t) =
      (freq w 0 : ℝ)*s + (freq w 1 : ℝ)*t := by
  have ht (c : Fin 3) : (∑ i : Fin n, (mass (i.val+1) (w i) c : ℝ)) = total w c := by
    simp only [total, mass, Nat.cast_sum]
  simp only [tone, sum_add_distrib, ← sum_mul, sum_sub_distrib, ht, freq, Int.cast_sub,
    Int.cast_natCast]

private lemma phase_add' (u v : ℝ) : phase (u+v) = phase u * phase v := by
  simp [phase, add_mul, Complex.exp_add]

/-- The two integer frequencies are the first and second colour totals relative to the third. -/
private lemma product_expansion (n : ℕ) (s t : ℝ) :
    (∏ i ∈ range n, phi (((i : ℝ)+1)*s) (((i : ℝ)+1)*t)) =
      (∑ w : Word n, phase ((freq w 0 : ℝ)*s) * phase ((freq w 1 : ℝ)*t)) / (4:ℂ)^n := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp_rw [show ∀ i : Fin n, (i.val:ℝ)+1 = ((i.val+1:ℕ):ℝ) by simp, phi_eq_tones]
  rw [prod_div_distrib, Finset.prod_univ_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.piFinset_univ]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [← phase_sum, sum_tone, phase_add']

private lemma balanced_iff {n : ℕ} (w : Word n) :
    (∀ c d : Fin 3, total w c = total w d) ↔ freq w 0 = 0 ∧ freq w 1 = 0 := by
  simp only [freq, sub_eq_zero, Nat.cast_inj]
  refine ⟨fun h => ⟨h 0 2, h 1 2⟩, ?_⟩
  rintro ⟨h₀, h₁⟩ c d
  have h (i : Fin 3) : total w i = total w 2 := by
    fin_cases i <;> first | exact h₀ | exact h₁ | rfl
  exact (h c).trans (h d).symm

/-- Each balanced word contributes the area of the integration square. -/
theorem integral_product_phi (n : ℕ) :
    (∫ s in -Real.pi..Real.pi, ∫ t in -Real.pi..Real.pi,
      ∏ i ∈ range n, phi (((i:ℝ)+1)*s) (((i:ℝ)+1)*t)) =
      (2*(Real.pi:ℂ))^2 * ((1 + 6 * OMA.S_oeis_a164934.a n : ℕ):ℂ) / (4:ℂ)^n := by
  classical
  simp_rw [product_expansion, intervalIntegral.integral_div]
  congr 1
  have hy (s : ℝ) : (∫ t in -Real.pi..Real.pi,
      ∑ w : Word n, phase ((freq w 0 : ℝ)*s) * phase ((freq w 1 : ℝ)*t)) =
      ∑ w : Word n, phase ((freq w 0 : ℝ)*s) *
        (if freq w 1 = 0 then 2*(Real.pi:ℂ) else 0) := by
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_phase_int]
    · intro w _
      apply Continuous.intervalIntegrable
      unfold phase
      fun_prop
  simp_rw [hy]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_mul_const, integral_phase_int]
    rw [← card_good]
    calc
      _ = ∑ w : Word n, if (∀ c d : Fin 3, total w c = total w d) then
          (2*(Real.pi:ℂ))^2 else 0 := by
        apply sum_congr rfl
        intro w _
        by_cases hx : freq w 0 = 0 <;> by_cases hy : freq w 1 = 0 <;>
          simp [balanced_iff, hx, hy, pow_two]
      _ = _ := by rw [← sum_filter]; simp [mul_comm]
  · intro w _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

end OMA.A164934.Fourier

end A164934Part6

section A164934Part7

namespace OMA.A164934

open MeasureTheory Real

/-- Gaussian normalization for the two independent colour-sum differences. -/
theorem gaussian_integral :
    (∫ x : ℝ, ∫ y : ℝ, exp (-(x^2 + x*y + y^2)/12)) = 24*π / √3 := by
  have inner (x : ℝ) :
      (∫ y : ℝ, exp (-(x^2 + x*y + y^2)/12)) =
        exp (-(1/16 : ℝ)*x^2) * √(π / (1/12 : ℝ)) := by
    have complete (y : ℝ) : -(x^2 + x*y + y^2)/12 =
        -(1/16 : ℝ)*x^2 + -(1/12 : ℝ)*(y+x/2)^2 := by ring
    simp only [complete, exp_add, integral_const_mul]
    rw [integral_add_right_eq_self (μ := volume) (fun z : ℝ => exp (-(1/12 : ℝ)*z^2)) (x/2),
      integral_gaussian]
  simp_rw [inner]
  rw [integral_mul_const, integral_gaussian, ← sqrt_mul (by positivity)]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

end OMA.A164934

end A164934Part7

section A164934Part8

namespace OMA.A164934.Fourier
open Filter MeasureTheory Set Finset
open scoped Topology

noncomputable def stretch (n : ℕ) : ℝ := n * Real.sqrt n

noncomputable def freqBox (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r

noncomputable def scaledProduct (n : ℕ) (z : ℝ × ℝ) : ℂ :=
  ∏ i ∈ range n, phi (((i:ℝ)+1)*(z.1/stretch n)) (((i:ℝ)+1)*(z.2/stretch n))

private def majorConst : ℝ := 1024^2 + 289 * (1024:ℝ)^6 * 720

private theorem stretch_sq (n : ℕ) : stretch n ^ 2 = (n:ℝ)^3 := by
  rw [stretch,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

private theorem gaussian_holder (x y : ℝ) :
    (1+x^2)*(1+y^2) ≤ majorConst * Real.exp ((x^2+y^2)/1024) := by
  have one (z : ℝ) : 1+z^2 ≤ 1024 * Real.exp (z^2/1024) := by
    linarith [Real.add_one_le_exp (z^2/1024)]
  calc
    _ ≤ (1024 * Real.exp (x^2/1024)) * (1024 * Real.exp (y^2/1024)) :=
      mul_le_mul (one _) (one _) (by positivity) (by positivity)
    _ = 1024^2 * Real.exp ((x^2+y^2)/1024) := by rw [add_div,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [majorConst]) (Real.exp_pos _).le

private theorem far_holder (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
    (hx : |x| ≤ Real.pi*stretch n) (hy : |y| ≤ Real.pi*stretch n) :
    (1+x^2)*(1+y^2) ≤ majorConst * Real.exp ((n:ℝ)/1024) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hn1
  have st : 0 ≤ stretch n := by unfold stretch; positivity
  have coordinate (z : ℝ) (hz : |z| ≤ Real.pi*stretch n) :
      1+z^2 ≤ 17*(n:ℝ)^3 := by
    have h := pow_le_pow_left₀ (abs_nonneg z)
      (hz.trans (mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) st)) 2
    rw [sq_abs,mul_pow,stretch_sq] at h
    linarith
  have tay := Real.pow_div_factorial_le_exp ((n:ℝ)/1024) (by positivity) 6
  have sixth : (n:ℝ)^6 ≤ (1024:ℝ)^6 * 720 * Real.exp ((n:ℝ)/1024) := by
    norm_num [div_pow] at tay ⊢
    linarith only [tay]
  calc
    _ ≤ (17*(n:ℝ)^3)*(17*(n:ℝ)^3) :=
      mul_le_mul (coordinate _ hx) (coordinate _ hy) (by positivity) (by positivity)
    _ = 289*(n:ℝ)^6 := by ring
    _ ≤ 289*((1024:ℝ)^6 * 720 * Real.exp ((n:ℝ)/1024)) := by gcongr
    _ ≤ _ := by unfold majorConst; nlinarith only [Real.exp_pos ((n:ℝ)/1024)]

private theorem damped_bound {w : ℂ} {A x y : ℝ} (hw : ‖w‖ ≤ Real.exp (-A))
    (hd : (1+x^2)*(1+y^2) ≤ majorConst * Real.exp A) :
    ‖w‖ ≤ majorConst / ((1+x^2)*(1+y^2)) := by
  apply hw.trans
  rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  exact hd

private theorem box_damping {n : ℕ} (hn : 6 ≤ n) (z : ℝ × ℝ)
    (hz : z ∈ freqBox (Real.pi*stretch n)) :
    ‖scaledProduct n z‖ ≤ majorConst / ((1+z.1^2)*(1+z.2^2)) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have st : 0 < stretch n := mul_pos hn0 (Real.sqrt_pos.mpr hn0)
  have hx : |z.1| ≤ Real.pi*stretch n := abs_le.mpr hz.1
  have hy : |z.2| ≤ Real.pi*stretch n := abs_le.mpr hz.2
  have bounded (x : ℝ) (h : |x| ≤ Real.pi*stretch n) : |x/stretch n| ≤ Real.pi := by
    rwa [abs_div,abs_of_pos st,div_le_iff₀ st]
  by_cases hc : (n:ℝ)*|z.1/stretch n|≤1 ∧ (n:ℝ)*|z.2/stretch n|≤1
  · have h := product_damping_near hn (bounded _ hx) (bounded _ hy) hc.1 hc.2
    have scl : (n:ℝ)^3*((z.1/stretch n)^2+(z.2/stretch n)^2) = z.1^2+z.2^2 := by
      rw [div_pow,div_pow,←add_div,←stretch_sq]
      field_simp
    rw [scl,neg_div] at h
    exact damped_bound h (gaussian_holder _ _)
  · have hout : 1 ≤ (n:ℝ)*|z.1/stretch n| ∨ 1 ≤ (n:ℝ)*|z.2/stretch n| := by
      by_contra! h
      exact hc ⟨h.1.le,h.2.le⟩
    have h := product_damping_far hn (bounded _ hx) (bounded _ hy) hout
    rw [neg_div] at h
    exact damped_bound h (far_holder n (by omega) _ _ hx hy)

private theorem eventually_in_box (z : ℝ × ℝ) :
    ∀ᶠ n : ℕ in atTop, z ∈ freqBox (Real.pi*stretch n) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max |z.1| |z.2|)
  filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left 1 k).trans hn
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (le_max_right 1 k).trans hn
  have hr : 1 ≤ Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt h1
  have hstretch : (n:ℝ) ≤ stretch n := by
    simpa [stretch] using (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) n))
  have hπ : stretch n ≤ Real.pi*stretch n := by
    have hh : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    simpa using mul_le_mul_of_nonneg_right hh (hstretch.trans' (Nat.cast_nonneg n))
  have b := hk.trans (hnk.trans (hstretch.trans hπ))
  exact ⟨abs_le.mp ((le_max_left _ _).trans b), abs_le.mp ((le_max_right _ _).trans b)⟩

/-- Dominated convergence on the expanding, rescaled Fourier square. -/
theorem scaled_integral_limit
    (pointwise : ∀ x y : ℝ, Tendsto (fun n : ℕ =>
      ∏ j ∈ range n, phi ((((j:ℝ)+1)/((n:ℝ)*Real.sqrt n))*x)
        ((((j:ℝ)+1)/((n:ℝ)*Real.sqrt n))*y)) atTop
      (𝓝 (Complex.exp (-(((x^2+x*y+y^2)/12:ℝ):ℂ))))) :
    Tendsto (fun n : ℕ => ∫ z in freqBox (Real.pi*stretch n), scaledProduct n z) atTop
      (𝓝 (∫ z : ℝ × ℝ, Complex.exp (-(((z.1^2+z.1*z.2+z.2^2)/12:ℝ):ℂ)))) := by
  have measurable_box (r : ℝ) : MeasurableSet (freqBox r) := measurableSet_Icc.prod measurableSet_Icc
  have cont (n : ℕ) : Continuous (scaledProduct n) := by
    unfold scaledProduct phi phase
    fun_prop
  have integrable_bound :
      Integrable (fun z : ℝ × ℝ => majorConst / ((1+z.1^2)*(1+z.2^2))) := by
    have g := (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul majorConst
    have eq (z : ℝ × ℝ) : majorConst / ((1+z.1^2)*(1+z.2^2)) =
        majorConst * ((1+z.1^2)⁻¹ * (1+z.2^2)⁻¹) := by
      rw [div_eq_mul_inv, mul_inv_rev, mul_comm (1+z.2^2)⁻¹ (1+z.1^2)⁻¹]
    rw [Measure.volume_eq_prod]
    simpa only [eq] using g
  simp_rw [← integral_indicator (measurable_box _)]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ × ℝ => majorConst / ((1+z.1^2)*(1+z.2^2)))
  · exact .of_forall fun n => (cont n).aestronglyMeasurable.indicator (measurable_box _)
  · filter_upwards [eventually_ge_atTop 6] with n hn
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ freqBox (Real.pi*stretch n)
      · simpa only [indicator_of_mem hz] using box_damping hn z hz
      · rw [indicator_of_notMem hz,norm_zero]
        unfold majorConst
        positivity
  · exact integrable_bound
  · exact ae_of_all _ fun z => by
      apply (pointwise z.1 z.2).congr'
      filter_upwards [eventually_in_box z] with n hz
      rw [indicator_of_mem hz]
      unfold scaledProduct stretch
      apply prod_congr rfl
      intro j _
      congr 1 <;> ring

end OMA.A164934.Fourier

end A164934Part8

section A164934Part9

namespace OMA.A164934.Fourier

open Filter MeasureTheory Finset Real Asymptotics
open scoped Topology Interval

private theorem gaussian_mass :
    (∫ z : ℝ × ℝ, Complex.exp (-(((z.1^2+z.1*z.2+z.2^2)/12:ℝ):ℂ))) =
      ((24*π / √3 : ℝ) : ℂ) := by
  let g (z : ℝ × ℝ) := Real.exp (-(z.1^2+z.1*z.2+z.2^2)/12)
  have hg : Integrable g := by
    have s := integrable_exp_neg_mul_sq (by norm_num : 0 < (1/24 : ℝ))
    apply (s.mul_prod s).mono'
    · exact (by unfold g; fun_prop : Continuous g).aestronglyMeasurable
    · exact ae_of_all _ fun z => by
        simp only [g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add,
          Real.exp_le_exp]
        nlinarith [sq_nonneg (z.1+z.2)]
  have eq (z : ℝ × ℝ) : Complex.exp (-(((z.1^2+z.1*z.2+z.2^2)/12:ℝ):ℂ)) = (g z : ℂ) := by
    simp [g, Complex.ofReal_exp]
    congr 1
    ring
  simp_rw [eq]
  trans ((∫ z, g z : ℝ) : ℂ)
  · exact _root_.integral_ofReal (𝕜 := ℂ) (f := g) (μ := volume)
  rw [Measure.volume_eq_prod, integral_prod g hg]
  exact congrArg Complex.ofReal OMA.A164934.gaussian_integral

private theorem dilate_square (f : ℝ → ℝ → ℂ) (L : ℝ) (hL : 0 < L) :
    (∫ x in -(π*L)..π*L, ∫ y in -(π*L)..π*L, f (x/L) (y/L)) =
    ((L:ℂ)^2) * (∫ x in -π..π, ∫ y in -π..π, f x y) := by
  have e1 : -(π*L)/L = -π := by field_simp
  have e2 : π*L/L = π := by field_simp
  have inner (x : ℝ) : (∫ y in -(π*L)..π*L, f (x/L) (y/L)) =
      L • ∫ y in -π..π, f (x/L) y := by
    simpa only [e1,e2] using intervalIntegral.integral_comp_div (f (x/L))
      (a := -(π*L)) (b := π*L) hL.ne'
  simp_rw [inner]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_div
    (fun x : ℝ => ∫ y in -π..π, f x y) hL.ne', e1,e2]
  simp [Complex.real_smul, pow_two, mul_assoc]

private theorem box_mass {n : ℕ} (hn : 0 < n) :
    (∫ z in freqBox (π*stretch n), scaledProduct n z) =
      (n:ℂ)^3 * (∫ s in -π..π, ∫ t in -π..π,
        ∏ i ∈ range n, phi (((i:ℝ)+1)*s) (((i:ℝ)+1)*t)) := by
  have hL : 0 < stretch n := by unfold stretch; positivity
  have hb : -(π*stretch n) ≤ π*stretch n := by nlinarith [Real.pi_pos, mul_pos Real.pi_pos hL]
  have cont : Continuous (scaledProduct n) := by unfold scaledProduct phi phase; fun_prop
  have hi : IntegrableOn (scaledProduct n) (freqBox (π*stretch n)) :=
    cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsq : ((stretch n : ℝ) : ℂ)^2 = (n:ℂ)^3 := by
    have hreal : stretch n^2 = (n:ℝ)^3 := by
      rw [stretch, mul_pow, sq_sqrt (Nat.cast_nonneg n)]
      ring
    exact_mod_cast hreal
  rw [freqBox, Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
  exact (dilate_square (fun s t => ∏ i ∈ range n, phi (((i:ℝ)+1)*s)
      (((i:ℝ)+1)*t)) (stretch n) hL).trans (by rw [hsq])

/-- Convert the rescaled Fourier mass into Kotesovec's normalization. -/
theorem equivalent_of_integral_limit
    (inversion : ∀ n : ℕ, (∫ s in -π..π, ∫ t in -π..π,
      ∏ i ∈ range n, phi (((i:ℝ)+1)*s) (((i:ℝ)+1)*t)) =
      (2*(π:ℂ))^2 * ((1 + 6 * OMA.S_oeis_a164934.a n : ℕ):ℂ) / (4:ℂ)^n)
    (hlim : Tendsto (fun n : ℕ => ∫ z in freqBox (π*stretch n), scaledProduct n z)
      atTop (𝓝 (∫ z : ℝ × ℝ, Complex.exp (-(((z.1^2+z.1*z.2+z.2^2)/12:ℝ):ℂ))))) :
    (fun n : ℕ => (OMA.S_oeis_a164934.a n : ℝ)) ~[atTop]
      (fun n : ℕ => (4:ℝ)^n / (π*√3*(n:ℝ)^3)) := by
  rw [gaussian_mass] at hlim
  let mass (n : ℕ) : ℝ := (n:ℝ)^3 * ((2*π)^2 * (1+6*(OMA.S_oeis_a164934.a n:ℝ)) / 4^n)
  have hm : Tendsto mass atTop (𝓝 (24*π/√3)) := by
    have h := (Complex.continuous_re.tendsto _).comp hlim
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (∫ z in freqBox (π*stretch n), scaledProduct n z).re = mass n
    rw [box_mass hn, inversion n]
    have cast : (n:ℂ)^3 * ((2*(π:ℂ))^2 * ((1+6*OMA.S_oeis_a164934.a n:ℕ):ℂ) / 4^n)
        = (mass n : ℂ) := by unfold mass; push_cast; rfl
    rw [cast,Complex.ofReal_re]
  have tiny := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 4)
  have h := ((hm.div_const ((2*π)^2)).sub tiny).mul_const (π*√3/6)
  have hc : ((24*π/√3)/(2*π)^2-0)*(π*√3/6) = 1 := by
    have hpi := Real.pi_ne_zero
    have hs : √(3:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hc] at h
  apply isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (mass n / (2*π)^2 - (n:ℝ)^3/4^n)*(π*√3/6) =
    (OMA.S_oeis_a164934.a n:ℝ) / (4^n/(π*√3*(n:ℝ)^3))
  unfold mass
  have hpi := Real.pi_ne_zero
  have hs : √(3:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end OMA.A164934.Fourier

end A164934Part9

theorem OMA.solution : type_of% @OMA.S_oeis_a164934.main := by
  exact OMA.A164934.Fourier.equivalent_of_integral_limit
    OMA.A164934.Fourier.integral_product_phi
    (OMA.A164934.Fourier.scaled_integral_limit OMA.A164934.Fourier.pointwise_gaussian)

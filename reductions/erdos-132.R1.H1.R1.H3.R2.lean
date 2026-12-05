import OMAReductions.R_erdos_132_R1_H1_R1

/-!
For odd roots of unity, any collision among distances from a new point puts it
on a reflection axis. On that axis a nonzero dilation preserving the finite
squared chord spectrum must have slope 1 or -1, and odd-order roots exclude
complementary chords. This settles the odd regular case and the second-point
claim whenever adding the first point completes an odd regular polygon.
For a configuration on a circle each vertex has at most two neighbors at a
given distance. This bounds each unordered multiplicity by the number of
vertices and proves the rare-distance conclusion for these configurations.
Adding the center leaves all multiplicities except that of the radius unchanged.
-/

namespace Erdos132Axis

private lemma chord (z : ℂ) (h : Complex.normSq z = 1) :
    Complex.normSq (1-z) = 2-2*z.re := by
  simp [Complex.normSq_sub, h]
  ring

lemma axial_distance (t : ℝ) (z : ℂ) (h : Complex.normSq z = 1) :
    Complex.normSq ((t:ℂ)-z) = (1-t)^2 + t*Complex.normSq (1-z) := by
  rw [chord z h, Complex.normSq_sub, h]
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

private lemma norm_one {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z^n = 1) : Complex.normSq z = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hz (by rintro rfl; norm_num at hn)]
  norm_num

lemma odd_chords_not_complementary {n : ℕ} (hn : Odd n) {z w : ℂ}
    (hz : z^n = 1) (hw : w^n = 1) : Complex.normSq (1-z) + Complex.normSq (1-w) ≠ 4 := by
  rw [chord z (norm_one hn hz), chord w (norm_one hn hw)]
  intro h
  have hre : z.re = -w.re := by linarith
  have hzi := norm_one hn hz
  have hwi := norm_one hn hw
  rw [Complex.normSq_apply, hre] at hzi
  rw [Complex.normSq_apply] at hwi
  have hi : (z.im-w.im)*(z.im+w.im) = 0 := by nlinarith only [hzi,hwi]
  rcases mul_eq_zero.mp hi with hi|hi
  · have he : z = - (starRingEnd ℂ w) := Complex.ext (by simpa using hre) (by simp; linarith)
    rw [he, hn.neg_pow, ← map_pow, hw, map_one] at hz
    norm_num at hz
  · have he : z = -w := Complex.ext (by simpa using hre) (by simp; linarith)
    rw [he, hn.neg_pow, hw] at hz
    norm_num at hz

lemma axial_slope {S : Finset ℝ} {a b t : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (ht : t ≠ 0) (closed : ∀ d ∈ S, (1-t)^2+t*d ∈ S) : t = 1 ∨ t = -1 := by
  let f (d : ℝ) := (1-t)^2+t*d
  have inj : Function.Injective f := fun x y h => mul_left_cancel₀ ht (add_left_cancel h)
  let g (d : S) : S := ⟨f d, closed d d.property⟩
  have onto := Finite.surjective_of_injective (f := g) (fun x y h => Subtype.ext (inj (congrArg Subtype.val h)))
  let m := S.min' ⟨a,ha⟩
  let M := S.max' ⟨a,ha⟩
  have hm : m ∈ S := S.min'_mem _
  have hM : M ∈ S := S.max'_mem _
  have gap : m < M := (S.min'_le a ha).trans_lt (hab.trans_le (S.le_max' b hb))
  obtain ⟨i,hi⟩ := onto ⟨m,hm⟩
  obtain ⟨j,hj⟩ := onto ⟨M,hM⟩
  have ei : f i = m := congrArg Subtype.val hi
  have ej : f j = M := congrArg Subtype.val hj
  have low (x) (hx : x ∈ S) : m ≤ x := S.min'_le x hx
  have high (x) (hx : x ∈ S) : x ≤ M := S.le_max' x hx
  rcases lt_or_gt_of_ne ht with neg | pos
  · have anti : Antitone f := fun x y h => add_le_add_right (mul_le_mul_of_nonpos_left h neg.le) _
    have h1 : f m = M := le_antisymm (high _ (closed _ hm)) (ej ▸ anti (low _ j.property))
    have h2 : f M = m := le_antisymm (ei ▸ anti (high _ i.property)) (low _ (closed _ hM))
    right
    have h : (t+1)*(M-m) = 0 := by dsimp [f] at h1 h2; linarith only [h1,h2]
    linarith [((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr gap.ne'))]
  · have mono : Monotone f := fun x y h => add_le_add_right (mul_le_mul_of_nonneg_left h pos.le) _
    have h1 : f m = m := le_antisymm ((mono (low _ i.property)).trans_eq ei) (low _ (closed _ hm))
    have h2 : f M = M := le_antisymm (high _ (closed _ hM)) (ej.symm.trans_le (mono (high _ j.property)))
    left
    have h : (t-1)*(M-m) = 0 := by dsimp [f] at h1 h2; linarith only [h1,h2]
    linarith [((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr gap.ne'))]

lemma odd_chord_ne_one {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z^n = 1) :
    Complex.normSq (1-z) ≠ 1 := by
  intro he
  have h := norm_one hn hz
  rw [chord z h] at he
  have hr : z.re = 1/2 := by linarith
  rw [Complex.normSq_apply, hr] at h
  have hq : z*z-z+1 = 0 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hr] <;> linarith
  have hc : z^3 = -1 := by linear_combination (z+1)*hq
  have e : (z^3)^n = (z^n)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hc, hn.neg_one_pow, hz, one_pow] at e
  norm_num at e

/-- An axial point other than the vertex fails at a chord class, hence at both reflected vertices. -/
theorem axial_new_class {n : ℕ} (hn : Odd n) {S : Finset ℝ} {a b t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (roots : ∀ d ∈ S, ∃ z : ℂ, z^n = 1 ∧ d = Complex.normSq (1-z))
    (ht : t ≠ 1) : ∃ d ∈ S, (1-t)^2+t*d ∉ S := by
  by_contra! closed
  have inS := closed a ha
  rcases roots a ha with ⟨z,hz,rfl⟩
  rcases roots _ inS with ⟨w,hw,he⟩
  by_cases ht0 : t = 0
  · subst t
    exact odd_chord_ne_one hn hw (by simpa using he.symm)
  · have hneg := (axial_slope ha hb hab ht0 closed).resolve_left ht
    rw [hneg] at he
    exact odd_chords_not_complementary hn hz hw (by linarith)

theorem axial_new_vertices {n : ℕ} (hn : Odd n) {S : Finset ℝ} {a b t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (roots : ∀ d ∈ S, ∃ z : ℂ, z^n = 1 ∧ z ≠ 1 ∧ d = Complex.normSq (1-z))
    (ht : t ≠ 1) {v : ℂ} (hv : v^n = 1) :
    ∃ p q : ℂ, p^n = 1 ∧ q^n = 1 ∧ p ≠ q ∧
      Complex.normSq ((t:ℂ)*v-p) ∉ S ∧ Complex.normSq ((t:ℂ)*v-q) ∉ S := by
  obtain ⟨d,hd,hnew⟩ := axial_new_class hn ha hb hab (fun d h => by
    obtain ⟨z,hz,_,he⟩ := roots d h; exact ⟨z,hz,he⟩) ht
  obtain ⟨z,hz,hz1,rfl⟩ := roots d hd
  have hz' : (starRingEnd ℂ z)^n = 1 := by rw [← map_pow, hz, map_one]
  have ne : z ≠ starRingEnd ℂ z := by
    intro he
    have hh := Complex.mul_conj z
    rw [← he, norm_one hn hz, Complex.ofReal_one] at hh
    have hp : (z-1)*(z+1) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp hp with h|h
    · exact hz1 (sub_eq_zero.mp h)
    · have he' : z = -1 := eq_neg_of_add_eq_zero_left h
      rw [he', hn.neg_one_pow] at hz
      norm_num at hz
  have vn : v ≠ 0 := fun h => by rw [h, zero_pow (by rintro rfl; norm_num at hn : n ≠ 0)] at hv; exact zero_ne_one hv
  have rot (w : ℂ) : Complex.normSq ((t:ℂ)*v-w*v) = Complex.normSq ((t:ℂ)-w) := by
    rw [← sub_mul, Complex.normSq_mul, norm_one hn hv, mul_one]
  refine ⟨z*v, (starRingEnd ℂ z)*v, by rw [mul_pow,hz,hv,one_mul],
    by rw [mul_pow,hz',hv,one_mul], fun h => ne (mul_right_cancel₀ vn h), ?_, ?_⟩
  · simpa only [rot, axial_distance t z (norm_one hn hz)] using hnew
  · rw [rot, axial_distance t _ (norm_one hn hz'), chord _ (norm_one hn hz'), Complex.conj_re]
    rwa [chord _ (norm_one hn hz)] at hnew

lemma equal_dist_on_axis {n : ℕ} (hn : Odd n) {x u v : ℂ} (hu : u^n = 1) (hv : v^n = 1)
    (hne : u ≠ v) (he : Complex.normSq (x-u) = Complex.normSq (x-v)) :
    ∃ a : ℂ, a^n = 1 ∧ ∃ t : ℝ, x = (t:ℂ)*a := by
  have unit (z : ℂ) (hz : z^n = 1) : z*(starRingEnd ℂ z) = 1 := by
    rw [Complex.mul_conj, norm_one hn hz, Complex.ofReal_one]
  rw [Complex.normSq_sub, Complex.normSq_sub, norm_one hn hu, norm_one hn hv] at he
  have hre : (x*(starRingEnd ℂ u)).re = (x*(starRingEnd ℂ v)).re := by linarith
  have heq := congrArg (fun s : ℝ => ((2*s:ℝ):ℂ)) hre
  change ((2*(x*(starRingEnd ℂ u)).re:ℝ):ℂ) = ((2*(x*(starRingEnd ℂ v)).re:ℝ):ℂ) at heq
  rw [← Complex.add_conj, ← Complex.add_conj] at heq
  simp only [map_mul, starRingEnd_self_apply] at heq
  have hp : (v-u)*(x-u*v*(starRingEnd ℂ x)) = 0 := by
    linear_combination u*v*heq - x*v*unit u hu + x*u*unit v hv
  have hx := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨k,hk⟩ := hn
  let a := (u*v)^(k+1)
  have han : a^n = 1 := by dsimp [a]; rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow, hu, hv, one_mul, one_pow]
  have ha2 : a*a = u*v := by
    dsimp [a]; rw [← pow_add, show k+1+(k+1) = n+1 by omega, pow_succ, mul_pow, hu, hv, one_mul, one_mul]
  have hxa : x = a*a*(starRingEnd ℂ x) := by rw [ha2]; exact sub_eq_zero.mp hx
  have hreal : starRingEnd ℂ (x*(starRingEnd ℂ a)) = x*(starRingEnd ℂ a) := by
    simp only [map_mul, starRingEnd_self_apply]
    linear_combination -(starRingEnd ℂ a)*hxa - a*(starRingEnd ℂ x)*unit a han
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hreal
  refine ⟨a,han,t,?_⟩
  rw [← ht]
  linear_combination -x*unit a han

open scoped Classical in
/-- Odd polygon in complex unit-circle coordinates; the spectrum consists of squared chords. -/
theorem odd_polygon_new {n : ℕ} (hn : Odd n) (C : Finset ℂ)
    (hC : ∀ z : ℂ, z ∈ C ↔ z^n = 1) (x : ℂ) (hx : x ∉ C)
    (S : Finset ℝ) (roots : ∀ d ∈ S, ∃ z : ℂ, z^n = 1 ∧ z ≠ 1 ∧ d = Complex.normSq (1-z))
    (hS : 1 < S.card) (size : S.card+2 ≤ C.card) :
    2 ≤ (C.filter (fun v => Complex.normSq (x-v) ∉ S)).card := by
  classical
  let f (z : ℂ) := Complex.normSq (x-z)
  by_cases hi : (C : Set ℂ).InjOn f
  · have hle := Finset.card_le_card_of_injOn (s := C.filter (fun v => f v ∈ S)) (t := S) f
      (fun _ hv => (Finset.mem_filter.mp hv).2)
      (fun _ hu _ hv => hi (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1)
    have hsum := Finset.card_filter_add_card_filter_not (s := C) (fun v => f v ∈ S)
    change 2 ≤ (C.filter (fun v => f v ∉ S)).card
    omega
  · simp only [Set.InjOn, SetLike.mem_coe, not_forall] at hi
    obtain ⟨u,hu,v,hv,he,hne⟩ := hi
    obtain ⟨c,hc,t,ht⟩ := equal_dist_on_axis hn ((hC u).mp hu) ((hC v).mp hv) hne he
    have ht1 : t ≠ 1 := by rintro rfl; apply hx; simpa [ht] using (hC c).mpr hc
    obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hS
    have ex : ∃ a ∈ S, ∃ b ∈ S, a < b := by
      rcases lt_or_gt_of_ne hab with h|h
      · exact ⟨a,ha,b,hb,h⟩
      · exact ⟨b,hb,a,ha,h⟩
    obtain ⟨l,hl,r,hr,hlr⟩ := ex
    obtain ⟨p,q,hp,hq,hpq,hpn,hqn⟩ := axial_new_vertices hn hl hr hlr roots ht1 hc
    apply Finset.one_lt_card_iff.mpr
    rw [ht]
    exact ⟨p,q,Finset.mem_filter.mpr ⟨(hC p).mpr hp,hpn⟩,Finset.mem_filter.mpr ⟨(hC q).mpr hq,hqn⟩,hpq⟩

open scoped Classical in
/-- The odd regular polygon case, in the metric wording of H3. -/
theorem regular_polygon_metric {n : ℕ} (hn : Odd n) (C : Finset ℂ)
    (hC : ∀ z : ℂ, z ∈ C ↔ z^n = 1) (hc : 4 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card/2)
    (x : ℂ) (hx : x ∉ C) :
    2 ≤ (C.filter (fun z => dist x z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  classical
  let D := C.offDiag.image (fun p => dist p.1 p.2)
  let S := D.image (fun r => r^2)
  have ds (u v : ℂ) : (dist u v)^2 = Complex.normSq (u-v) := by
    rw [dist_eq_norm, Complex.normSq_eq_norm_sq]
  have mem (u v : ℂ) (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) : Complex.normSq (u-v) ∈ S := by
    apply Finset.mem_image.mpr
    exact ⟨_, Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,hne⟩,rfl⟩,ds u v⟩
  have h1 : (1:ℂ) ∈ C := (hC 1).mpr (one_pow _)
  have hs : 1 < S.card := by
    by_contra! hsmall
    obtain ⟨u,hu,hu1⟩ : ∃ u ∈ C, u ≠ (1:ℂ) := by
      by_contra! h
      have sub : C ⊆ {1} := fun z hz => Finset.mem_singleton.mpr (h z hz)
      have := Finset.card_le_card sub
      simp at this
      omega
    have sub : C ⊆ {1,u,starRingEnd ℂ u} := by
      intro z hz
      by_cases hz1 : z = 1
      · simp [hz1]
      have he := Finset.card_le_one.mp hsmall _ (mem 1 z h1 hz (Ne.symm hz1)) _ (mem 1 u h1 hu (Ne.symm hu1))
      have zu := norm_one hn ((hC z).mp hz)
      have uu := norm_one hn ((hC u).mp hu)
      rw [chord z zu, chord u uu] at he
      have hre : z.re = u.re := by linarith
      rw [Complex.normSq_apply,hre] at zu
      rw [Complex.normSq_apply] at uu
      have hip : (z.im-u.im)*(z.im+u.im) = 0 := by nlinarith only [zu,uu]
      rcases mul_eq_zero.mp hip with h|h
      · simp [Complex.ext hre (sub_eq_zero.mp h)]
      · have hconj : z = starRingEnd ℂ u := Complex.ext hre (by simp; linarith)
        simp [hconj]
    have hle := (Finset.card_le_card sub).trans Finset.card_le_three
    omega
  have roots (d : ℝ) (hd : d ∈ S) : ∃ z : ℂ, z^n = 1 ∧ z ≠ 1 ∧ d = Complex.normSq (1-z) := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp hp
    have hun := (hC u).mp hu
    have hvn := (hC v).mp hv
    have un : u ≠ 0 := by rintro rfl; rw [zero_pow (by rintro rfl; norm_num at hn : n ≠ 0)] at hun; exact zero_ne_one hun
    refine ⟨v/u, by rw [div_pow,hvn,hun,div_one], fun h => hne ((div_eq_one_iff_eq un).mp h).symm, ?_⟩
    rw [ds, show 1-v/u = (u-v)/u by field_simp, Complex.normSq_div, norm_one hn hun, div_one]
  have hsize : S.card+2 ≤ C.card := by
    have hle : S.card ≤ D.card := Finset.card_image_le
    change D.card ≤ C.card/2 at hD
    omega
  have h := odd_polygon_new hn C hC x hx S roots hs hsize
  refine h.trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨hz,hnew⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hz,fun hdist => hnew ?_⟩
  exact Finset.mem_image.mpr ⟨_,hdist,ds x z⟩

open scoped Classical in
/-- Apply the complex polygon result through any injective distance-scaling normalization. -/
theorem regular_polygon_of_similarity {E : Type*} [MetricSpace E] {n : ℕ} (hn : Odd n)
    (C : Finset E) (f : E → ℂ) (inj : Function.Injective f) {r : ℝ}
    (scale : ∀ u v, dist (f u) (f v) = r*dist u v)
    (reg : ∀ z : ℂ, z ∈ C.image f ↔ z^n = 1) (hc : 4 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card/2)
    (x : E) (hx : x ∉ C) :
    2 ≤ (C.filter (fun z => dist x z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  classical
  let D := C.offDiag.image (fun p => dist p.1 p.2)
  let T := C.image f
  let U := T.offDiag.image (fun p => dist p.1 p.2)
  have spec : U = D.image (fun d => r*d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨dist a b, Finset.mem_image.mpr ⟨(a,b),
        Finset.mem_offDiag.mpr ⟨ha,hb,fun h => hne (congrArg f h)⟩,rfl⟩,(scale a b).symm⟩
    · intro hd
      obtain ⟨_,hd',rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hd'
      obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hp
      exact Finset.mem_image.mpr ⟨(f a,f b),Finset.mem_offDiag.mpr
        ⟨Finset.mem_image_of_mem f ha,Finset.mem_image_of_mem f hb,fun h => hne (inj h)⟩,scale a b⟩
  have cT : T.card = C.card := Finset.card_image_of_injective C inj
  have cU : U.card ≤ T.card/2 := by
    rw [spec,cT]; exact Finset.card_image_le.trans hD
  have outside : f x ∉ T := by simpa [T,inj.eq_iff] using hx
  have bound := regular_polygon_metric hn T reg (by omega) cU (f x) outside
  change 2 ≤ (T.filter (fun z => dist (f x) z ∉ U)).card at bound
  let A := C.filter (fun z => dist x z ∉ D)
  have sub : T.filter (fun z => dist (f x) z ∉ U) ⊆ A.image f := by
    intro z hz
    obtain ⟨hz,hnew⟩ := Finset.mem_filter.mp hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,fun h => hnew ?_⟩)
    rw [spec,scale]; exact Finset.mem_image_of_mem _ h
  exact bound.trans ((Finset.card_le_card sub).trans Finset.card_image_le)

private lemma unit_chord_product {a u v : ℂ} (hu : Complex.normSq u = 1)
    (hv : Complex.normSq v = 1) (hne : u ≠ v) (he : dist a u = dist a v) :
    a = u*v*(starRingEnd ℂ a) := by
  have hs := congrArg (fun r : ℝ => r^2) he
  simp only [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hu,hv] at hs
  have hre : (a*(starRingEnd ℂ u)).re = (a*(starRingEnd ℂ v)).re := by linarith
  have heq := congrArg (fun s : ℝ => ((2*s:ℝ):ℂ)) hre
  change ((2*(a*(starRingEnd ℂ u)).re:ℝ):ℂ) = ((2*(a*(starRingEnd ℂ v)).re:ℝ):ℂ) at heq
  rw [← Complex.add_conj, ← Complex.add_conj] at heq
  simp only [map_mul, starRingEnd_self_apply] at heq
  have unit (z : ℂ) (hz : Complex.normSq z = 1) : z*starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj,hz,Complex.ofReal_one]
  have h : (v-u)*(a-u*v*(starRingEnd ℂ a)) = 0 := by
    linear_combination u*v*heq - a*v*unit u hu + a*u*unit v hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))

open scoped Classical in
lemma unit_circle_multiplicity {E : Type*} [MetricSpace E] (C : Finset E) (f : E → ℂ)
    (inj : Function.Injective f) (unit : ∀ z ∈ C, Complex.normSq (f z) = 1)
    (scale : ∀ a ∈ C, ∀ u ∈ C, ∀ v ∈ C, dist a u = dist a v → dist (f a) (f u) = dist (f a) (f v))
    (d : ℝ) (hd : d ∈ C.offDiag.image (fun p => dist p.1 p.2)) :
    let S := C.offDiag.filter (fun p => dist p.1 p.2 = d)
    1 ≤ S.card/2 ∧ S.card/2 ≤ C.card := by
  classical
  let S := C.offDiag.filter (fun p => dist p.1 p.2 = d)
  change 1 ≤ S.card/2 ∧ S.card/2 ≤ C.card
  obtain ⟨⟨a,b⟩,hp,hab⟩ := Finset.mem_image.mp hd
  obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hp
  have hab' : (a,b) ≠ (b,a) := fun h => hne (congrArg Prod.fst h)
  have hs : {(a,b),(b,a)} ⊆ S := by
    intro p h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact Finset.mem_filter.mpr ⟨hp,hab⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb,ha,Ne.symm hne⟩, (dist_comm b a).trans hab⟩
  have lo := Finset.card_le_card hs
  rw [Finset.card_pair hab'] at lo
  refine ⟨by omega,?_⟩
  by_contra! high
  have pigeon := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := S) (t := C)
    (f := Prod.fst) (n := 2) (fun p h => (Finset.mem_offDiag.mp (Finset.mem_filter.mp h).1).1) (by omega)
  obtain ⟨c,hc,hcard⟩ := pigeon
  obtain ⟨⟨c₁,u⟩,⟨c₂,v⟩,⟨c₃,w⟩,h₁,h₂,h₃,h₁₂,h₁₃,h₂₃⟩ := Finset.two_lt_card_iff.mp hcard
  obtain ⟨s₁,e₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨s₂,e₂⟩ := Finset.mem_filter.mp h₂
  obtain ⟨s₃,e₃⟩ := Finset.mem_filter.mp h₃
  change c₁ = c at e₁
  change c₂ = c at e₂
  change c₃ = c at e₃
  subst c₁ c₂ c₃
  have info {z : E} (hz : (c,z) ∈ S) : z ∈ C ∧ dist c z = d := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_offDiag.mp hm).2.1,he⟩
  obtain ⟨hu,du⟩ := info s₁
  obtain ⟨hv,dv⟩ := info s₂
  obtain ⟨hw,dw⟩ := info s₃
  have pair {z : E} (hz : z ∈ C) (dz : dist c z = d) (hne : (c,u) ≠ (c,z)) :=
    unit_chord_product (unit u hu) (unit z hz) (fun h => hne (congrArg (Prod.mk c) (inj h)))
      (scale c hc u hu z hz (du.trans dz.symm))
  have eqn := (pair hv dv h₁₂).symm.trans (pair hw dw h₁₃)
  have nz (z : E) (h : z ∈ C) : f z ≠ 0 := by
    intro e
    simpa [e] using unit z h
  have hz : f v = f w := mul_left_cancel₀ (nz u hu) (mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (nz c hc)) eqn)
  exact h₂₃ (congrArg (Prod.mk c) (inj hz))

open scoped Classical in
lemma chord_pairs_insert_center (C : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (e d : ℝ) (center : ∀ z ∈ C, dist x z = e) (hne : d ≠ e) :
    (insert x C).offDiag.filter (fun p => dist p.1 p.2 = d) =
      C.offDiag.filter (fun p => dist p.1 p.2 = d) := by
  classical
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert]
  constructor
  · rintro ⟨⟨ha,hb,hab⟩,he⟩
    change dist a b = d at he
    change a = x ∨ a ∈ C at ha
    change b = x ∨ b ∈ C at hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact (hab (ha.trans hb.symm)).elim
    · exact (hne (he.symm.trans (by simpa only [ha] using center b hb))).elim
    · have de := (dist_comm a x).trans (center a ha)
      exact (hne (he.symm.trans (by simpa only [hb] using de))).elim
    · exact ⟨⟨ha,hb,hab⟩,he⟩
  · rintro ⟨⟨ha,hb,hab⟩,he⟩
    exact ⟨⟨Or.inr ha,Or.inr hb,hab⟩,he⟩

open scoped Classical in
lemma circle_center_rare_count (C : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (inj : Function.Injective f) (unit : ∀ z ∈ C, Complex.normSq (f z) = 1)
    (scale : ∀ a ∈ C, ∀ u ∈ C, ∀ v ∈ C, dist a u = dist a v → dist (f a) (f u) = dist (f a) (f v))
    (e : ℝ) (center : ∀ z ∈ C, dist x z = e) :
    (C.offDiag.image (fun p => dist p.1 p.2)).card-1 ≤ (OMA.S_erdos_132.rareDistances (insert x C)).card := by
  classical
  let D := C.offDiag.image (fun p => dist p.1 p.2)
  let B := insert x C
  refine (Finset.pred_card_le_card_erase (a := e) (s := D)).trans (Finset.card_le_card ?_)
  intro d hd
  obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
  have ht := unit_circle_multiplicity C f inj unit scale d hd
  have he := chord_pairs_insert_center C x e d center hne
  have sub : C ⊆ B := Finset.subset_insert _ _
  have newmem : d ∈ B.offDiag.image (fun p => dist p.1 p.2) := by
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨sub hu,sub hv,hne⟩,rfl⟩
  refine Finset.mem_filter.mpr ⟨newmem,?_⟩
  change 1 ≤ ((insert x C).offDiag.filter (fun p => dist p.1 p.2 = d)).card/2 ∧ _
  change _ ∧ ((insert x C).offDiag.filter (fun p => dist p.1 p.2 = d)).card/2 ≤ B.card
  rw [he]
  exact ⟨ht.1, ht.2.trans (Finset.card_le_card sub)⟩

end Erdos132Axis

namespace OMA.R_erdos_132_R1_H1_R1_H3_R2

open scoped Classical
open OMA.S_erdos_132 (rareDistances)

/-- Odd configurations remaining after removing the regular case. -/
def H1 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    Odd C.card → 9 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2 →
    ¬ (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ u v, dist (f u) (f v) = r * dist u v) ∧
      ∀ z : ℂ, z ∈ C.image f ↔ z^C.card = 1) →
    ∀ x ∉ C, 2 ≤ (C.filter (fun c => dist x c ∉ C.offDiag.image (fun p => dist p.1 p.2))).card

/-- The rare-distance conclusion for augmentations without a unit-circle normalization. -/
def H2 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) →
      ¬ (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
        (∀ u v, dist (f u) (f v) = r * dist u v) ∧ ∀ z ∈ insert x C, Complex.normSq (f z) = 1) →
      ¬ (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r e : ℝ), Function.Injective f ∧
        (∀ u v, dist (f u) (f v) = r * dist u v) ∧ (∀ z ∈ C, Complex.normSq (f z) = 1) ∧
        ∀ z ∈ C, dist x z = e) →
      2 ≤ (rareDistances (insert x C)).card

/-- The second point when the augmented polygon has no regular normalization. -/
def H3 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) →
      ¬ (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ u v, dist (f u) (f v) = r * dist u v) ∧
      ∀ z : ℂ, z ∈ (insert x C).image f ↔ z^(insert x C).card = 1) →
      ∀ y ∉ insert x C,
        2 ≤ ((insert x C).filter
          (fun z => dist y z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card

private lemma spectrum_insert (C : Finset (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) :
    (insert x C).offDiag.image (fun p => dist p.1 p.2) = C.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hp
    change a ∈ insert x C at ha
    change b ∈ insert x C at hb
    change a ≠ b at hab
    change dist a b ∈ _
    rcases Finset.mem_insert.mp ha with hax|ha <;> rcases Finset.mem_insert.mp hb with hbx|hb
    · exact (hab (hax.trans hbx.symm)).elim
    · simpa only [hax] using hx b hb
    · simpa only [hbx,dist_comm a x] using hx a ha
    · exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩,rfl⟩
  · intro hd
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨Finset.mem_insert_of_mem ha,
      Finset.mem_insert_of_mem hb,hab⟩,rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1_H1_R1.H3 := by
  classical
  intro ho hr he
  constructor
  · intro C hconv hodd hsize hdist
    by_cases h : (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ u v, dist (f u) (f v) = r * dist u v) ∧
      ∀ z : ℂ, z ∈ C.image f ↔ z^C.card = 1)
    · obtain ⟨f,r,inj,scale,reg⟩ := h
      exact Erdos132Axis.regular_polygon_of_similarity hodd C f inj scale reg (by omega) hdist
    · exact ho C hconv hodd hsize hdist h
  · intro C hconv heven hsize hdist x hx hall
    have spec := spectrum_insert C x hall
    constructor
    · by_cases circle : (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
          (∀ u v, dist (f u) (f v) = r * dist u v) ∧ ∀ z ∈ insert x C, Complex.normSq (f z) = 1)
      · obtain ⟨f,r,inj,scale,unit⟩ := circle
        have allRare : (insert x C).offDiag.image (fun p => dist p.1 p.2) ⊆ rareDistances (insert x C) := by
          intro d hd
          exact Finset.mem_filter.mpr ⟨hd, Erdos132Axis.unit_circle_multiplicity (insert x C) f inj unit
            (fun a _ u _ v _ e => by rw [scale,scale,e]) d hd⟩
        have hcount := Finset.card_le_card allRare
        rw [spec,hdist] at hcount
        omega
      · by_cases center : (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r e : ℝ), Function.Injective f ∧
            (∀ u v, dist (f u) (f v) = r * dist u v) ∧ (∀ z ∈ C, Complex.normSq (f z) = 1) ∧
            ∀ z ∈ C, dist x z = e)
        · obtain ⟨f,r,e,inj,scale,unit,eqd⟩ := center
          have h := Erdos132Axis.circle_center_rare_count C x f inj unit
            (fun a _ u _ v _ h => by rw [scale,scale,h]) e eqd
          change (C.offDiag.image (fun p => dist p.1 p.2)).card-1 ≤ (rareDistances (insert x C)).card at h
          rw [hdist] at h
          omega
        · exact hr C hconv heven hsize hdist x hx hall circle center
    intro y hy
    by_cases h : (∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ u v, dist (f u) (f v) = r * dist u v) ∧
      ∀ z : ℂ, z ∈ (insert x C).image f ↔ z^(insert x C).card = 1)
    · obtain ⟨f,r,inj,scale,reg⟩ := h
      have card := Finset.card_insert_of_notMem hx
      have odd : Odd (insert x C).card := by rw [card]; exact heven.add_one
      have bound := Erdos132Axis.regular_polygon_of_similarity odd (insert x C) f inj scale reg
        (by omega) (by rw [spec,hdist,card]; omega) y hy
      rwa [spec] at bound
    · exact he C hconv heven hsize hdist x hx hall h y hy

end OMA.R_erdos_132_R1_H1_R1_H3_R2

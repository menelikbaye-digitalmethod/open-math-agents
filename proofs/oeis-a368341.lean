import OMAStatements.S_oeis_a368341





namespace A368207Lattice

abbrev V := ℤ × ℤ

def q42 (u v : V) (k l : ℤ) : V :=
  (k * u.1 + l * v.1, k * u.2 + l * v.2)

def q36 (u v : V) : ℤ := u.1 * v.2 - u.2 * v.1

def q2 (u v : V) : Set V := {w | ∃ k l : ℤ, w = q42 u v k l}

def q5 (w : V) : ℕ := max w.1.natAbs w.2.natAbs

def q4 (L : Set V) (w : V) : Prop :=
  w ∈ L ∧ w ≠ (0, 0) ∧ ∀ z ∈ L, z ≠ (0, 0) → q5 w ≤ q5 z

def q14 (a b c d : ℤ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ c < a ∧ d < a ∧ c < b ∧ d < b

def q19 (L : Set V) : Prop :=
  ∃ a b c d : ℤ, q14 a b c d ∧ q2 (a, c) (-d, b) = L

def q24 (L : Set V) : Prop :=
  ∃ a b c d : ℤ, q14 a b c d ∧ q2 (a, -c) (d, b) = L

def Diagonal (w : V) : Prop := w.1.natAbs = w.2.natAbs

def q3 (w : V) : V := (w.1, -w.2)

def q29 (w : V) : V := (w.2, -w.1)

@[simp] theorem lin_one_zero (u v : V) : q42 u v 1 0 = u := by
  rcases u with ⟨x,y⟩
  simp [q42]

@[simp] theorem lin_zero_one (u v : V) : q42 u v 0 1 = v := by
  rcases v with ⟨x,y⟩
  simp [q42]

theorem q18 (u v : V) : u ∈ q2 u v := ⟨1, 0, by simp⟩
theorem q11 (u v : V) : v ∈ q2 u v := ⟨0, 1, by simp⟩

theorem det_lin (u v : V) (a b c d : ℤ) :
    q36 (q42 u v a b) (q42 u v c d) = (a * d - b * c) * q36 u v := by
  simp only [q42, q36]
  ring

theorem lin_lin (u v : V) (a b c d k l : ℤ) :
    q42 (q42 u v a b) (q42 u v c d) k l =
      q42 u v (k * a + l * c) (k * b + l * d) := by
  apply Prod.ext <;> simp only [q42] <;> ring

theorem q37 (u v : V) (a b c d : ℤ) (h : a * d - b * c = 1) :
    q2 (q42 u v a b) (q42 u v c d) = q2 u v := by
  ext w
  constructor
  · rintro ⟨k,l,rfl⟩
    exact ⟨k*a+l*c,k*b+l*d,lin_lin u v a b c d k l⟩
  · rintro ⟨k,l,rfl⟩
    refine ⟨d*k-c*l,-b*k+a*l,?_⟩
    rw [lin_lin]
    have h₁ : (d*k-c*l)*a+(-b*k+a*l)*c=k := by
      calc
        _ = k*(a*d-b*c) := by ring
        _ = k := by rw [h]; ring
    have h₂ : (d*k-c*l)*b+(-b*k+a*l)*d=l := by
      calc
        _ = l*(a*d-b*c) := by ring
        _ = l := by rw [h]; ring
    rw [h₁,h₂]

end A368207Lattice



namespace A368207Lattice

def q1 (n : ℕ) :=
  {L : Set V // ∃ u v : V, q2 u v = L ∧ q36 u v = (n : ℤ)}

lemma det_dvd_of_span_subset {u v U W : V}
    (h : q2 u v ⊆ q2 U W) : q36 U W ∣ q36 u v := by
  obtain ⟨a,b,hu⟩ := h (q18 u v)
  obtain ⟨c,d,hv⟩ := h (q11 u v)
  refine ⟨a*d-b*c, ?_⟩
  rw [hu,hv,det_lin]
  ring

lemma det_eq_of_span_eq {u v U W : V} (h : q2 u v = q2 U W)
    (huv : 0 ≤ q36 u v) (hUW : 0 ≤ q36 U W) : q36 u v = q36 U W := by
  exact Int.dvd_antisymm huv hUW
    (det_dvd_of_span_subset h.symm.subset) (det_dvd_of_span_subset h.subset)

lemma exists_hnf (u v : V) (hn : 0 < q36 u v) :
    ∃ h r g : ℤ, 0 < h ∧ 0 < g ∧ 0 ≤ r ∧ r < h ∧
      h * g = q36 u v ∧ q2 (h,0) (r,g) = q2 u v := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨z,w⟩
  let g : ℤ := Int.gcd y w
  have hg : 0 < g := by
    have hgz : Int.gcd y w ≠ 0 := by
      intro h
      obtain ⟨hy,hw⟩ := Int.gcd_eq_zero_iff.mp h
      simp [q36,hy,hw] at hn
    dsimp [g]
    exact_mod_cast Nat.pos_of_ne_zero hgz
  obtain ⟨c,hc⟩ := Int.gcd_dvd_left y w
  obtain ⟨d,hd⟩ := Int.gcd_dvd_right y w
  change y = g*c at hc
  change w = g*d at hd
  let A := Int.gcdA y w
  let B := Int.gcdB y w
  have hbez : g = y*A+w*B := Int.gcd_eq_gcd_ab y w
  have hunit : d*B-(-c)*A=1 := by
    apply mul_left_cancel₀ hg.ne'
    calc
      g*(d*B-(-c)*A) = y*A+w*B := by rw [hc,hd]; ring
      _ = g*1 := by rw [←hbez]; ring
  let h : ℤ := d*x-c*z
  let s : ℤ := A*x+B*z
  have hfirst : q42 (x,y) (z,w) d (-c) = (h,0) := by
    apply Prod.ext <;> simp only [q42,h]
    · ring
    · rw [hc,hd]; ring
  have hsecond : q42 (x,y) (z,w) A B = (s,g) := by
    apply Prod.ext
    · rfl
    · simpa only [q42,mul_comm] using hbez.symm
  have hspan : q2 (h,0) (s,g) = q2 (x,y) (z,w) := by
    simpa only [hfirst,hsecond] using q37 (x,y) (z,w) d (-c) A B hunit
  have hdet : h*g=q36 (x,y) (z,w) := by
    dsimp [h,q36]
    rw [hc,hd]
    ring
  have hh : 0 < h := by
    have hprod : 0 < h*g := by rw [hdet]; exact hn
    rcases mul_pos_iff.mp hprod with hp | hp
    · exact hp.1
    · linarith [hp.2]
  let r := s % h
  have hreduced : q42 (h,0) (s,g) (-(s/h)) 1 = (r,g) := by
    apply Prod.ext
    · dsimp [q42,r]
      have he := Int.ediv_mul_add_emod s h
      linarith
    · simp [q42]
  refine ⟨h,r,g,hh,hg,Int.emod_nonneg _ hh.ne',Int.emod_lt_of_pos _ hh,hdet,?_⟩
  calc
    q2 (h,0) (r,g) = q2 (h,0) (s,g) := by
      simpa only [lin_one_zero,hreduced] using
        q37 (h,0) (s,g) 1 0 (-(s/h)) 1 (by norm_num)
    _ = q2 (x,y) (z,w) := hspan

lemma hnf_unique {h r g H R G : ℤ}
    (hh : 0 < h) (hg : 0 < g) (hr : 0 ≤ r) (hrh : r < h)
    (hH : 0 < H) (hG : 0 < G) (hR : 0 ≤ R) (hRH : R < H)
    (heq : q2 (h,0) (r,g) = q2 (H,0) (R,G)) :
    h = H ∧ r = R ∧ g = G := by
  have q25 {a b c A B C : ℤ} (hC : C ≠ 0)
      (hs : q2 (a,0) (b,c) ⊆ q2 (A,0) (B,C)) : A ∣ a := by
    obtain ⟨k,l,hkl⟩ := hs (q18 (a,0) (b,c))
    have hy := congrArg Prod.snd hkl
    simp only [q42,mul_zero,zero_add] at hy
    have hl : l=0 := (mul_eq_zero.mp hy.symm).resolve_right hC
    refine ⟨k,?_⟩
    have hx := congrArg Prod.fst hkl
    simpa [q42,hl,mul_comm] using hx
  have hheq : h=H := Int.dvd_antisymm hh.le hH.le
    (q25 hg.ne' heq.symm.subset) (q25 hG.ne' heq.subset)
  have vertical {a b c A B C : ℤ}
      (hs : q2 (a,0) (b,c) ⊆ q2 (A,0) (B,C)) : C ∣ c := by
    obtain ⟨k,l,hkl⟩ := hs (q11 (a,0) (b,c))
    refine ⟨l,?_⟩
    have hy := congrArg Prod.snd hkl
    simpa only [q42,mul_zero,zero_add,mul_comm] using hy
  have hgeq : g=G := Int.dvd_antisymm hg.le hG.le
    (vertical heq.symm.subset) (vertical heq.subset)
  obtain ⟨k,l,hkl⟩ := heq.subset (q11 (h,0) (r,g))
  have hy := congrArg Prod.snd hkl
  simp only [q42,mul_zero,zero_add,←hgeq] at hy
  have hl : l=1 := by nlinarith
  have hx := congrArg Prod.fst hkl
  simp only [q42,hl,one_mul,←hheq] at hx
  have hm := congrArg (fun t : ℤ => t % h) hx
  have hRmod : R % h = R := Int.emod_eq_of_lt hR (hheq ▸ hRH)
  have hrmod : r % h = r := Int.emod_eq_of_lt hr hrh
  simp [Int.add_emod,Int.mul_emod,hrmod,hRmod] at hm
  exact ⟨hheq,hm,hgeq⟩

lemma lattice_hnf {n : ℕ} (hn : 0 < n) (L : q1 n) :
    ∃ h r g : ℤ, 0 < h ∧ 0 < g ∧ 0 ≤ r ∧ r < h ∧
      h*g=(n:ℤ) ∧ q2 (h,0) (r,g)=L.val := by
  obtain ⟨u,v,huv,hdet⟩ := L.property
  have hp : 0 < q36 u v := by rw [hdet]; exact_mod_cast hn
  obtain ⟨h,r,g,hh,hg,hr,hrh,he,hspan⟩ := exists_hnf u v hp
  exact ⟨h,r,g,hh,hg,hr,hrh,he.trans hdet,hspan.trans huv⟩

end A368207Lattice



namespace A368207Lattice

open Finset

abbrev HermiteData (n : ℕ) := Σ d : {d : ℕ // d ∈ n.divisors}, Fin d.val

def hermiteMap {n : ℕ} (t : HermiteData n) : q1 n :=
  ⟨q2 ((t.1.val : ℤ),0) ((t.2.val : ℤ),(n/t.1.val : ℕ)),
    ((t.1.val : ℤ),0), ((t.2.val : ℤ),(n/t.1.val : ℕ)), rfl, by
      dsimp [q36]
      rw [zero_mul,sub_zero]
      exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp t.1.property).1⟩

lemma q13 {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors) :
    0 < n/d := by
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,mul_zero] at he
  exact hn.ne' he.symm

lemma hermiteMap_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (@hermiteMap n) := by
  intro x y hxy
  have hxpos := Nat.pos_of_mem_divisors x.1.property
  have hypos := Nat.pos_of_mem_divisors y.1.property
  have hxq := q13 hn x.1.property
  have hyq := q13 hn y.1.property
  have hs := congrArg Subtype.val hxy
  change q2 ((x.1.val : ℤ),0) ((x.2.val : ℤ),(n/x.1.val : ℕ)) =
    q2 ((y.1.val : ℤ),0) ((y.2.val : ℤ),(n/y.1.val : ℕ)) at hs
  have he := hnf_unique (by exact_mod_cast hxpos) (by exact_mod_cast hxq)
    (by positivity) (by exact_mod_cast x.2.isLt)
    (by exact_mod_cast hypos) (by exact_mod_cast hyq)
    (by positivity) (by exact_mod_cast y.2.isLt) hs
  have hd : x.1=y.1 := Subtype.ext (Int.natCast_inj.mp he.1)
  cases x with
  | mk d r =>
    cases y with
    | mk e s =>
      dsimp at hd
      subst e
      have hrs : r=s := Fin.ext (Int.natCast_inj.mp he.2.1)
      subst s
      rfl

lemma hermiteMap_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (@hermiteMap n) := by
  intro L
  obtain ⟨h,r,g,hh,hg,hr,hrh,he,hspan⟩ := lattice_hnf hn L
  let d := h.toNat
  have hd : (d : ℤ)=h := Int.toNat_of_nonneg hh.le
  have hgg : (g.toNat : ℤ)=g := Int.toNat_of_nonneg hg.le
  have hrr : (r.toNat : ℤ)=r := Int.toNat_of_nonneg hr
  have hdpos : 0 < d := by omega
  have hprod : d*g.toNat=n := by
    exact_mod_cast (show (d:ℤ)*(g.toNat:ℤ)=(n:ℤ) by rw [hd,hgg]; exact he)
  have hdm : d∈n.divisors := Nat.mem_divisors.mpr ⟨⟨g.toNat,hprod.symm⟩,hn.ne'⟩
  have hdiv : n/d=g.toNat := by rw [←hprod,Nat.mul_div_right _ hdpos]
  have hrlt : r.toNat<d := by omega
  refine ⟨⟨⟨d,hdm⟩,⟨r.toNat,hrlt⟩⟩,?_⟩
  apply Subtype.ext
  change q2 ((d:ℤ),0) ((r.toNat:ℤ),(n/d:ℕ))=L.val
  rw [hd,hrr,hdiv,hgg]
  exact hspan

noncomputable def hermiteEquiv {n : ℕ} (hn : 0 < n) : HermiteData n ≃ q1 n :=
  Equiv.ofBijective hermiteMap ⟨hermiteMap_injective hn,hermiteMap_surjective hn⟩

lemma lattice_finite {n : ℕ} (hn : 0 < n) : Finite (q1 n) :=
  Finite.of_equiv (HermiteData n) (hermiteEquiv hn)

lemma lattice_card {n : ℕ} (hn : 0 < n) :
    Nat.card (q1 n) = ArithmeticFunction.sigma 1 n := by
  rw [←Nat.card_congr (hermiteEquiv hn), Nat.card_eq_fintype_card]
  simp only [HermiteData,Fintype.card_sigma,Fintype.card_fin]
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.sum_coe_sort n.divisors id

end A368207Lattice



namespace A368207Lattice

@[simp] theorem height_zero_iff (w : V) : q5 w = 0 ↔ w = (0,0) := by
  rcases w with ⟨x,y⟩
  simp [q5]

theorem height_scale (g : ℤ) (w : V) :
    q5 (g*w.1,g*w.2) = g.natAbs * q5 w := by
  simp only [q5, Int.natAbs_mul]
  exact (mul_max _ _ _).symm

theorem height_cast (w : V) : (q5 w : ℤ) = max |w.1| |w.2| := by
  simp [q5, Nat.cast_max]

theorem minimal_norm_le {L : Set V} {w z : V} (hw : q4 L w)
    (hz : z ∈ L) (hz0 : z ≠ (0,0)) :
    max |w.1| |w.2| ≤ max |z.1| |z.2| := by
  have h := Int.ofNat_le.mpr (hw.2.2 z hz hz0)
  simpa only [height_cast] using h

theorem exists_minimal {L : Set V} {u v : V}
    (hs : q2 u v = L) (hd : q36 u v ≠ 0) : ∃ w, q4 L w := by
  classical
  have hu0 : u ≠ (0,0) := by
    intro h
    apply hd
    simp [h,q36]
  have hu : u ∈ L := hs ▸ q18 u v
  have he : ∃ r : ℕ, ∃ w ∈ L, w ≠ (0,0) ∧ q5 w = r :=
    ⟨q5 u,u,hu,hu0,rfl⟩
  obtain ⟨w,hw,hw0,hwr⟩ := Nat.find_spec he
  refine ⟨w,hw,hw0,?_⟩
  intro z hz hz0
  rw [hwr]
  exact Nat.find_min' he ⟨z,hz,hz0,rfl⟩

theorem minimal_coeff_gcd {L : Set V} {u v w : V}
    (hs : q2 u v = L) (hw : q4 L w)
    (k l : ℤ) (hkl : w = q42 u v k l) : Int.gcd k l = 1 := by
  obtain ⟨k',hk⟩ := Int.gcd_dvd_left k l
  obtain ⟨l',hl⟩ := Int.gcd_dvd_right k l
  let z := q42 u v k' l'
  have hz : z ∈ L := hs ▸ (show z ∈ q2 u v from ⟨k',l',rfl⟩)
  have hwz : w = ((Int.gcd k l:ℤ)*z.1,(Int.gcd k l:ℤ)*z.2) := by
    rw [hkl]
    apply Prod.ext
    · have h₁ := congrArg (fun t : ℤ => t*u.1) hk
      have h₂ := congrArg (fun t : ℤ => t*v.1) hl
      dsimp [q42,z]
      nlinarith only [h₁,h₂]
    · have h₁ := congrArg (fun t : ℤ => t*u.2) hk
      have h₂ := congrArg (fun t : ℤ => t*v.2) hl
      dsimp [q42,z]
      nlinarith only [h₁,h₂]
  have hz0 : z ≠ (0,0) := by
    intro h
    apply hw.2.1
    rw [hwz,h]
    simp
  have hheight : q5 w = Int.gcd k l * q5 z := by
    rw [hwz,height_scale]
    simp
  have hpz : 0 < q5 z := Nat.pos_of_ne_zero ((height_zero_iff z).not.mpr hz0)
  have hpw : 0 < q5 w := Nat.pos_of_ne_zero ((height_zero_iff w).not.mpr hw.2.1)
  have hm := hw.2.2 z hz hz0
  rw [hheight] at hm hpw
  have hg : 0 < Int.gcd k l := by
    by_contra hg
    have h0 : Int.gcd k l = 0 := by omega
    simp only [h0,zero_mul,lt_self_iff_false] at hpw
  nlinarith

theorem extend_minimal {L : Set V} {u v w : V}
    (hs : q2 u v = L) (hw : q4 L w) :
    ∃ z, q2 w z = L ∧ q36 w z = q36 u v := by
  obtain ⟨k,l,hkl⟩ := (show w ∈ q2 u v by simpa only [hs] using hw.1)
  have hg := minimal_coeff_gcd hs hw k l hkl
  let p := -Int.gcdB k l
  let q := Int.gcdA k l
  have hd : k*q-l*p=1 := by
    have h := Int.gcd_eq_gcd_ab k l
    rw [hg] at h
    dsimp [p,q]
    norm_num at h
    nlinarith only [h]
  refine ⟨q42 u v p q,?_,?_⟩
  · rw [hkl,q37 u v k l p q hd,hs]
  · rw [hkl,det_lin,hd,one_mul]

end A368207Lattice



namespace A368207Lattice

def negV (w : V) : V := (-w.1,-w.2)
def q44 (w : V) : V := (w.2,w.1)

@[simp] theorem negV_negV (w : V) : negV (negV w) = w := by
  rcases w with ⟨x,y⟩; simp [negV]
@[simp] theorem reflect_reflect (w : V) : q3 (q3 w) = w := by
  rcases w with ⟨x,y⟩; simp [q3]
@[simp] theorem swapV_swapV (w : V) : q44 (q44 w) = w := by
  rcases w with ⟨x,y⟩; rfl

@[simp] theorem height_negV (w : V) : q5 (negV w) = q5 w := by simp [q5,negV]
@[simp] theorem height_reflect (w : V) : q5 (q3 w) = q5 w := by simp [q5,q3]
@[simp] theorem height_swapV (w : V) : q5 (q44 w) = q5 w := by simp [q5,q44,max_comm]

theorem image_span (f : V → V)
    (hf : ∀ u v k l, f (q42 u v k l) = q42 (f u) (f v) k l) (u v : V) :
    f '' q2 u v = q2 (f u) (f v) := by
  ext w
  constructor
  · rintro ⟨z,⟨k,l,rfl⟩,rfl⟩
    exact ⟨k,l,hf u v k l⟩
  · rintro ⟨k,l,rfl⟩
    exact ⟨q42 u v k l,⟨k,l,rfl⟩,hf u v k l⟩

theorem span_swap (u v : V) : q2 v u = q2 u v := by
  ext w
  constructor <;> rintro ⟨k,l,rfl⟩ <;> refine ⟨l,k,?_⟩ <;>
    apply Prod.ext <;> simp [q42,add_comm]

theorem span_neg_right (u v : V) : q2 u (negV v) = q2 u v := by
  ext w
  constructor <;> rintro ⟨k,l,rfl⟩ <;> refine ⟨k,-l,?_⟩ <;>
    apply Prod.ext <;> simp [q42,negV]

theorem span_neg_left (u v : V) : q2 (negV u) v = q2 u v := by
  rw [span_swap,span_neg_right,span_swap]

theorem span_neg_both (u v : V) : q2 (negV u) (negV v) = q2 u v := by
  rw [span_neg_left,span_neg_right]

theorem image_negV_span (u v : V) : negV '' q2 u v = q2 u v := by
  rw [image_span negV (by intros; apply Prod.ext <;> simp [negV,q42] <;> ring),
    span_neg_both]

theorem q43 (u v : V) :
    q3 '' q2 u v = q2 (q3 u) (q3 v) :=
  image_span q3 (by intros; apply Prod.ext <;> simp [q3,q42] <;> ring) u v

theorem image_swapV_span (u v : V) :
    q44 '' q2 u v = q2 (q44 u) (q44 v) :=
  image_span q44 (by intros; rfl) u v

@[simp] theorem image_reflect_reflect (L : Set V) : q3 '' (q3 '' L) = L := by
  simp [Set.image_image]

@[simp] theorem image_swapV_swapV (L : Set V) : q44 '' (q44 '' L) = L := by
  simp [Set.image_image]

theorem minimal_image {L : Set V} {w : V} (hw : q4 L w)
    (f : V → V) (hf : Function.Involutive f) (h0 : f (0,0) = (0,0))
    (hh : ∀ z, q5 (f z) = q5 z) : q4 (f '' L) (f w) := by
  refine ⟨⟨w,hw.1,rfl⟩,?_,?_⟩
  · intro h
    exact hw.2.1 (hf.injective (h.trans h0.symm))
  · rintro z ⟨x,hx,rfl⟩ hx0
    have hxn : x ≠ (0,0) := by intro h; apply hx0; simpa only [h] using h0
    simpa only [hh] using hw.2.2 x hx hxn

theorem minimal_negV {L : Set V} {u v w : V}
    (hs : q2 u v = L) (hw : q4 L w) : q4 L (negV w) := by
  have h := minimal_image hw negV negV_negV rfl height_negV
  have he : negV '' L = L := by rw [← hs,image_negV_span]
  simpa only [he] using h

theorem minimal_reflect {L : Set V} {w : V} (hw : q4 L w) :
    q4 (q3 '' L) (q3 w) :=
  minimal_image hw q3 reflect_reflect rfl height_reflect

theorem minimal_swapV {L : Set V} {w : V} (hw : q4 L w) :
    q4 (q44 '' L) (q44 w) :=
  minimal_image hw q44 swapV_swapV rfl height_swapV

theorem black_reflect {L : Set V} (h : q19 L) : q24 (q3 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨a,b,c,d,hs,?_⟩
  rw [← hspan,q43]
  change q2 (a,-c) (d,b) = q2 (a,-c) (negV (d,b))
  rw [span_neg_right]

theorem white_reflect {L : Set V} (h : q24 L) : q19 (q3 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨a,b,c,d,hs,?_⟩
  rw [← hspan,q43]
  simp only [q3,neg_neg]
  simpa only [negV,neg_neg] using (span_neg_right (a,c) (-d,b)).symm

theorem standard_swap {a b c d : ℤ} (h : q14 a b c d) : q14 b a d c :=
  ⟨h.2.1,h.1,h.2.2.2.2.2,h.2.2.2.2.1,h.2.2.2.1,h.2.2.1⟩

theorem black_swapV {L : Set V} (h : q19 L) : q24 (q44 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨b,a,d,c,standard_swap hs,?_⟩
  rw [← hspan,image_swapV_span]
  exact span_swap _ _

theorem white_swapV {L : Set V} (h : q24 L) : q19 (q44 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨b,a,d,c,standard_swap hs,?_⟩
  rw [← hspan,image_swapV_span]
  exact span_swap _ _

theorem reflect_basis {L : Set V} {u v : V} (hs : q2 u v = L) :
    q2 (q3 v) (q3 u) = q3 '' L ∧
      q36 (q3 v) (q3 u) = q36 u v := by
  constructor
  · rw [span_swap,← q43,hs]
  · simp only [q36,q3]; ring

theorem swapV_basis {L : Set V} {u v : V} (hs : q2 u v = L) :
    q2 (q44 v) (q44 u) = q44 '' L ∧
      q36 (q44 v) (q44 u) = q36 u v := by
  constructor
  · rw [span_swap,← image_swapV_span,hs]
  · simp only [q36,q44]; ring

end A368207Lattice




namespace BacherResearch

theorem balanced_basis_unique
    {a b c d A B C D α β γ δ : ℤ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbal : max c d < min a b) (hBal : max C D < min A B)
    (hAeq : A = a * α - d * β) (hCeq : C = c * α + b * β)
    (hDeq : D = d * δ - a * γ) (hBeq : B = c * γ + b * δ)
    (hdet : α * δ - β * γ = 1) :
    α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1 := by
  simp only [max_lt_iff, lt_min_iff] at hbal hBal
  obtain ⟨⟨hca, hda⟩, hcb, hdb⟩ := hbal
  obtain ⟨⟨hCA, hDA⟩, hCB, hDB⟩ := hBal
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have hb : 0 < b := lt_of_le_of_lt hc hcb
  have hAA : 0 < A := lt_of_le_of_lt hC hCA
  have hBB : 0 < B := lt_of_le_of_lt hC hCB
  have hn : 0 < a * b + c * d := by positivity
  have haeq : (a * b + c * d) * α = b * A + d * C := by
    rw [hAeq, hCeq]; ring
  have hdeq : (a * b + c * d) * δ = c * D + a * B := by
    rw [hDeq, hBeq]; ring
  have hα : 0 < α := by
    have : 0 < (a * b + c * d) * α := by rw [haeq]; positivity
    exact pos_of_mul_pos_right this hn.le
  have hδ : 0 < δ := by
    have : 0 < (a * b + c * d) * δ := by rw [hdeq]; positivity
    exact pos_of_mul_pos_right this hn.le
  have hcInv : c = δ * C - β * B := by
    rw [hCeq, hBeq]
    linear_combination -c * hdet
  have hdInv : d = γ * A + α * D := by
    rw [hAeq, hDeq]
    linear_combination -d * hdet
  have hprod : β * γ = 0 := by
    have hp : 0 ≤ β * γ := by have := mul_pos hα hδ; omega
    by_contra he
    have hp' : 0 < β * γ := lt_of_le_of_ne hp (Ne.symm he)
    rcases mul_pos_iff.mp hp' with ⟨hβ, hγ⟩ | ⟨hβ, hγ⟩
    · have hcb' : b ≤ C := by
        nlinarith only [hCeq, mul_nonneg hc hα.le,
          mul_nonneg hb.le (show 0 ≤ β - 1 by omega)]
      have had : A ≤ d := by
        nlinarith only [hdInv, mul_nonneg hα.le hD,
          mul_nonneg (show 0 ≤ γ - 1 by omega) hAA.le]
      omega
    · have hac : a ≤ D := by
        nlinarith only [hDeq, mul_nonneg hd hδ.le,
          mul_nonneg ha.le (show 0 ≤ -γ - 1 by omega)]
      have hbc : B ≤ c := by
        nlinarith only [hcInv, mul_nonneg hδ.le hC,
          mul_nonneg (show 0 ≤ -β - 1 by omega) hBB.le]
      omega
  have hα1 : α = 1 := by
    nlinarith only [hdet, hprod, hα, hδ,
      mul_nonneg (show 0 ≤ α - 1 by omega) (show 0 ≤ δ - 1 by omega)]
  have hδ1 : δ = 1 := by rw [hα1, one_mul, hprod, sub_zero] at hdet; exact hdet
  simp only [hα1, hδ1, mul_one] at hAeq hCeq hDeq hBeq
  rcases mul_eq_zero.mp hprod with hβ | hγ
  · have hγ0 : γ = 0 := by
      simp only [hβ, mul_zero, sub_zero, add_zero] at hAeq hCeq
      rcases lt_trichotomy γ 0 with h | h | h
      · nlinarith only [hAeq, hDeq, hDA, hd,
          mul_nonneg ha.le (show 0 ≤ -γ - 1 by omega)]
      · exact h
      · nlinarith only [hDeq, hda, hD,
          mul_nonneg ha.le (show 0 ≤ γ - 1 by omega)]
    exact ⟨hα1, hβ, hγ0, hδ1⟩
  · have hβ0 : β = 0 := by
      simp only [hγ, mul_zero, sub_zero, zero_add] at hDeq hBeq
      rcases lt_trichotomy β 0 with h | h | h
      · nlinarith only [hCeq, hcb, hC,
          mul_nonneg hb.le (show 0 ≤ -β - 1 by omega)]
      · exact h
      · nlinarith only [hCeq, hBeq, hCB, hc,
          mul_nonneg hb.le (show 0 ≤ β - 1 by omega)]
    exact ⟨hα1, hβ0, hγ, hδ1⟩

end BacherResearch



namespace A368207Axes

open A368207Lattice

def q10 (L : Set V) : Prop :=
  ∃ a b d : ℤ, 0 ≤ d ∧ d < a ∧ d < b ∧
    (d = 0 ∨ a - d < b) ∧ q2 (a,0) (-d,b) = L

def q27 (L : Set V) : Prop :=
  ∃ a b c : ℤ, 0 ≤ c ∧ c < a ∧ c < b ∧
    (c = 0 ∨ b - c < a) ∧ q2 (a,c) (0,b) = L

def Rectangular (L : Set V) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ q2 (a,0) (0,b) = L

lemma standard_pos {a b c d : ℤ} (h : q14 a b c d) : 0 < a ∧ 0 < b :=
  ⟨lt_of_le_of_lt h.1 h.2.2.1, lt_of_le_of_lt h.1 h.2.2.2.2.1⟩

lemma q33 {a b c d : ℤ} (h : q14 a b c d) :
    0 < q36 (a,c) (-d,b) := by
  obtain ⟨ha,hb⟩ := standard_pos h
  have hc := h.1
  have hd := h.2.1
  simp only [q36]
  nlinarith only [mul_pos ha hb, mul_nonneg hc hd]

lemma white_det_pos {a b c d : ℤ} (h : q14 a b c d) :
    0 < q36 (a,-c) (d,b) := by
  simpa only [q36,neg_mul,mul_neg,sub_neg_eq_add] using q33 h

lemma transition_of_span_eq {u v U W : V} (hs : q2 u v = q2 U W)
    (huv : 0 < q36 u v) (hUW : 0 < q36 U W) :
    ∃ α β γ δ : ℤ, U = q42 u v α β ∧ W = q42 u v γ δ ∧ α*δ-β*γ=1 := by
  obtain ⟨α,β,hU⟩ := (show U ∈ q2 u v by rw [hs]; exact q18 U W)
  obtain ⟨γ,δ,hW⟩ := (show W ∈ q2 u v by rw [hs]; exact q11 U W)
  refine ⟨α,β,γ,δ,hU,hW,?_⟩
  have heq := det_eq_of_span_eq hs huv.le hUW.le
  apply mul_right_cancel₀ huv.ne'
  rw [one_mul,← det_lin,← hU,← hW,heq]

lemma q47 {a b c d A B C D : ℤ}
    (h : q14 a b c d) (H : q14 A B C D)
    (hs : q2 (a,c) (-d,b) = q2 (A,C) (-D,B)) :
    a = A ∧ b = B ∧ c = C ∧ d = D := by
  obtain ⟨α,β,γ,δ,hU,hW,hdet⟩ := transition_of_span_eq hs
    (q33 h) (q33 H)
  have hAeq : A = a*α-d*β := by
    have hh := congrArg Prod.fst hU
    dsimp [q42] at hh
    nlinarith only [hh]
  have hCeq : C = c*α+b*β := by
    have hh := congrArg Prod.snd hU
    dsimp [q42] at hh
    nlinarith only [hh]
  have hDeq : D = d*δ-a*γ := by
    have hh := congrArg Prod.fst hW
    dsimp [q42] at hh
    nlinarith only [hh]
  have hBeq : B = c*γ+b*δ := by
    have hh := congrArg Prod.snd hW
    dsimp [q42] at hh
    nlinarith only [hh]
  have hbal : max c d < min a b :=
    lt_min_iff.mpr ⟨max_lt_iff.mpr ⟨h.2.2.1,h.2.2.2.1⟩,
      max_lt_iff.mpr ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
  have hBal : max C D < min A B :=
    lt_min_iff.mpr ⟨max_lt_iff.mpr ⟨H.2.2.1,H.2.2.2.1⟩,
      max_lt_iff.mpr ⟨H.2.2.2.2.1,H.2.2.2.2.2⟩⟩
  obtain ⟨hα,hβ,hγ,hδ⟩ := BacherResearch.balanced_basis_unique
    h.1 h.2.1 H.1 H.2.1 hbal hBal hAeq hCeq hDeq hBeq hdet
  simp only [hα,hβ,hγ,hδ,mul_one,mul_zero,sub_zero,zero_add,add_zero] at hAeq hCeq hDeq hBeq
  exact ⟨hAeq.symm,hBeq.symm,hCeq.symm,hDeq.symm⟩

lemma opposite_transition {a b c d A B C D α β γ δ : ℤ}
    (h : q14 a b c d) (H : q14 A B C D)
    (hAeq : A = a*α-d*β) (hCeq : -C = c*α+b*β)
    (hDeq : D = a*γ-d*δ) (hBeq : B = c*γ+b*δ)
    (hdet : α*δ-β*γ=1) : α=1 ∧ δ=1 ∧ (β=0 ∨ γ=0) := by
  obtain ⟨ha,hb⟩ := standard_pos h
  obtain ⟨hA,hB⟩ := standard_pos H
  rcases h with ⟨hc,hd,hca,hda,hcb,hdb⟩
  rcases H with ⟨hC,hD,hCA,hDA,hCB,hDB⟩
  have hn : 0 < a*b+c*d := by positivity
  have hαeq : (a*b+c*d)*α=b*A-d*C := by
    linear_combination -b*hAeq-d*hCeq
  have hδeq : (a*b+c*d)*δ=a*B-c*D := by
    linear_combination -a*hBeq+c*hDeq
  have hβeq : (a*b+c*d)*β= -c*A-a*C := by
    linear_combination c*hAeq-a*hCeq
  have hγeq : (a*b+c*d)*γ=b*D+d*B := by
    linear_combination -b*hDeq-d*hBeq
  have hα : 0 < α := by
    apply pos_of_mul_pos_right (a := a*b+c*d) _ hn.le
    rw [hαeq]
    nlinarith only [mul_pos hb (sub_pos.mpr hCA),
      mul_nonneg (sub_nonneg.mpr hdb.le) hC]
  have hδ : 0 < δ := by
    apply pos_of_mul_pos_right (a := a*b+c*d) _ hn.le
    rw [hδeq]
    nlinarith only [mul_pos ha (sub_pos.mpr hDB),
      mul_nonneg (sub_nonneg.mpr hca.le) hD]
  have hβ : β ≤ 0 := by
    apply nonpos_of_mul_nonpos_right (a := a*b+c*d) _ hn
    rw [hβeq]
    nlinarith only [mul_nonneg hc hA.le,mul_nonneg ha.le hC]
  have hγ : 0 ≤ γ := by
    apply nonneg_of_mul_nonneg_right (a := a*b+c*d) _ hn
    rw [hγeq]
    positivity
  have hβγ : β*γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ hγ
  have hα1 : α=1 := by
    nlinarith only [hdet,hβγ,hα,mul_nonneg hα.le (show 0 ≤ δ-1 by omega)]
  have hδ1 : δ=1 := by
    nlinarith only [hdet,hβγ,hδ,mul_nonneg hδ.le (show 0 ≤ α-1 by omega)]
  have hzero : β*γ=0 := by nlinarith only [hdet,hα1,hδ1]
  exact ⟨hα1,hδ1,mul_eq_zero.mp hzero⟩

lemma black_white_axes {L : Set V} (hb : q19 L) (hw : q24 L) :
    q10 L ∨ q27 L := by
  obtain ⟨a,b,c,d,hstd,hspan⟩ := hb
  obtain ⟨A,B,C,D,Hstd,Hspan⟩ := hw
  have hsame := hspan.trans Hspan.symm
  obtain ⟨α,β,γ,δ,hU,hW,hdet⟩ := transition_of_span_eq hsame
    (q33 hstd) (white_det_pos Hstd)
  have hAeq : A = a*α-d*β := by
    have hh := congrArg Prod.fst hU
    dsimp [q42] at hh
    nlinarith only [hh]
  have hCeq : -C = c*α+b*β := by
    have hh := congrArg Prod.snd hU
    dsimp [q42] at hh
    nlinarith only [hh]
  have hDeq : D = a*γ-d*δ := by
    have hh := congrArg Prod.fst hW
    dsimp [q42] at hh
    nlinarith only [hh]
  have hBeq : B = c*γ+b*δ := by
    have hh := congrArg Prod.snd hW
    dsimp [q42] at hh
    nlinarith only [hh]
  obtain ⟨hα,hδ,hcases⟩ := opposite_transition hstd Hstd hAeq hCeq hDeq hBeq hdet
  obtain ⟨ha,hb⟩ := standard_pos hstd
  rcases hstd with ⟨hc,hd,hca,hda,hcb,hdb⟩
  rcases Hstd with ⟨hC,hD,hCA,hDA,hCB,hDB⟩
  simp only [hα,hδ,mul_one] at hAeq hCeq hDeq hBeq
  rcases hcases with hβ | hγ
  · have hc0 : c=0 := by simp only [hβ,mul_zero,add_zero] at hCeq; omega
    have hB : B=b := by simpa only [hc0,zero_mul,zero_add] using hBeq
    refine Or.inl ⟨a,b,d,hd,hda,hdb,?_,?_⟩
    · by_cases hd0 : d=0
      · exact Or.inl hd0
      · right
        have hdpos : 0 < d := by omega
        have hγpos : 0 < γ := by
          apply pos_of_mul_pos_right (a := a) _ ha.le
          nlinarith only [hDeq,hD,hdpos]
        have hp := mul_nonneg ha.le (show 0 ≤ γ-1 by omega)
        nlinarith only [hDeq,hDB,hB,hp]
    · simpa only [hc0] using hspan
  · have hd0 : d=0 := by simp only [hγ,mul_zero,zero_sub] at hDeq; omega
    have hA : A=a := by simpa only [hd0,zero_mul,sub_zero] using hAeq
    refine Or.inr ⟨a,b,c,hc,hca,hcb,?_,?_⟩
    · by_cases hc0 : c=0
      · exact Or.inl hc0
      · right
        have hcpos : 0 < c := by omega
        have hβneg : β < 0 := by
          by_contra hh
          have hp := mul_nonneg hb.le (show 0 ≤ β by omega)
          nlinarith only [hCeq,hC,hcpos,hp]
        have hp := mul_nonneg hb.le (show 0 ≤ -β-1 by omega)
        nlinarith only [hCeq,hCA,hA,hp]
    · simpa only [hd0,neg_zero] using hspan

lemma horizontal_colored {L : Set V} (h : q10 L) : q19 L ∧ q24 L := by
  obtain ⟨a,b,d,hd,hda,hdb,hcond,hspan⟩ := h
  have ha : 0<a := lt_of_le_of_lt hd hda
  have hb : 0<b := lt_of_le_of_lt hd hdb
  have hblack : q19 L := ⟨a,b,0,d,⟨le_rfl,hd,ha,hda,hb,hdb⟩,hspan⟩
  refine ⟨hblack,?_⟩
  by_cases hd0 : d=0
  · refine ⟨a,b,0,0,⟨le_rfl,le_rfl,ha,ha,hb,hb⟩,?_⟩
    simpa only [hd0,neg_zero] using hspan
  · have hbound : a-d<b := hcond.resolve_left hd0
    have hstd : q14 a b 0 (a-d) := by
      refine ⟨le_rfl,by omega,ha,by omega,hb,hbound⟩
    refine ⟨a,b,0,a-d,hstd,?_⟩
    have hchange := q37 (a,0) (-d,b) 1 0 1 1 (by ring)
    have hcol : q42 (a,0) (-d,b) 1 1 = (a-d,b) := by
      apply Prod.ext <;> simp [q42,sub_eq_add_neg]
    rw [lin_one_zero,hcol] at hchange
    simpa only [neg_zero] using hchange.trans hspan

lemma vertical_colored {L : Set V} (h : q27 L) : q19 L ∧ q24 L := by
  obtain ⟨a,b,c,hc,hca,hcb,hcond,hspan⟩ := h
  have ha : 0<a := lt_of_le_of_lt hc hca
  have hb : 0<b := lt_of_le_of_lt hc hcb
  have hblack : q19 L := by
    refine ⟨a,b,c,0,⟨hc,le_rfl,hca,ha,hcb,hb⟩,?_⟩
    simpa only [neg_zero] using hspan
  refine ⟨hblack,?_⟩
  by_cases hc0 : c=0
  · refine ⟨a,b,0,0,⟨le_rfl,le_rfl,ha,ha,hb,hb⟩,?_⟩
    simpa only [hc0,neg_zero] using hspan
  · have hbound : b-c<a := hcond.resolve_left hc0
    have hstd : q14 a b (b-c) 0 := by
      refine ⟨by omega,le_rfl,hbound,ha,by omega,hb⟩
    refine ⟨a,b,b-c,0,hstd,?_⟩
    have hchange := q37 (a,c) (0,b) 1 (-1) 0 1 (by ring)
    have hcol : q42 (a,c) (0,b) 1 (-1) = (a,-(b-c)) := by
      apply Prod.ext <;> simp [q42,sub_eq_add_neg]
    rw [hcol,lin_zero_one] at hchange
    exact hchange.trans hspan

theorem colored_intersection_iff (L : Set V) :
    (q19 L ∧ q24 L) ↔ q10 L ∨ q27 L := by
  constructor
  · rintro ⟨hb,hw⟩
    exact black_white_axes hb hw
  · rintro (hh | hv)
    · exact horizontal_colored hh
    · exact vertical_colored hv

lemma rectangular_axes {L : Set V} (h : Rectangular L) : q10 L ∧ q27 L := by
  obtain ⟨a,b,ha,hb,hspan⟩ := h
  constructor
  · refine ⟨a,b,0,le_rfl,ha,hb,Or.inl rfl,?_⟩
    simpa only [neg_zero] using hspan
  · exact ⟨a,b,0,le_rfl,ha,hb,Or.inl rfl,hspan⟩

theorem axes_intersection_iff (L : Set V) :
    (q10 L ∧ q27 L) ↔ Rectangular L := by
  constructor
  · rintro ⟨hh,hv⟩
    obtain ⟨a,b,d,hd,hda,hdb,_,hspan⟩ := hh
    obtain ⟨A,B,c,hc,hcA,hcB,_,Hspan⟩ := hv
    have ha : 0<a := lt_of_le_of_lt hd hda
    have hb : 0<b := lt_of_le_of_lt hd hdb
    have hA : 0<A := lt_of_le_of_lt hc hcA
    have hB : 0<B := lt_of_le_of_lt hc hcB
    have hstd : q14 a b 0 d := ⟨le_rfl,hd,ha,hda,hb,hdb⟩
    have Hstd : q14 A B c 0 := ⟨hc,le_rfl,hcA,hA,hcB,hB⟩
    have hs : q2 (a,0) (-d,b) = q2 (A,c) (-0,B) := by
      simpa only [neg_zero] using hspan.trans Hspan.symm
    have hd0 := (q47 hstd Hstd hs).2.2.2
    refine ⟨a,b,ha,hb,?_⟩
    simpa only [hd0,neg_zero] using hspan
  · exact rectangular_axes

def q17 (w : V) : V := (-w.2,w.1)

@[simp] lemma unrotate_rotate (w : V) : q17 (q29 w) = w := by
  rcases w with ⟨x,y⟩
  simp [q17,q29]

@[simp] lemma rotate_unrotate (w : V) : q29 (q17 w) = w := by
  rcases w with ⟨x,y⟩
  simp [q17,q29]

lemma image_rotate_span (u v : V) :
    q29 '' q2 u v = q2 (q29 u) (q29 v) :=
  image_span q29 (by
    intros
    apply Prod.ext
    · rfl
    · simp only [q29,q42]; ring) u v

lemma image_unrotate_span (u v : V) :
    q17 '' q2 u v = q2 (q17 u) (q17 v) :=
  image_span q17 (by
    intros
    apply Prod.ext
    · simp only [q17,q42]; ring
    · rfl) u v

@[simp] lemma image_unrotate_rotate (L : Set V) : q17 '' (q29 '' L) = L := by
  simp [Set.image_image]

@[simp] lemma image_rotate_unrotate (L : Set V) : q29 '' (q17 '' L) = L := by
  simp [Set.image_image]

lemma horizontal_rotate {L : Set V} (h : q10 L) : q27 (q29 '' L) := by
  obtain ⟨a,b,d,hd,hda,hdb,hcond,hspan⟩ := h
  refine ⟨b,a,d,hd,hdb,hda,hcond,?_⟩
  rw [← hspan,image_rotate_span]
  simp only [q29,neg_neg]
  exact (span_swap (0,a) (b,d)).trans
    (by simpa only [negV,neg_zero] using (span_neg_left (0,a) (b,d)).symm)

lemma vertical_unrotate {L : Set V} (h : q27 L) : q10 (q17 '' L) := by
  obtain ⟨a,b,c,hc,hca,hcb,hcond,hspan⟩ := h
  refine ⟨b,a,c,hc,hcb,hca,hcond,?_⟩
  rw [← hspan,image_unrotate_span]
  change q2 (b,0) (-c,a) = q2 (-c,a) (negV (b,0))
  rw [span_neg_right,span_swap]

theorem horizontal_rotate_iff (L : Set V) : q10 L ↔ q27 (q29 '' L) := by
  constructor
  · exact horizontal_rotate
  · intro h
    simpa only [image_unrotate_rotate] using vertical_unrotate h

lemma det_rotate (u v : V) : q36 (q29 u) (q29 v) = q36 u v := by
  simp only [q36,q29]
  ring

lemma det_unrotate (u v : V) : q36 (q17 u) (q17 v) = q36 u v := by
  simp only [q36,q17]
  ring

def rotateMap {n : ℕ} : q1 n ≃ q1 n where
  toFun L := ⟨q29 '' L.val,by
    obtain ⟨u,v,hspan,hdet⟩ := L.property
    exact ⟨q29 u,q29 v,by rw [← image_rotate_span,hspan],by rw [det_rotate,hdet]⟩⟩
  invFun L := ⟨q17 '' L.val,by
    obtain ⟨u,v,hspan,hdet⟩ := L.property
    exact ⟨q17 u,q17 v,by rw [← image_unrotate_span,hspan],by rw [det_unrotate,hdet]⟩⟩
  left_inv L := Subtype.ext (image_unrotate_rotate L.val)
  right_inv L := Subtype.ext (image_rotate_unrotate L.val)

@[simp] theorem rotateMap_val {n : ℕ} (L : q1 n) :
    (rotateMap L).val = q29 '' L.val := rfl

theorem horizontal_rotateMap_iff {n : ℕ} (L : q1 n) :
    q10 L.val ↔ q27 (rotateMap L).val := horizontal_rotate_iff L.val

end A368207Axes



namespace A368207Lattice

def q7 {n : ℕ} (L : q1 n) : q1 n :=
  ⟨q3 '' L.val, by
    obtain ⟨u, v, hs, hd⟩ := L.property
    obtain ⟨hsp, hdet⟩ := reflect_basis hs
    exact ⟨q3 v, q3 u, hsp, hdet.trans hd⟩⟩

@[simp] theorem latticeReflect_val {n : ℕ} (L : q1 n) :
    (q7 L).val = q3 '' L.val := rfl

@[simp] theorem latticeReflect_latticeReflect {n : ℕ} (L : q1 n) :
    q7 (q7 L) = L := by
  apply Subtype.ext
  exact image_reflect_reflect L.val

def latticeReflectEquiv (n : ℕ) : q1 n ≃ q1 n where
  toFun := q7
  invFun := q7
  left_inv := latticeReflect_latticeReflect
  right_inv := latticeReflect_latticeReflect

@[simp] theorem latticeReflectEquiv_apply (n : ℕ) (L : q1 n) :
    latticeReflectEquiv n L = q7 L := rfl

theorem latticeReflect_injective (n : ℕ) :
    Function.Injective (@q7 n) := (latticeReflectEquiv n).injective

@[simp] theorem black_latticeReflect_iff {n : ℕ} (L : q1 n) :
    q19 (q7 L).val ↔ q24 L.val := by
  constructor
  · intro h
    simpa only [latticeReflect_val, image_reflect_reflect] using black_reflect h
  · exact white_reflect

@[simp] theorem white_latticeReflect_iff {n : ℕ} (L : q1 n) :
    q24 (q7 L).val ↔ q19 L.val := by
  constructor
  · intro h
    simpa only [latticeReflect_val, image_reflect_reflect] using white_reflect h
  · exact black_reflect

end A368207Lattice



namespace A368207Lattice

open Finset A368207Axes

def q16 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1)).filter
    (fun q => q.1 * q.2.1 + q.2.2.1 * q.2.2.2 = n ∧
      max q.1 q.2.1 < min q.2.2.1 q.2.2.2))

abbrev Representation (n : ℕ) := {q // q ∈ q16 n}
abbrev q46 (n : ℕ) := {L : q1 n // q19 L.val}
abbrev WhiteLattices (n : ℕ) := {L : q1 n // q24 L.val}

lemma mem_representations {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ q16 n ↔
    (q.1 ≤ n ∧ q.2.1 ≤ n ∧ q.2.2.1 ≤ n ∧ q.2.2.2 ≤ n) ∧
    q.1*q.2.1+q.2.2.1*q.2.2.2=n ∧ max q.1 q.2.1 < min q.2.2.1 q.2.2.2 := by
  simp [q16]

lemma q34 {n : ℕ} (q : Representation n) :
    q14 (q.val.2.2.1 : ℤ) (q.val.2.2.2 : ℤ) (q.val.1 : ℤ) (q.val.2.1 : ℤ) := by
  have h := (mem_representations.mp q.property).2.2
  have hy := max_lt_iff.mp (lt_min_iff.mp h).1
  have hz := max_lt_iff.mp (lt_min_iff.mp h).2
  refine ⟨by positivity,by positivity,?_,?_,?_,?_⟩
  · exact_mod_cast hy.1
  · exact_mod_cast hy.2
  · exact_mod_cast hz.1
  · exact_mod_cast hz.2

def representationLattice {n : ℕ} (q : Representation n) : q1 n :=
  ⟨q2 ((q.val.2.2.1 : ℤ),(q.val.1 : ℤ)) (-(q.val.2.1 : ℤ),(q.val.2.2.2 : ℤ)),
    ((q.val.2.2.1 : ℤ),(q.val.1 : ℤ)), (-(q.val.2.1 : ℤ),(q.val.2.2.2 : ℤ)),rfl,by
      have he := (mem_representations.mp q.property).2.1
      simp only [q36,mul_neg,sub_neg_eq_add]
      rw [add_comm]
      exact_mod_cast he⟩

def representationBlack {n : ℕ} (q : Representation n) : q46 n :=
  ⟨representationLattice q,q.val.2.2.1,q.val.2.2.2,q.val.1,q.val.2.1,
    q34 q,rfl⟩

lemma representationBlack_injective (n : ℕ) :
    Function.Injective (@representationBlack n) := by
  intro x y heq
  have hs := congrArg (fun L : q46 n => L.val.val) heq
  change q2 ((x.val.2.2.1 : ℤ),(x.val.1 : ℤ)) (-(x.val.2.1 : ℤ),(x.val.2.2.2 : ℤ)) =
    q2 ((y.val.2.2.1 : ℤ),(y.val.1 : ℤ)) (-(y.val.2.1 : ℤ),(y.val.2.2.2 : ℤ)) at hs
  have h := q47 (q34 x) (q34 y) hs
  apply Subtype.ext
  apply Prod.ext
  · exact Int.natCast_inj.mp h.2.2.1
  · apply Prod.ext
    · exact Int.natCast_inj.mp h.2.2.2
    · exact Prod.ext (Int.natCast_inj.mp h.1) (Int.natCast_inj.mp h.2.1)

lemma representationBlack_surjective {n : ℕ} (_hn : 0 < n) :
    Function.Surjective (@representationBlack n) := by
  intro L
  obtain ⟨a,b,c,d,hstd,hspan⟩ := L.property
  obtain ⟨u,v,huv,hdet⟩ := L.val.property
  obtain ⟨ha,hb⟩ := standard_pos hstd
  have hc := hstd.1
  have hd := hstd.2.1
  have hnz : 0 ≤ q36 u v := by rw [hdet]; positivity
  have hprod : a*b+c*d=(n:ℤ) := by
    have he := det_eq_of_span_eq (hspan.trans huv.symm) (q33 hstd).le hnz
    rw [hdet] at he
    simpa only [q36,mul_neg,sub_neg_eq_add] using he
  rcases hstd with ⟨hc0,hd0,hca,hda,hcb,hdb⟩
  have haN : (a.toNat : ℤ)=a := Int.toNat_of_nonneg ha.le
  have hbN : (b.toNat : ℤ)=b := Int.toNat_of_nonneg hb.le
  have hcN : (c.toNat : ℤ)=c := Int.toNat_of_nonneg hc
  have hdN : (d.toNat : ℤ)=d := Int.toNat_of_nonneg hd
  have hprodN : c.toNat*d.toNat+a.toNat*b.toNat=n := by
    exact_mod_cast (show (c.toNat:ℤ)*(d.toNat:ℤ)+(a.toNat:ℤ)*(b.toNat:ℤ)=(n:ℤ) by
      rw [haN,hbN,hcN,hdN,add_comm]; exact hprod)
  have ha_bound : a ≤ (n:ℤ) := by
    nlinarith only [hprod,mul_nonneg hc hd,mul_nonneg ha.le (show 0 ≤ b-1 by omega)]
  have hb_bound : b ≤ (n:ℤ) := by
    nlinarith only [hprod,mul_nonneg hc hd,mul_nonneg hb.le (show 0 ≤ a-1 by omega)]
  have hq : (c.toNat,d.toNat,a.toNat,b.toNat) ∈ q16 n := by
    apply mem_representations.mpr
    dsimp only
    refine ⟨⟨?_,?_,?_,?_⟩,hprodN,?_⟩
    · omega
    · omega
    · omega
    · omega
    · apply lt_min_iff.mpr
      constructor <;> apply max_lt_iff.mpr <;> constructor <;> omega
  refine ⟨⟨(c.toNat,d.toNat,a.toNat,b.toNat),hq⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change q2 ((a.toNat:ℤ),(c.toNat:ℤ)) (-(d.toNat:ℤ),(b.toNat:ℤ))=L.val.val
  rw [haN,hbN,hcN,hdN]
  exact hspan

noncomputable def representationBlackEquiv {n : ℕ} (hn : 0 < n) :
    Representation n ≃ q46 n :=
  Equiv.ofBijective representationBlack
    ⟨representationBlack_injective n,representationBlack_surjective hn⟩

lemma black_lattices_card {n : ℕ} (hn : 0 < n) :
    Nat.card (q46 n) = (q16 n).card := by
  rw [←Nat.card_congr (representationBlackEquiv hn),Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

noncomputable def blackWhiteEquiv (n : ℕ) : q46 n ≃ WhiteLattices n where
  toFun L := ⟨q7 L.val, (white_latticeReflect_iff L.val).mpr L.property⟩
  invFun L := ⟨q7 L.val, (black_latticeReflect_iff L.val).mpr L.property⟩
  left_inv L := by apply Subtype.ext; simp
  right_inv L := by apply Subtype.ext; simp

lemma white_lattices_card {n : ℕ} (hn : 0 < n) :
    Nat.card (WhiteLattices n) = (q16 n).card := by
  rw [←Nat.card_congr (blackWhiteEquiv n)]
  exact black_lattices_card hn

end A368207Lattice



namespace A368207Lattice

theorem card_two_predicates {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x} + Nat.card {x // Q x} + Nat.card {x // ¬P x ∧ ¬Q x} =
      Nat.card α + Nat.card {x // P x ∧ Q x} := by
  classical
  let := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  let s := Finset.univ.filter P
  let t := Finset.univ.filter Q
  have hi : s ∩ t = Finset.univ.filter (fun x => P x ∧ Q x) := by
    ext x
    simp [s,t]
  have hc : (s ∪ t)ᶜ = Finset.univ.filter (fun x => ¬P x ∧ ¬Q x) := by
    ext x
    simp [s,t]
  have h₁ := Finset.card_union_add_card_inter s t
  have h₂ := Finset.card_add_card_compl (s ∪ t)
  rw [hi] at h₁
  rw [hc] at h₂
  change s.card+t.card+(Finset.univ.filter (fun x => ¬P x ∧ ¬Q x)).card =
    Fintype.card α+(Finset.univ.filter (fun x => P x ∧ Q x)).card
  omega

theorem two_color_count {n : ℕ} (hn : 0 < n) :
    2*(q16 n).card + Nat.card {L : q1 n // ¬q19 L.val ∧ ¬q24 L.val} =
      ArithmeticFunction.sigma 1 n + Nat.card {L : q1 n // q19 L.val ∧ q24 L.val} := by
  let := lattice_finite hn
  have h := card_two_predicates (fun L : q1 n => q19 L.val) (fun L => q24 L.val)
  change Nat.card (q46 n)+Nat.card (WhiteLattices n)+
    Nat.card {L : q1 n // ¬q19 L.val ∧ ¬q24 L.val} =
    Nat.card (q1 n)+Nat.card {L : q1 n // q19 L.val ∧ q24 L.val} at h
  rw [black_lattices_card hn,white_lattices_card hn,lattice_card hn] at h
  omega

end A368207Lattice



namespace A368207Boundary

open Finset


def h (d e : ℕ) : ℕ := max 1 (2 * min d e - d)


def j (d e : ℕ) : ℕ :=
  if d < e then
    if e < 2 * d then 2 * (e - d - 1)
    else if e = 2 * d then 2 * d - 1
    else 2 * d
  else 0


def w (d e : ℕ) : ℕ :=
  if e ≤ 2 * d ∧ d < 2 * e then
    if d = e then 2 * d - 1
    else max 1 (2 * (2 * min d e - max d e))
  else 0

def q25 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, h d (n / d)

def missing (n : ℕ) : ℕ := ∑ d ∈ n.divisors, j d (n / d)

def q30 (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n),
    if d ^ 2 = n then 2 * d - 1
    else max 1 (2 * (2 * min d (n / d) - max d (n / d)))

theorem pair_balance (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    2 * h d e + 2 * h e d =
      2 + j d e + j e d + w d e + w e d := by
  unfold h j w
  split_ifs <;> omega

theorem sum_swap (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ d ∈ n.divisors, f d (n / d)) =
      ∑ d ∈ n.divisors, f (n / d) d := by
  exact (Nat.sum_divisorsAntidiagonal f).symm.trans
    (Nat.sum_divisorsAntidiagonal' f)

theorem weight_on_divisor (n d : ℕ) (hd : d ∈ n.divisors) :
    w d (n / d) =
      if n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n then
        if d ^ 2 = n then 2 * d - 1
        else max 1 (2 * (2 * min d (n / d) - max d (n / d)))
      else 0 := by
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h₁ : n / d ≤ 2 * d ↔ n ≤ 2 * d ^ 2 := by
    constructor <;> intro hh <;> nlinarith
  have h₂ : d < 2 * (n / d) ↔ d ^ 2 < 2 * n := by
    constructor <;> intro hh <;> nlinarith
  have h₃ : d = n / d ↔ d ^ 2 = n := by
    constructor
    · intro hh
      rw [← hmul, ← hh]
      simp [pow_two]
    · intro hh
      exact Nat.eq_of_mul_eq_mul_left hdpos (by nlinarith)
  simp only [w, h₁, h₂, h₃]

theorem sum_w_eq_correction (n : ℕ) :
    (∑ d ∈ n.divisors, w d (n / d)) = q30 n := by
  rw [q30, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun d hd => weight_on_divisor n d hd)


theorem boundary_identity (n : ℕ) :
    2 * q25 n = n.divisors.card + missing n + q30 n := by
  have hs :
      (∑ d ∈ n.divisors, (2 * h d (n / d) + 2 * h (n / d) d)) =
        ∑ d ∈ n.divisors,
          (2 + j d (n / d) + j (n / d) d + w d (n / d) + w (n / d) d) := by
    apply Finset.sum_congr rfl
    intro d hd
    exact pair_balance d (n / d) (Nat.pos_of_mem_divisors hd)
      (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hs
  rw [← sum_swap h n, ← sum_swap j n, ← sum_swap w n, sum_w_eq_correction] at hs
  change 2 * q25 n + 2 * q25 n =
    n.divisors.card * 2 + missing n + missing n + q30 n + q30 n at hs
  omega

def q6 (a b : ℕ) : Finset ℕ :=
  (Finset.range (min a b)).filter (fun t => t = 0 ∨ a - t < min a b)

theorem horizontalResidues_card (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (q6 a b).card = h a b := by
  have hmpos : 0 < min a b := Nat.lt_min.mpr ⟨ha, hb⟩
  have hmle : min a b ≤ a := min_le_left a b
  have heq : q6 a b = insert 0 (Finset.Ioo (a - min a b) (min a b)) := by
    ext t
    simp only [q6, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_Ioo]
    omega
  rw [heq, Finset.card_insert_of_notMem (by simp), Nat.card_Ioo]
  unfold h
  omega

def q9 (d e : ℕ) : Finset ℕ :=
  if d < e then
    if e < 2 * d then Finset.Ioo 0 (e - d) else Finset.range d
  else ∅

theorem diagonalResidues_card (d e : ℕ) (hd : 0 < d) :
    j d e + (if d < e ∧ e = 2 * d then 1 else 0) =
      2 * (q9 d e).card := by
  unfold j q9
  split_ifs <;> simp only [Nat.card_Ioo, Finset.card_range, Finset.card_empty,
    Nat.sub_zero] <;> omega

theorem q31 (d e t : ℕ) :
    t ∈ q9 d e ↔
      t < d ∧ d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d) := by
  unfold q9
  split_ifs <;> simp_all <;> omega

def diagonalCount (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, (q9 d (n / d)).card

def q32 (n : ℕ) : ℕ :=
  (n.divisors.filter (fun d => n = 2 * d ^ 2)).card

theorem diagonal_count_identity (n : ℕ) :
    2 * diagonalCount n = missing n + q32 n := by
  have hs :
      (∑ d ∈ n.divisors,
        (j d (n / d) + if d < n / d ∧ n / d = 2 * d then 1 else 0)) =
        ∑ d ∈ n.divisors, 2 * (q9 d (n / d)).card := by
    exact Finset.sum_congr rfl (fun d hd =>
      diagonalResidues_card d (n / d) (Nat.pos_of_mem_divisors hd))
  have hb : (∑ d ∈ n.divisors, if d < n / d ∧ n / d = 2 * d then 1 else 0) =
      q32 n := by
    rw [q32, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have hp : 0 < d := Nat.pos_of_mem_divisors hd
    have hm : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have heq : d < n / d ∧ n / d = 2 * d ↔ n = 2 * d ^ 2 := by
      constructor
      · rintro ⟨_, hh⟩
        rw [hh] at hm
        nlinarith
      · intro hh
        have he : n / d = 2 * d :=
          Nat.eq_of_mul_eq_mul_left hp (by nlinarith)
        exact ⟨by omega, he⟩
    simp only [heq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb] at hs
  exact hs.symm

end A368207Boundary



namespace A368207AxisCard

open A368207Lattice A368207Axes A368207Boundary

abbrev q26 (n : ℕ) :=
  Σ d : {d : ℕ // d ∈ n.divisors},
    {t : ℕ // t ∈ q6 d.val (n/d.val)}

def horizontalMap {n : ℕ} (x : q26 n) : q1 n :=
  ⟨q2 ((x.1.val:ℤ),0) (-(x.2.val:ℤ),(n/x.1.val:ℕ)),
    ((x.1.val:ℤ),0), (-(x.2.val:ℤ),(n/x.1.val:ℕ)), rfl, by
      simp only [q36,zero_mul,sub_zero]
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.1.property)⟩

theorem horizontalMap_spec {n : ℕ} (x : q26 n) :
    q10 (horizontalMap x).val := by
  have hm := x.2.property
  simp only [q6,Finset.mem_filter,Finset.mem_range] at hm
  refine ⟨(x.1.val:ℤ),(n/x.1.val:ℕ),(x.2.val:ℤ),by omega,by omega,by omega,?_,rfl⟩
  rcases hm.2 with h0 | h0
  · exact Or.inl (by exact_mod_cast h0)
  · exact Or.inr (by omega)

theorem horizontalMap_standard {n : ℕ} (x : q26 n) :
    q14 (x.1.val:ℤ) (n/x.1.val:ℕ) 0 (x.2.val:ℤ) := by
  have hm := x.2.property
  simp only [q6,Finset.mem_filter,Finset.mem_range] at hm
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem horizontalMap_injective {n : ℕ} : Function.Injective (@horizontalMap n) := by
  intro x y hxy
  have hs := congrArg Subtype.val hxy
  have hh := q47 (horizontalMap_standard x) (horizontalMap_standard y) hs
  have hd : x.1=y.1 := Subtype.ext (Int.natCast_inj.mp hh.1)
  cases x with
  | mk d t =>
    cases y with
    | mk e s =>
      dsimp at hd
      subst e
      have hts : t=s := Subtype.ext (Int.natCast_inj.mp hh.2.2.2)
      subst s
      rfl

theorem lattice_det_eq {n : ℕ} (L : q1 n) {u v : V}
    (hs : q2 u v=L.val) (hp : 0<q36 u v) : q36 u v=(n:ℤ) := by
  obtain ⟨U,W,hUW,hdet⟩ := L.property
  have hpos : 0≤q36 U W := by rw [hdet]; positivity
  exact (det_eq_of_span_eq (hs.trans hUW.symm) hp.le hpos).trans hdet

theorem horizontalMap_surjective {n : ℕ} (hn : 0<n) (L : q1 n)
    (hL : q10 L.val) : ∃ x : q26 n, horizontalMap x=L := by
  obtain ⟨a,b,d,hd,hda,hdb,hcond,hspan⟩ := hL
  have ha : 0<a := lt_of_le_of_lt hd hda
  have hb : 0<b := lt_of_le_of_lt hd hdb
  have hdet : q36 (a,0) (-d,b)=(n:ℤ) :=
    lattice_det_eq L hspan (by simpa [q36] using mul_pos ha hb)
  have hab : a*b=(n:ℤ) := by simpa [q36] using hdet
  let A := a.toNat
  let B := b.toNat
  let D := d.toNat
  have hA : (A:ℤ)=a := Int.toNat_of_nonneg ha.le
  have hB : (B:ℤ)=b := Int.toNat_of_nonneg hb.le
  have hD : (D:ℤ)=d := Int.toNat_of_nonneg hd
  have hAp : 0<A := by omega
  have hprod : A*B=n := by
    exact_mod_cast (show (A:ℤ)*(B:ℤ)=(n:ℤ) by rw [hA,hB]; exact hab)
  have hAm : A∈n.divisors := Nat.mem_divisors.mpr ⟨⟨B,hprod.symm⟩,hn.ne'⟩
  have hdiv : n/A=B := by rw [← hprod,Nat.mul_div_right _ hAp]
  have hres : D∈q6 A (n/A) := by
    rw [hdiv]
    simp only [q6,Finset.mem_filter,Finset.mem_range]
    omega
  refine ⟨⟨⟨A,hAm⟩,⟨D,hres⟩⟩,?_⟩
  apply Subtype.ext
  change q2 ((A:ℤ),0) (-(D:ℤ),(n/A:ℕ))=L.val
  rw [hdiv,hA,hB,hD]
  exact hspan

def horizontalTo {n : ℕ} (x : q26 n) :
    {L : q1 n // q10 L.val} := ⟨horizontalMap x,horizontalMap_spec x⟩

noncomputable def horizontalEquiv {n : ℕ} (hn : 0<n) :
    q26 n ≃ {L : q1 n // q10 L.val} :=
  Equiv.ofBijective horizontalTo ⟨by
    intro x y h
    exact horizontalMap_injective (congrArg Subtype.val h),by
    intro L
    obtain ⟨x,hx⟩ := horizontalMap_surjective hn L.val L.property
    exact ⟨x,Subtype.ext hx⟩⟩

theorem horizontal_card {n : ℕ} (hn : 0<n) :
    Nat.card {L : q1 n // q10 L.val}=q25 n := by
  classical
  rw [←Nat.card_congr (horizontalEquiv hn),Nat.card_eq_fintype_card]
  simp only [q26,Fintype.card_sigma,Fintype.card_coe]
  calc
    _ = ∑ d ∈ n.divisors, (q6 d (n/d)).card :=
      Finset.sum_coe_sort n.divisors (fun d => (q6 d (n/d)).card)
    _ = q25 n := by
      unfold q25
      apply Finset.sum_congr rfl
      intro d hd
      exact horizontalResidues_card d (n/d) (Nat.pos_of_mem_divisors hd)
        (q13 hn hd)

def rectangleMap {n : ℕ} (d : {d : ℕ // d∈n.divisors}) : q1 n :=
  ⟨q2 ((d.val:ℤ),0) (0,(n/d.val:ℕ)),
    ((d.val:ℤ),0), (0,(n/d.val:ℕ)), rfl, by
      simp only [q36,zero_mul,sub_zero]
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.property)⟩

theorem rectangleMap_spec {n : ℕ} (hn : 0<n) (d : {d : ℕ // d∈n.divisors}) :
    Rectangular (rectangleMap d).val := by
  refine ⟨(d.val:ℤ),(n/d.val:ℕ),?_,?_,rfl⟩
  · exact_mod_cast Nat.pos_of_mem_divisors d.property
  · exact_mod_cast q13 hn d.property

theorem rectangleMap_injective {n : ℕ} (hn : 0<n) :
    Function.Injective (@rectangleMap n) := by
  intro d e hde
  have hdp : (0:ℤ)<d.val := by exact_mod_cast Nat.pos_of_mem_divisors d.property
  have hep : (0:ℤ)<e.val := by exact_mod_cast Nat.pos_of_mem_divisors e.property
  have hdq : (0:ℤ)<(n/d.val:ℕ) := by exact_mod_cast q13 hn d.property
  have heq : (0:ℤ)<(n/e.val:ℕ) := by exact_mod_cast q13 hn e.property
  have hs := congrArg Subtype.val hde
  have hh := hnf_unique hdp hdq (by omega) hdp hep heq (by omega) hep hs
  exact Subtype.ext (Int.natCast_inj.mp hh.1)

theorem rectangleMap_surjective {n : ℕ} (hn : 0<n) (L : q1 n)
    (hL : Rectangular L.val) : ∃ d, rectangleMap d=L := by
  obtain ⟨a,b,ha,hb,hspan⟩ := hL
  have hdet : q36 (a,0) (0,b)=(n:ℤ) :=
    lattice_det_eq L hspan (by simpa [q36] using mul_pos ha hb)
  have hab : a*b=(n:ℤ) := by simpa [q36] using hdet
  let A := a.toNat
  let B := b.toNat
  have hA : (A:ℤ)=a := Int.toNat_of_nonneg ha.le
  have hB : (B:ℤ)=b := Int.toNat_of_nonneg hb.le
  have hAp : 0<A := by omega
  have hprod : A*B=n := by
    exact_mod_cast (show (A:ℤ)*(B:ℤ)=(n:ℤ) by rw [hA,hB]; exact hab)
  have hAm : A∈n.divisors := Nat.mem_divisors.mpr ⟨⟨B,hprod.symm⟩,hn.ne'⟩
  have hdiv : n/A=B := by rw [←hprod,Nat.mul_div_right _ hAp]
  refine ⟨⟨A,hAm⟩,?_⟩
  apply Subtype.ext
  change q2 ((A:ℤ),0) (0,(n/A:ℕ))=L.val
  rw [hdiv,hA,hB]
  exact hspan

noncomputable def rectangleEquiv {n : ℕ} (hn : 0<n) :
    {d : ℕ // d∈n.divisors} ≃ {L : q1 n // Rectangular L.val} :=
  Equiv.ofBijective (fun d => ⟨rectangleMap d,rectangleMap_spec hn d⟩) ⟨by
    intro d e h
    exact rectangleMap_injective hn (congrArg Subtype.val h),by
    intro L
    obtain ⟨d,hd⟩ := rectangleMap_surjective hn L.val L.property
    exact ⟨d,Subtype.ext hd⟩⟩

theorem rectangle_card {n : ℕ} (hn : 0<n) :
    Nat.card {L : q1 n // Rectangular L.val}=n.divisors.card := by
  rw [←Nat.card_congr (rectangleEquiv hn),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem card_predicate_union_inter {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {x // p x ∨ q x}+Nat.card {x // p x ∧ q x} =
      Nat.card {x // p x}+Nat.card {x // q x} := by
  classical
  let : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hu : Finset.univ.filter (fun x => p x ∨ q x) =
      Finset.univ.filter p ∪ Finset.univ.filter q := by ext x; simp
  have hi : Finset.univ.filter (fun x => p x ∧ q x) =
      Finset.univ.filter p ∩ Finset.univ.filter q := by ext x; simp
  rw [hu,hi]
  exact Finset.card_union_add_card_inter _ _

noncomputable def horizontalVerticalEquiv {n : ℕ} :
    {L : q1 n // q10 L.val} ≃ {L : q1 n // q27 L.val} :=
  Equiv.subtypeEquiv rotateMap (fun L => horizontal_rotateMap_iff L)

theorem vertical_card {n : ℕ} (hn : 0<n) :
    Nat.card {L : q1 n // q27 L.val}=q25 n := by
  rw [← Nat.card_congr (@horizontalVerticalEquiv n),horizontal_card hn]

theorem colored_intersection_card {n : ℕ} (hn : 0<n) :
    Nat.card {L : q1 n // q19 L.val ∧ q24 L.val}+n.divisors.card =
      2*q25 n := by
  let : Finite (q1 n) := lattice_finite hn
  have hc := card_predicate_union_inter
    (fun L : q1 n => q10 L.val) (fun L => q27 L.val)
  have hu : Nat.card {L : q1 n // q10 L.val ∨ q27 L.val} =
      Nat.card {L : q1 n // q19 L.val ∧ q24 L.val} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun L => (colored_intersection_iff L.val).symm))
  have hi : Nat.card {L : q1 n // q10 L.val ∧ q27 L.val} =
      Nat.card {L : q1 n // Rectangular L.val} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun L => axes_intersection_iff L.val))
  rw [hu,hi,rectangle_card hn,horizontal_card hn,vertical_card hn] at hc
  omega

end A368207AxisCard



namespace A368207Lattice

theorem q45 {L : Set V} {u v : V} {a c : ℤ}
    (hs : q2 u v = L) (hn : 0 < q36 u v)
    (hm : q4 L (a,c)) (hc : 0 ≤ c) (hca : c < a) :
    ∃ b d : ℤ, q14 a b c d ∧ q2 (a,c) (-d,b) = L ∧
      q36 (a,c) (-d,b) = q36 u v := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  obtain ⟨z,hzs,hzd⟩ := extend_minimal hs hm
  let k := (-z.1) / a
  let d := (-z.1) % a
  let b := k*c+z.2
  have hd : 0 ≤ d := Int.emod_nonneg _ (ne_of_gt ha)
  have hda : d < a := Int.emod_lt_of_pos _ ha
  have hcol : q42 (a,c) z k 1 = (-d,b) := by
    have hdiv := Int.ediv_mul_add_emod (-z.1) a
    apply Prod.ext
    · dsimp [q42,k,d]
      nlinarith only [hdiv]
    · simp [q42,b]
  have hspan : q2 (a,c) (-d,b) = L := by
    have hh := q37 (a,c) z 1 0 k 1 (by ring)
    rw [lin_one_zero,hcol] at hh
    exact hh.trans hzs
  have hdet : q36 (a,c) (-d,b) = q36 u v := by
    have hh := det_lin (a,c) z 1 0 k 1
    rw [lin_one_zero,hcol] at hh
    simpa only [one_mul,zero_mul,sub_zero,hzd] using hh
  have hz0 : (-d,b) ≠ ((0,0):V) := by
    intro h
    have hh := hn
    rw [← hdet,h] at hh
    simp [q36] at hh
  have hnorm := minimal_norm_le hm (hspan ▸ q11 (a,c) (-d,b)) hz0
  have hab : a ≤ |b| := by
    simp only [abs_of_nonneg ha.le,abs_of_nonneg hc,abs_neg,abs_of_nonneg hd,
      max_eq_left hca.le] at hnorm
    exact (le_max_iff.mp hnorm).resolve_left (not_le.mpr hda)
  have hba : a ≤ b := by
    by_cases hb : 0 ≤ b
    · simpa only [abs_of_nonneg hb] using hab
    · have hb' : b ≤ -a := by rw [abs_of_nonpos (le_of_not_ge hb)] at hab; omega
      have hprod₁ := mul_le_mul_of_nonneg_left hda.le hc
      have hprod₂ := mul_lt_mul_of_pos_right hca ha
      have hprod₃ := mul_le_mul_of_nonneg_left hb' ha.le
      have hpos : 0 < a*b+c*d := by
        have hh : 0 < q36 (a,c) (-d,b) := by rw [hdet]; exact hn
        simpa [q36] using hh
      nlinarith only [hprod₁,hprod₂,hprod₃,hpos]
  exact ⟨b,d,⟨hc,hd,hca,hda,lt_of_lt_of_le hca hba,lt_of_lt_of_le hda hba⟩,
    hspan,hdet⟩

theorem colored_of_minimal_right {L : Set V} {u v : V} {a c : ℤ}
    (hs : q2 u v = L) (hn : 0 < q36 u v)
    (hm : q4 L (a,c)) (hac : |c| < a) : q19 L ∨ q24 L := by
  by_cases hc : 0 ≤ c
  · obtain ⟨b,d,hstd,hsp,_⟩ := q45 hs hn hm hc
      (by simpa only [abs_of_nonneg hc] using hac)
    exact Or.inl ⟨a,b,c,d,hstd,hsp⟩
  · have hm' : q4 (q3 '' L) (a,-c) := minimal_reflect hm
    have hbs := reflect_basis hs
    have hpos : 0 < q36 (q3 v) (q3 u) := by rw [hbs.2]; exact hn
    obtain ⟨b,d,hstd,hsp,_⟩ := q45 hbs.1 hpos hm'
      (by omega) (by simpa only [abs_of_neg (lt_of_not_ge hc)] using hac)
    have hb : q19 (q3 '' L) := ⟨a,b,-c,d,hstd,hsp⟩
    exact Or.inr (by simpa only [image_reflect_reflect] using black_reflect hb)

theorem q40 {L : Set V} {u v w : V}
    (hs : q2 u v = L) (hn : 0 < q36 u v) (hm : q4 L w)
    (hh : w.2.natAbs < w.1.natAbs) : q19 L ∨ q24 L := by
  rcases w with ⟨a,c⟩
  have habs : |c| < |a| := by
    have h := Int.ofNat_lt.mpr hh
    simpa only [Int.natCast_natAbs] using h
  by_cases ha : 0 ≤ a
  · exact colored_of_minimal_right hs hn hm
      (by simpa only [abs_of_nonneg ha] using habs)
  · have hm' : q4 L (-a,-c) := minimal_negV hs hm
    exact colored_of_minimal_right hs hn hm'
      (by simpa only [abs_neg,abs_of_neg (lt_of_not_ge ha)] using habs)

theorem colored_of_minimal_not_diagonal {L : Set V} {u v w : V}
    (hs : q2 u v = L) (hn : 0 < q36 u v) (hm : q4 L w)
    (hd : ¬ Diagonal w) : q19 L ∨ q24 L := by
  by_cases hh : w.2.natAbs < w.1.natAbs
  · exact q40 hs hn hm hh
  · have hv : w.1.natAbs < w.2.natAbs := by unfold Diagonal at hd; omega
    have hbs := swapV_basis hs
    have hpos : 0 < q36 (q44 v) (q44 u) := by rw [hbs.2]; exact hn
    have hc := q40 hbs.1 hpos (minimal_swapV hm)
      (show (q44 w).2.natAbs < (q44 w).1.natAbs from hv)
    rcases hc with hb | hw
    · exact Or.inr (by simpa only [image_swapV_swapV] using black_swapV hb)
    · exact Or.inl (by simpa only [image_swapV_swapV] using white_swapV hw)

end A368207Lattice



namespace A368207Lattice

theorem coefficients_zero_of_rectangle {a b c d k l : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : -a < k*a-l*d ∧ k*a-l*d < a)
    (hy : -b < k*c+l*b ∧ k*c+l*b < b) : k=0 ∧ l=0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hka := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) ha.le
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hlb := mul_le_mul_of_nonneg_right (show l ≤ -1 by omega) hb.le
      have hkc := mul_nonpos_of_nonpos_of_nonneg hk.le hc
      nlinarith only [hy.1,hlb,hkc]
    · simp only [zero_mul,sub_zero] at hx
      nlinarith only [hx.1,hka]
    · have hld := mul_nonneg hl.le hd
      nlinarith only [hx.1,hka,hld]
  · rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hlb := mul_le_mul_of_nonneg_right (show l ≤ -1 by omega) hb.le
      simp only [zero_mul,zero_add] at hy
      nlinarith only [hy.1,hlb]
    · exact ⟨rfl,rfl⟩
    · have hlb := mul_le_mul_of_nonneg_right (show 1 ≤ l by omega) hb.le
      simp only [zero_mul,zero_add] at hy
      nlinarith only [hy.2,hlb]
  · have hka := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) ha.le
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hld := mul_nonpos_of_nonpos_of_nonneg hl.le hd
      nlinarith only [hx.2,hka,hld]
    · simp only [zero_mul,sub_zero] at hx
      nlinarith only [hx.2,hka]
    · have hlb := mul_le_mul_of_nonneg_right (show 1 ≤ l by omega) hb.le
      have hkc := mul_nonneg hk.le hc
      nlinarith only [hy.2,hlb,hkc]

theorem standard_norm_lower {a b c d : ℤ} (h : q14 a b c d)
    {w : V} (hw : w ∈ q2 (a,c) (-d,b)) (hw0 : w ≠ (0,0)) :
    min a b ≤ max |w.1| |w.2| := by
  by_contra hh
  have hs : max |w.1| |w.2| < min a b := lt_of_not_ge hh
  have hxa : |w.1| < a := lt_of_le_of_lt (le_max_left _ _) (hs.trans_le (min_le_left _ _))
  have hyb : |w.2| < b := lt_of_le_of_lt (le_max_right _ _) (hs.trans_le (min_le_right _ _))
  obtain ⟨k,l,rfl⟩ := hw
  have hc := h.1
  have hd := h.2.1
  have ha : 0<a := lt_of_le_of_lt hc h.2.2.1
  have hb : 0<b := lt_of_le_of_lt hc h.2.2.2.2.1
  have hzero := coefficients_zero_of_rectangle (k:=k) (l:=l) ha hb hc hd
    (by simpa only [q42,mul_neg,sub_eq_add_neg] using abs_lt.mp hxa)
    (by simpa only [q42] using abs_lt.mp hyb)
  apply hw0
  simp [q42,hzero.1,hzero.2]

theorem q41 {L : Set V} (h : q19 L) :
    ∃ w, q4 L w ∧ ¬ Diagonal w := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  have hc := hs.1
  have hd := hs.2.1
  have hca := hs.2.2.1
  have hdb := hs.2.2.2.2.2
  have ha : 0<a := lt_of_le_of_lt hc hca
  have hb : 0<b := lt_of_le_of_lt hd hdb
  by_cases hab : a≤b
  · have hu0 : (a,c) ≠ ((0,0):V) := by
      intro he; have := congrArg Prod.fst he; simp only at this; omega
    refine ⟨(a,c),⟨hspan ▸ q18 _ _,hu0,?_⟩,?_⟩
    · intro z hz hz0
      have hn := standard_norm_lower hs (hspan.symm ▸ hz) hz0
      apply Int.ofNat_le.mp
      rw [height_cast,height_cast]
      simpa only [abs_of_nonneg ha.le,abs_of_nonneg hc,max_eq_left hca.le,min_eq_left hab] using hn
    · change a.natAbs ≠ c.natAbs
      intro he
      have := (Int.natAbs_inj_of_nonneg_of_nonneg ha.le hc).mp he
      omega
  · have hba : b≤a := by omega
    have hv0 : (-d,b) ≠ ((0,0):V) := by
      intro he; have := congrArg Prod.snd he; simp only at this; omega
    refine ⟨(-d,b),⟨hspan ▸ q11 _ _,hv0,?_⟩,?_⟩
    · intro z hz hz0
      have hn := standard_norm_lower hs (hspan.symm ▸ hz) hz0
      apply Int.ofNat_le.mp
      rw [height_cast,height_cast]
      simpa only [abs_neg,abs_of_nonneg hb.le,abs_of_nonneg hd,max_eq_right hdb.le,min_eq_right hba] using hn
    · change (-d).natAbs ≠ b.natAbs
      rw [Int.natAbs_neg]
      intro he
      have := (Int.natAbs_inj_of_nonneg_of_nonneg hd hb.le).mp he
      omega

theorem white_has_nondiagonal_minimal {L : Set V} (h : q24 L) :
    ∃ w, q4 L w ∧ ¬ Diagonal w := by
  obtain ⟨w,hm,hd⟩ := q41 (white_reflect h)
  refine ⟨q3 w,?_,?_⟩
  · simpa only [image_reflect_reflect] using minimal_reflect hm
  · simpa only [Diagonal,q3,Int.natAbs_neg] using hd

theorem q15 {L : Set V} {u v : V}
    (hs : q2 u v = L) (hn : 0 < q36 u v) :
    (¬ q19 L ∧ ¬ q24 L) ↔ ∀ w, q4 L w → Diagonal w := by
  constructor
  · intro h w hw
    by_contra hd
    exact (colored_of_minimal_not_diagonal hs hn hw hd).elim h.1 h.2
  · intro h
    constructor
    · intro hb
      obtain ⟨w,hw,hd⟩ := q41 hb
      exact hd (h w hw)
    · intro hw
      obtain ⟨w,hm,hd⟩ := white_has_nondiagonal_minimal hw
      exact hd (h w hm)

end A368207Lattice



namespace A368207Lattice

theorem square_coefficients
    (d e t k l : ℤ) (hd : 0 < d) (hde : d < e)
    (ht0 : 0 ≤ t) (htd : t < d)
    (hzero : t = 0 → 2 * d ≤ e) (hpos : 0 < t → t < e - d)
    (hxlo : -d ≤ k * d - l * t) (hxhi : k * d - l * t ≤ d)
    (hylo : -d ≤ k * d + l * (e - t)) (hyhi : k * d + l * (e - t) ≤ d) :
    (k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 0) ∨ (k = -1 ∧ l = 0) ∨
      (t = 0 ∧ e = 2 * d ∧ ((k = -1 ∧ l = 1) ∨ (k = 1 ∧ l = -1))) := by
  have he : 0 < e := lt_trans hd hde
  have hl : -1 ≤ l ∧ l ≤ 1 := by
    constructor
    · by_contra hh
      have hp := mul_nonneg (show 0 ≤ -l - 2 by omega) he.le
      nlinarith
    · by_contra hh
      have hp := mul_nonneg (show 0 ≤ l - 2 by omega) he.le
      nlinarith
  obtain ⟨hl₁, hl₂⟩ := hl
  interval_cases l
  · have hk : 0 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ -k - 1 by omega) hd.le
        nlinarith
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ k - 2 by omega) hd.le
        nlinarith
    obtain ⟨hk₁, hk₂⟩ := hk
    interval_cases k
    · have ht : 0 < t := by nlinarith
      have hp := hpos ht
      nlinarith
    · have ht : t = 0 := by nlinarith
      have heq : e = 2 * d := by have hz := hzero ht; nlinarith
      exact Or.inr (Or.inr (Or.inr ⟨ht, heq, Or.inr ⟨rfl, rfl⟩⟩))
  · have hk : -1 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ -k - 2 by omega) hd.le
        nlinarith
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ k - 2 by omega) hd.le
        nlinarith
    obtain ⟨hk₁, hk₂⟩ := hk
    interval_cases k
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · have hk : -1 ≤ k ∧ k ≤ 0 := by
      constructor
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ -k - 2 by omega) hd.le
        nlinarith
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ k - 1 by omega) hd.le
        nlinarith
    obtain ⟨hk₁, hk₂⟩ := hk
    interval_cases k
    · have ht : t = 0 := by nlinarith
      have heq : e = 2 * d := by have hz := hzero ht; nlinarith
      exact Or.inr (Or.inr (Or.inr ⟨ht, heq, Or.inl ⟨rfl, rfl⟩⟩))
    · have ht : 0 < t := by nlinarith
      have hp := hpos ht
      nlinarith

theorem q28 (v : V) (d : ℤ) (hd : 0 ≤ d) :
    q5 v ≤ d.natAbs ↔
      -d ≤ v.1 ∧ v.1 ≤ d ∧ -d ≤ v.2 ∧ v.2 ≤ d := by
  simp only [q5, max_le_iff]
  have h₁ : v.1.natAbs ≤ d.natAbs ↔ -d ≤ v.1 ∧ v.1 ≤ d := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg hd, abs_le]
  have h₂ : v.2.natAbs ≤ d.natAbs ↔ -d ≤ v.2 ∧ v.2 ≤ d := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg hd, abs_le]
  rw [h₁, h₂]
  tauto

theorem q35
    (d e t : ℤ) (hd : 0 < d) (hde : d < e)
    (ht0 : 0 ≤ t) (htd : t < d)
    (hzero : t = 0 → 2 * d ≤ e) (hpos : 0 < t → t < e - d)
    (v : V) (hv : v ∈ q2 (d, d) (-t, e - t)) (hb : q5 v ≤ d.natAbs) :
    v = (0, 0) ∨ v = (d, d) ∨ v = (-d, -d) ∨
      (t = 0 ∧ e = 2 * d ∧ (v = (d, -d) ∨ v = (-d, d))) := by
  obtain ⟨k, l, rfl⟩ := hv
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ := (q28 _ d hd.le).mp hb
  simp only [q42] at hxlo hxhi hylo hyhi
  have hxy : k * d + l * -t = k * d - l * t := by ring
  rw [hxy] at hxlo hxhi
  rcases square_coefficients d e t k l hd hde ht0 htd hzero hpos hxlo hxhi hylo hyhi
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hc⟩
  · simp [q42]
  · simp [q42]
  · simp [q42]
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ?_⟩))
      apply Prod.ext <;> dsimp [q42] <;> ring
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ?_⟩))
      apply Prod.ext <;> dsimp [q42] <;> ring

theorem q39
    {L : Set V} {d : ℤ} (hm : q4 L (d, d))
    {v : V} (hv : v ∈ L) (hne : v ≠ (0, 0)) (hle : q5 v ≤ d.natAbs) :
    q4 L v := by
  refine ⟨hv, hne, ?_⟩
  intro z hz hzne
  exact hle.trans (by simpa [q5] using hm.2.2 z hz hzne)

theorem q8 (d e t : ℤ)
    (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d) :
    (q4 (q2 (d, d) (-t, e - t)) (d, d) ∧
      ∀ v, q4 (q2 (d, d) (-t, e - t)) v → Diagonal v) ↔
      (d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d)) := by
  constructor
  · rintro ⟨hm, hall⟩
    have full_coords (v : V) (hv : v ∈ q2 (d, d) (-t, e - t))
        (hne : v ≠ (0, 0)) (hle : q5 v ≤ d.natAbs) :
        d.natAbs ≤ v.1.natAbs ∧ d.natAbs ≤ v.2.natAbs := by
      have hvmin := q39 hm hv hne hle
      have heq := hall v hvmin
      change v.1.natAbs = v.2.natAbs at heq
      have hb : d.natAbs ≤ q5 v := by simpa [q5] using hm.2.2 v hv hne
      simp only [q5, heq, max_self] at hb
      exact ⟨by simpa [heq] using hb, hb⟩
    have hvne : (-t, e - t) ≠ (0, 0) := by
      intro hz
      have hx := congrArg Prod.fst hz
      have hy := congrArg Prod.snd hz
      dsimp at hx hy
      omega
    have htAbs : t.natAbs < d.natAbs :=
      Int.natAbs_lt_natAbs_of_nonneg_of_lt ht0 htd
    have hde : d < e := by
      by_contra hh
      have hb : q5 (-t, e - t) ≤ d.natAbs :=
        (q28 _ d hd.le).mpr (by dsimp; omega)
      have hf := (full_coords (-t, e - t) (q11 _ _) hvne hb).1
      simp only [Int.natAbs_neg] at hf
      omega
    refine ⟨hde, ?_, ?_⟩
    · intro hz
      by_contra hh
      let v : V := (-d, e - d)
      have hv : v ∈ q2 (d, d) (-t, e - t) := by
        refine ⟨-1, 1, ?_⟩
        apply Prod.ext <;> dsimp [v, q42] <;> rw [hz] <;> ring
      have hne : v ≠ (0, 0) := by
        intro hv0
        have hx := congrArg Prod.fst hv0
        dsimp [v] at hx
        omega
      have hb : q5 v ≤ d.natAbs :=
        (q28 _ d hd.le).mpr (by dsimp [v]; omega)
      have hf := (full_coords v hv hne hb).2
      have hlt : (e - d).natAbs < d.natAbs :=
        Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
      dsimp [v] at hf
      omega
    · intro htpos
      by_contra hh
      have hb : q5 (-t, e - t) ≤ d.natAbs :=
        (q28 _ d hd.le).mpr (by dsimp; omega)
      have hf := (full_coords (-t, e - t) (q11 _ _) hvne hb).1
      simp only [Int.natAbs_neg] at hf
      omega
  · rintro ⟨hde, hz, hp⟩
    have hdne : (d, d) ≠ (0, 0) := by
      intro hh
      have hx := congrArg Prod.fst hh
      dsimp at hx
      omega
    have hm : q4 (q2 (d, d) (-t, e - t)) (d, d) := by
      refine ⟨q18 _ _, hdne, ?_⟩
      intro v hv hne
      change max d.natAbs d.natAbs ≤ q5 v
      rw [max_self]
      by_cases hb : d.natAbs ≤ q5 v
      · exact hb
      have hsq := q35 d e t hd hde ht0 htd hz hp v hv
        (by omega : q5 v ≤ d.natAbs)
      rcases hsq with hv0 | rfl | rfl | ⟨_, _, rfl | rfl⟩
      · exact (hne hv0).elim
      all_goals simp [q5]
    refine ⟨hm, ?_⟩
    intro v hv
    have hb : q5 v ≤ d.natAbs := by
      simpa [q5] using hv.2.2 (d, d) (q18 _ _) hdne
    rcases q35 d e t hd hde ht0 htd hz hp v hv.1 hb
      with rfl | rfl | rfl | ⟨_, _, rfl | rfl⟩ <;> simp [Diagonal]

theorem negative_diagonal_minimum_iff (d e t : ℤ)
    (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d)
    (hc : d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d)) :
    q4 (q2 (d, d) (-t, e - t)) (-d, d) ↔ t = 0 ∧ e = 2 * d := by
  have hm := ((q8 d e t hd he ht0 htd).mpr hc).1
  constructor
  · intro hv
    have hs := q35 d e t hd hc.1 ht0 htd hc.2.1 hc.2.2
      (-d, d) hv.1 (by simp [q5])
    rcases hs with h | h | h | h
    · have hh := congrArg Prod.snd h
      dsimp at hh
      omega
    · have hh := congrArg Prod.fst h
      dsimp at hh
      omega
    · have hh := congrArg Prod.snd h
      dsimp at hh
      omega
    · exact ⟨h.1, h.2.1⟩
  · rintro ⟨rfl, rfl⟩
    apply q39 hm
    · refine ⟨-1, 1, ?_⟩
      apply Prod.ext <;> dsimp [q42] <;> ring
    · intro hh
      have hx := congrArg Prod.snd hh
      dsimp at hx
      omega
    · simp [q5]

theorem diag_axis_mem_iff (d e t x : ℤ) (he : 0 < e) :
    (x, x) ∈ q2 (d, d) (-t, e - t) ↔ d ∣ x := by
  constructor
  · rintro ⟨k, l, hxy⟩
    have hx := congrArg Prod.fst hxy
    have hy := congrArg Prod.snd hxy
    dsimp [q42] at hx hy
    have hl : l * e = 0 := by nlinarith
    have hl0 : l = 0 := (mul_eq_zero.mp hl).resolve_right (ne_of_gt he)
    refine ⟨k, ?_⟩
    rw [hl0] at hx
    nlinarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, 0, ?_⟩
    apply Prod.ext <;> dsimp [q42] <;> ring

theorem diag_difference_dvd (d e t : ℤ) (v : V)
    (hv : v ∈ q2 (d, d) (-t, e - t)) : e ∣ v.2 - v.1 := by
  obtain ⟨k, l, rfl⟩ := hv
  refine ⟨l, ?_⟩
  dsimp [q42]
  ring


theorem diag_span_injective (d e t D E T : ℤ)
    (hd : 0 < d) (he : 0 < e) (hD : 0 < D) (hE : 0 < E)
    (ht0 : 0 ≤ t) (htd : t < d) (hT0 : 0 ≤ T) (hTD : T < D)
    (hs : q2 (d, d) (-t, e - t) = q2 (D, D) (-T, E - T)) :
    d = D ∧ e = E ∧ t = T := by
  have hdD : d ∣ D := (diag_axis_mem_iff d e t D he).mp (by
    rw [hs]
    exact q18 _ _)
  have hDd : D ∣ d := (diag_axis_mem_iff D E T d hE).mp (by
    rw [← hs]
    exact q18 _ _)
  have heE : e ∣ E := by
    have hv : (-T, E - T) ∈ q2 (d, d) (-t, e - t) := by
      rw [hs]
      exact q11 _ _
    simpa using diag_difference_dvd d e t (-T, E - T) hv
  have hEe : E ∣ e := by
    have hv : (-t, e - t) ∈ q2 (D, D) (-T, E - T) := by
      rw [← hs]
      exact q11 _ _
    simpa using diag_difference_dvd D E T (-t, e - t) hv
  have hd_eq := Int.dvd_antisymm hd.le hD.le hdD hDd
  have he_eq := Int.dvd_antisymm he.le hE.le heE hEe
  subst D
  subst E
  have hv : (-T, e - T) ∈ q2 (d, d) (-t, e - t) := by
    rw [hs]
    exact q11 _ _
  obtain ⟨k, l, hxy⟩ := hv
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  dsimp [q42] at hx hy
  have hl : l = 1 := mul_right_cancel₀ (ne_of_gt he) (by nlinarith : l * e = 1 * e)
  rw [hl] at hx hy
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hp := mul_nonneg (show 0 ≤ -k - 1 by omega) hd.le
      nlinarith
    · exact hk
    · have hp := mul_nonneg (show 0 ≤ k - 1 by omega) hd.le
      nlinarith
  exact ⟨rfl, rfl, by nlinarith⟩

end A368207Lattice



namespace A368207Lattice

theorem diagonal_basis_of_minimal {L : Set V} {u v : V} {d : ℤ}
    (hs : q2 u v = L) (hn : 0 < q36 u v) (hd : 0 < d)
    (hm : q4 L (d,d)) :
    ∃ e t : ℤ, 0 < e ∧ 0 ≤ t ∧ t < d ∧ d*e = q36 u v ∧
      q2 (d,d) (-t,e-t) = L := by
  obtain ⟨z,hzs,hzd⟩ := extend_minimal hs hm
  let k := (-z.1)/d
  let t := (-z.1)%d
  let e := z.2-z.1
  have ht : 0 ≤ t := Int.emod_nonneg _ hd.ne'
  have htd : t < d := Int.emod_lt_of_pos _ hd
  have hde : d*e = q36 u v := by
    dsimp [e]
    simpa only [q36,mul_sub] using hzd
  have he : 0 < e := by nlinarith only [hde,hd,hn]
  have hcol : q42 (d,d) z k 1 = (-t,e-t) := by
    have hdiv := Int.ediv_mul_add_emod (-z.1) d
    apply Prod.ext <;> dsimp [q42,k,t,e] <;> nlinarith only [hdiv]
  have hsp : q2 (d,d) (-t,e-t) = L := by
    have hh := q37 (d,d) z 1 0 k 1 (by ring)
    rw [lin_one_zero,hcol] at hh
    exact hh.trans hzs
  exact ⟨e,t,he,ht,htd,hde,hsp⟩

theorem diagonal_minimal_orientation {L : Set V} {u v w : V}
    (hs : q2 u v = L) (hm : q4 L w) (hw : Diagonal w) :
    ∃ d : ℤ, 0 < d ∧ (q4 L (d,d) ∨ q4 L (-d,d)) := by
  rcases w with ⟨x,y⟩
  change x.natAbs = y.natAbs at hw
  have hxy : |x| = |y| := by
    have hh := congrArg (fun z : ℕ => (z:ℤ)) hw
    simpa only [Int.natCast_natAbs] using hh
  have hy0 : y ≠ 0 := by
    intro hy
    have hx : x=0 := by simpa only [hy,abs_zero,abs_eq_zero] using hxy
    exact hm.2.1 (by simp [hx,hy])
  have hy : 0 < |y| := abs_pos.mpr hy0
  refine ⟨|y|,hy,?_⟩
  have hm' : q4 L (negV (x,y)) := minimal_negV hs hm
  by_cases hx : 0≤x
  · by_cases hy' : 0≤y
    · have he : x=y := by simpa only [abs_of_nonneg hx,abs_of_nonneg hy'] using hxy
      left
      simpa only [he,abs_of_nonneg hy'] using hm
    · have he : x = -y := by simpa only [abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy')] using hxy
      right
      simpa only [negV,he,abs_of_neg (lt_of_not_ge hy'),neg_neg] using hm'
  · by_cases hy' : 0≤y
    · have he : -x = y := by simpa only [abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy'] using hxy
      right
      have hxe : x = -y := by omega
      simpa only [hxe,abs_of_nonneg hy'] using hm
    · have he : x=y := by simpa only [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy'),neg_inj] using hxy
      left
      simpa only [negV,he,abs_of_neg (lt_of_not_ge hy')] using hm'

theorem minimal_height_eq {L : Set V} {w z : V}
    (hw : q4 L w) (hz : q4 L z) : q5 w = q5 z :=
  le_antisymm (hw.2.2 z hz.1 hz.2.1) (hz.2.2 w hw.1 hw.2.1)

theorem diagonal_minimum_radius_unique {L : Set V} {d D : ℤ}
    (hd : 0 < d) (hD : 0 < D)
    (hm : q4 L (d,d)) (hM : q4 L (-D,D)) : d=D := by
  have hh := minimal_height_eq hm hM
  have he : d.natAbs=D.natAbs := by simpa [q5] using hh
  exact (Int.natAbs_inj_of_nonneg_of_nonneg hd.le hD.le).mp he

theorem missing_reflect {L : Set V} (hm : ¬q19 L ∧ ¬q24 L) :
    ¬q19 (q3 '' L) ∧ ¬q24 (q3 '' L) := by
  constructor
  · intro h
    exact hm.2 (by simpa only [image_reflect_reflect] using black_reflect h)
  · intro h
    exact hm.1 (by simpa only [image_reflect_reflect] using white_reflect h)

theorem q50 {L : Set V} {u v : V} {d : ℤ}
    (hs : q2 u v = L) (hn : 0 < q36 u v) (hd : 0 < d)
    (hm : q4 L (d,d)) (hmiss : ¬q19 L ∧ ¬q24 L) :
    ∃ e t : ℤ, 0 < e ∧ 0 ≤ t ∧ t < d ∧ d*e = q36 u v ∧
      (d < e ∧ (t=0 → 2*d≤e) ∧ (0<t → t<e-d)) ∧
      q2 (d,d) (-t,e-t) = L := by
  obtain ⟨e,t,he,ht0,htd,hde,hsp⟩ := diagonal_basis_of_minimal hs hn hd hm
  have hall := (q15 hs hn).mp hmiss
  have hg := (q8 d e t hd he ht0 htd).mp
    ⟨by simpa only [hsp] using hm,by simpa only [hsp] using hall⟩
  exact ⟨e,t,he,ht0,htd,hde,hg,hsp⟩

theorem good_diagonal_missing (d e t : ℤ)
    (hd : 0<d) (he : 0<e) (ht0 : 0≤t) (htd : t<d)
    (hg : d<e ∧ (t=0 → 2*d≤e) ∧ (0<t → t<e-d)) :
    ¬q19 (q2 (d,d) (-t,e-t)) ∧ ¬q24 (q2 (d,d) (-t,e-t)) := by
  have hp : 0 < q36 (d,d) (-t,e-t) := by
    have hh := mul_pos hd he
    dsimp [q36]
    nlinarith only [hh]
  exact (q15 rfl hp).mpr
    ((q8 d e t hd he ht0 htd).mpr hg).2

theorem missing_diagonal_parameters {L : Set V} {u v : V}
    (hs : q2 u v = L) (hn : 0 < q36 u v) (hmiss : ¬q19 L ∧ ¬q24 L) :
    ∃ d e t : ℤ, 0<d ∧ 0<e ∧ 0≤t ∧ t<d ∧ d*e=q36 u v ∧
      (d<e ∧ (t=0 → 2*d≤e) ∧ (0<t → t<e-d)) ∧
      (q2 (d,d) (-t,e-t)=L ∨ q3 '' q2 (d,d) (-t,e-t)=L) := by
  obtain ⟨w,hm⟩ := exists_minimal hs hn.ne'
  have hall := (q15 hs hn).mp hmiss
  obtain ⟨d,hd,hpos | hneg⟩ := diagonal_minimal_orientation hs hm (hall w hm)
  · obtain ⟨e,t,he,ht0,htd,hde,hg,hsp⟩ := q50 hs hn hd hpos hmiss
    exact ⟨d,e,t,hd,he,ht0,htd,hde,hg,Or.inl hsp⟩
  · have hbs := reflect_basis hs
    have hn' : 0<q36 (q3 v) (q3 u) := by rw [hbs.2]; exact hn
    have hm' : q4 (q3 '' L) (d,d) := by
      have hh := minimal_reflect (minimal_negV hs hneg)
      simpa only [q3,negV,neg_neg] using hh
    obtain ⟨e,t,he,ht0,htd,hde,hg,hsp⟩ :=
      q50 hbs.1 hn' hd hm' (missing_reflect hmiss)
    refine ⟨d,e,t,hd,he,ht0,htd,hde.trans hbs.2,hg,Or.inr ?_⟩
    rw [hsp,image_reflect_reflect]

end A368207Lattice





namespace A368207Lattice

open Finset A368207Boundary

abbrev q12 (n : ℕ) :=
  Σ d : {d : ℕ // d ∈ n.divisors},
    {t : ℕ // t ∈ q9 d.val (n / d.val)}

def q23 {n : ℕ} (x : q12 n) : q1 n :=
  ⟨q2 ((x.1.val : ℤ), (x.1.val : ℤ))
      (-(x.2.val : ℤ), (n / x.1.val : ℕ) - (x.2.val : ℤ)),
    ((x.1.val : ℤ), (x.1.val : ℤ)),
    (-(x.2.val : ℤ), (n / x.1.val : ℕ) - (x.2.val : ℤ)), rfl, by
      have hm : (x.1.val : ℤ) * (n / x.1.val : ℕ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.1.property)
      simp only [Int.natCast_ediv] at hm
      dsimp [q36]
      nlinarith only [hm]⟩

theorem q22 {n : ℕ} (x : q12 n) :
    0 < (x.1.val : ℤ) ∧ 0 < ((n / x.1.val : ℕ) : ℤ) ∧
      0 ≤ (x.2.val : ℤ) ∧ (x.2.val : ℤ) < (x.1.val : ℤ) ∧
      ((x.1.val : ℤ) < (n / x.1.val : ℕ) ∧
        ((x.2.val : ℤ) = 0 → 2 * (x.1.val : ℤ) ≤ (n / x.1.val : ℕ)) ∧
        (0 < (x.2.val : ℤ) → (x.2.val : ℤ) < (n / x.1.val : ℕ) - (x.1.val : ℤ))) := by
  have hd := Nat.pos_of_mem_divisors x.1.property
  obtain ⟨ht, hde, hz, hp⟩ := (q31 _ _ _).mp x.2.property
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro h
    have hh := hz (by omega)
    omega
  · intro h
    have hh := hp (by omega)
    omega

theorem q48 (n : ℕ) : Function.Injective (@q23 n) := by
  intro x y hxy
  obtain ⟨hxd, hxe, hxt0, hxtd, hxg⟩ := q22 x
  obtain ⟨hyd, hye, hyt0, hytd, hyg⟩ := q22 y
  have hs := congrArg Subtype.val hxy
  have hh := diag_span_injective _ _ _ _ _ _ hxd hxe hyd hye hxt0 hxtd hyt0 hytd hs
  have hd : x.1 = y.1 := Subtype.ext (Int.natCast_inj.mp hh.1)
  cases x with
  | mk d t =>
    cases y with
    | mk e s =>
      dsimp at hd
      subst e
      have ht : t = s := Subtype.ext (Int.natCast_inj.mp hh.2.2)
      subst s
      rfl

theorem diagonalData_card (n : ℕ) : Nat.card (q12 n) = diagonalCount n := by
  rw [Nat.card_eq_fintype_card]
  simp only [q12, Fintype.card_sigma, Fintype.card_coe]
  exact Finset.sum_coe_sort n.divisors (fun d => (q9 d (n / d)).card)

theorem diagonalData_twice_card (n : ℕ) :
    2 * Nat.card (q12 n) = missing n + q32 n := by
  rw [diagonalData_card]
  exact diagonal_count_identity n

theorem diagonalMap_missing {n : ℕ} (x : q12 n) :
    ¬ q19 (q23 x).val ∧ ¬ q24 (q23 x).val := by
  obtain ⟨hd, he, ht0, htd, hg⟩ := q22 x
  exact good_diagonal_missing _ _ _ hd he ht0 htd hg

theorem diagonalMap_minimum {n : ℕ} (x : q12 n) :
    q4 (q23 x).val ((x.1.val : ℤ), (x.1.val : ℤ)) := by
  obtain ⟨hd, he, ht0, htd, hg⟩ := q22 x
  exact ((q8 _ _ _ hd he ht0 htd).mpr hg).1

theorem diagonal_reflection_forces_boundary
    (d e t D E T : ℤ)
    (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d)
    (hD : 0 < D) (hE : 0 < E) (hT0 : 0 ≤ T) (hTD : T < D)
    (hg : d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d))
    (hG : D < E ∧ (T = 0 → 2 * D ≤ E) ∧ (0 < T → T < E - D))
    (hs : q2 (d, d) (-t, e - t) = q3 '' q2 (D, D) (-T, E - T)) :
    t = 0 ∧ e = 2 * d := by
  have hm := ((q8 d e t hd he ht0 htd).mpr hg).1
  have hM := ((q8 D E T hD hE hT0 hTD).mpr hG).1
  have hneg : q4 (q2 (d, d) (-t, e - t)) (-D, D) := by
    have hh := minimal_reflect hM
    rw [← hs] at hh
    have hh' := minimal_negV rfl hh
    simpa only [q3, negV, neg_neg] using hh'
  have hrad := diagonal_minimum_radius_unique hd hD hm hneg
  subst D
  exact (negative_diagonal_minimum_iff d e t hd he ht0 htd hg).mp hneg

theorem diamond_reflection (d : ℤ) :
    q3 '' q2 (d, d) (0, 2 * d) = q2 (d, d) (0, 2 * d) := by
  have hsp := q37 (d, d) (0, 2 * d) 0 (-1) 1 (-1) (by norm_num)
  have h₁ : q42 (d, d) (0, 2 * d) 0 (-1) = (0, -(2 * d)) := by
    apply Prod.ext <;> dsimp [q42] <;> ring
  have h₂ : q42 (d, d) (0, 2 * d) 1 (-1) = (d, -d) := by
    apply Prod.ext <;> dsimp [q42] <;> ring
  rw [h₁, h₂] at hsp
  rw [q43, span_swap]
  simpa only [q3, neg_zero] using hsp

theorem diagonalData_of_parameters {n : ℕ} (hn : 0 < n)
    (d e t : ℤ) (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d)
    (hprod : d * e = (n : ℤ))
    (hg : d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d)) :
    ∃ x : q12 n, (q23 x).val = q2 (d, d) (-t, e - t) := by
  let D := d.toNat
  let E := e.toNat
  let T := t.toNat
  have hD : (D : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hE : (E : ℤ) = e := Int.toNat_of_nonneg he.le
  have hT : (T : ℤ) = t := Int.toNat_of_nonneg ht0
  have hDp : 0 < D := by omega
  have hprodN : D * E = n := by
    exact_mod_cast (show (D : ℤ) * (E : ℤ) = (n : ℤ) by rw [hD, hE]; exact hprod)
  have hDm : D ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨E, hprodN.symm⟩, hn.ne'⟩
  have hdiv : n / D = E := by rw [← hprodN, Nat.mul_div_right _ hDp]
  have hres : T ∈ q9 D (n / D) := by
    rw [hdiv, q31]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro h
      have hh := hg.2.1 (by omega)
      omega
    · intro h
      have hh := hg.2.2 (by omega)
      omega
  refine ⟨⟨⟨D, hDm⟩, ⟨T, hres⟩⟩, ?_⟩
  change q2 ((D : ℤ), (D : ℤ)) (-(T : ℤ), (n / D : ℕ) - (T : ℤ)) = _
  rw [hdiv, hD, hE, hT]

def q20 (n : ℕ) : Set (q1 n) := Set.range (@q23 n)

def q21 (n : ℕ) : Set (q1 n) :=
  Set.range (fun x : q12 n => q7 (q23 x))

def missingLattices (n : ℕ) : Set (q1 n) :=
  {L | ¬ q19 L.val ∧ ¬ q24 L.val}

theorem missing_eq_diagonal_union {n : ℕ} (hn : 0 < n) :
    missingLattices n = q20 n ∪ q21 n := by
  ext L
  constructor
  · intro hmiss
    obtain ⟨u, v, hs, hdet⟩ := L.property
    have hp : 0 < q36 u v := by rw [hdet]; exact_mod_cast hn
    obtain ⟨d, e, t, hd, he, ht0, htd, hde, hg, hspan⟩ :=
      missing_diagonal_parameters hs hp hmiss
    obtain ⟨x, hx⟩ := diagonalData_of_parameters hn d e t hd he ht0 htd (hde.trans hdet) hg
    rcases hspan with hsp | hsp
    · exact Or.inl ⟨x, Subtype.ext (hx.trans hsp)⟩
    · exact Or.inr ⟨x, Subtype.ext (by change q3 '' (q23 x).val = L.val; rw [hx, hsp])⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact diagonalMap_missing x
    · exact missing_reflect (diagonalMap_missing x)

theorem positiveDiagonals_card (n : ℕ) :
    (q20 n).ncard = Nat.card (q12 n) :=
  Set.ncard_range_of_injective (q48 n)

theorem negativeDiagonals_card (n : ℕ) :
    (q21 n).ncard = Nat.card (q12 n) :=
  Set.ncard_range_of_injective ((latticeReflect_injective n).comp (q48 n))

abbrev q38 (n : ℕ) := {d : ℕ // d ∈ n.divisors.filter (fun d => n = 2 * d ^ 2)}

theorem diamondData_divisor {n : ℕ} (x : q38 n) : x.val ∈ n.divisors :=
  (Finset.mem_filter.mp x.property).1

theorem diamondData_positive {n : ℕ} (x : q38 n) : 0 < x.val :=
  Nat.pos_of_mem_divisors (diamondData_divisor x)

theorem diamondData_quotient {n : ℕ} (x : q38 n) : n / x.val = 2 * x.val := by
  have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (diamondData_divisor x))
  have hs := (Finset.mem_filter.mp x.property).2
  apply Nat.eq_of_mul_eq_mul_left (diamondData_positive x)
  nlinarith only [hm, hs]

def diamondToDiagonal {n : ℕ} (x : q38 n) : q12 n :=
  ⟨⟨x.val, diamondData_divisor x⟩, ⟨0, by
    change (0 : ℕ) ∈ q9 x.val (n / x.val)
    rw [q31, diamondData_quotient x]
    have hp := diamondData_positive x
    refine ⟨hp, by omega, ?_, ?_⟩
    · intro _
      omega
    · intro h
      omega⟩⟩

def diamondMap {n : ℕ} (x : q38 n) : q1 n := q23 (diamondToDiagonal x)

theorem diamondMap_val {n : ℕ} (x : q38 n) :
    (diamondMap x).val = q2 ((x.val : ℤ), (x.val : ℤ)) (0, 2 * (x.val : ℤ)) := by
  change q2 ((x.val : ℤ), (x.val : ℤ)) (-(0 : ℤ), (n / x.val : ℕ) - (0 : ℤ)) = _
  rw [diamondData_quotient x]
  simp only [neg_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]

theorem diamondMap_injective (n : ℕ) : Function.Injective (@diamondMap n) := by
  intro x y h
  have hd := q48 n h
  exact Subtype.ext (congrArg (fun z : q12 n => z.1.val) hd)

theorem diamondMap_reflect {n : ℕ} (x : q38 n) :
    q7 (diamondMap x) = diamondMap x := by
  apply Subtype.ext
  change q3 '' (diamondMap x).val = (diamondMap x).val
  rw [diamondMap_val, diamond_reflection]

theorem diagonal_intersection_eq_diamonds (n : ℕ) :
    q20 n ∩ q21 n = Set.range (@diamondMap n) := by
  ext L
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨hd, he, ht0, htd, hg⟩ := q22 x
    obtain ⟨hD, hE, hT0, hTD, hG⟩ := q22 y
    have hs := congrArg Subtype.val (hx.trans hy.symm)
    have hb := diagonal_reflection_forces_boundary _ _ _ _ _ _ hd he ht0 htd hD hE hT0 hTD hg hG hs
    have ht : x.2.val = 0 := by exact_mod_cast hb.1
    have heq : n / x.1.val = 2 * x.1.val := by exact_mod_cast hb.2
    have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.1.property)
    have hn : n = 2 * x.1.val ^ 2 := by rw [heq] at hm; nlinarith only [hm]
    let z : q38 n := ⟨x.1.val, Finset.mem_filter.mpr ⟨x.1.property, hn⟩⟩
    refine ⟨z, ?_⟩
    have hz : diamondMap z = q23 x := by
      apply Subtype.ext
      rw [diamondMap_val]
      change q2 ((x.1.val : ℤ), (x.1.val : ℤ)) (0, 2 * (x.1.val : ℤ)) =
        q2 ((x.1.val : ℤ), (x.1.val : ℤ)) (-(x.2.val : ℤ), (n / x.1.val : ℕ) - (x.2.val : ℤ))
      rw [ht, heq]
      simp only [Nat.cast_zero, neg_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    exact hz.trans hx
  · rintro ⟨x, rfl⟩
    exact ⟨⟨diamondToDiagonal x, rfl⟩, ⟨diamondToDiagonal x, diamondMap_reflect x⟩⟩

theorem diagonal_intersection_card (n : ℕ) :
    (q20 n ∩ q21 n).ncard = q32 n := by
  rw [diagonal_intersection_eq_diamonds,
    Set.ncard_range_of_injective (diamondMap_injective n), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem missing_lattice_card {n : ℕ} (hn : 0 < n) :
    Nat.card {L : q1 n // ¬ q19 L.val ∧ ¬ q24 L.val} = missing n := by
  have hp : (q20 n).Finite := Set.finite_range _
  have hm : (q21 n).Finite := Set.finite_range _
  have hc := Set.ncard_union_add_ncard_inter (q20 n) (q21 n) hp hm
  rw [← missing_eq_diagonal_union hn, diagonal_intersection_card,
    positiveDiagonals_card, negativeDiagonals_card] at hc
  have hd := diagonalData_twice_card n
  change (missingLattices n).ncard = missing n
  omega

end A368207Lattice



namespace A368207DivisorLimit

open Finset Filter Topology

lemma cube_le_eight_two_pow (e : ℕ) : (e + 1) ^ 3 ≤ 8 * 2 ^ e := by
  have h (k : ℕ) : (k + 4) ^ 3 ≤ 8 * 2 ^ (k + 3) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hs : (k + 5) ^ 3 ≤ 2 * (k + 4) ^ 3 := by
        calc
          (k + 5) ^ 3 ≤ (k + 5) ^ 3 + (k ^ 3 + 9 * k ^ 2 + 21 * k + 3) :=
            Nat.le_add_right _ _
          _ = 2 * (k + 4) ^ 3 := by ring
      have hm := Nat.mul_le_mul_left 2 ih
      have hp : 8 * 2 ^ (k + 1 + 3) = 2 * (8 * 2 ^ (k + 3)) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
        ring
      simpa only [Nat.succ_eq_add_one, show k + 1 + 4 = k + 5 by omega, hp]
        using hs.trans hm
  rcases e with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using h k

lemma cube_le_prime_pow (p e : ℕ) (hp : 8 ≤ p) : (e + 1) ^ 3 ≤ p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hle : e + 2 ≤ 2 * (e + 1) := by omega
    calc
      (e + 1 + 1) ^ 3 ≤ (2 * (e + 1)) ^ 3 := Nat.pow_le_pow_left hle 3
      _ = 8 * (e + 1) ^ 3 := by ring
      _ ≤ 8 * p ^ e := Nat.mul_le_mul_left 8 ih
      _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp
      _ = p ^ (e + 1) := (pow_succ' p e).symm

lemma factor_bound (p e : ℕ) (hp : p.Prime) :
    (e + 1) ^ 3 ≤ (if p < 8 then 8 else 1) * p ^ e := by
  split_ifs with h
  · exact (cube_le_eight_two_pow e).trans
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hp.two_le e))
  · simpa using cube_le_prime_pow p e (by omega)

lemma divisor_cube_bound (n : ℕ) : n.divisors.card ^ 3 ≤ 8 ^ 8 * n := by
  by_cases hn : n = 0
  · subst n; simp
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 3
        ≤ ∏ p ∈ n.primeFactors,
          (if p < 8 then 8 else 1) * p ^ n.factorization p := by
      exact prod_le_prod' fun p hp => factor_bound p _ (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ n.primeFactors, if p < 8 then 8 else 1) * n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ 8 ^ 8 * n := by
      apply Nat.mul_le_mul_right
      have hc : (n.primeFactors.filter (fun p => p < 8)).card ≤ 8 := by
        calc
          _ ≤ (Finset.range 8).card := card_le_card (by
            intro p hp
            exact mem_range.mpr (mem_filter.mp hp).2)
          _ = 8 := card_range 8
      have he : (∏ p ∈ n.primeFactors, if p < 8 then 8 else 1) =
          8 ^ (n.primeFactors.filter (fun p => p < 8)).card := by
        simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
      rw [he]
      exact Nat.pow_le_pow_right (by omega) hc

theorem divisor_ratio_tendsto :
    Tendsto (fun n : ℕ => (n.divisors.card : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C : ℝ := 8 ^ 8
  let M : ℝ := C / ε ^ 3
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2 + 1)
  refine ⟨N, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnb : M ^ 2 + 1 < (n : ℝ) := hN.trans_le hnR
  have hnpos : 0 < (n : ℝ) := by nlinarith [sq_nonneg M]
  have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsq := Real.sq_sqrt hnpos.le
  have hM : M < Real.sqrt n := by nlinarith [sq_nonneg M]
  have he3 : 0 < ε ^ 3 := pow_pos hε _
  have hlarge : C < ε ^ 3 * Real.sqrt n := by
    have hh := (div_lt_iff₀ he3).mp hM
    simpa only [mul_comm] using hh
  have hbound : (n.divisors.card : ℝ) ^ 3 ≤ C * n := by
    dsimp [C]
    exact_mod_cast divisor_cube_bound n
  have hnonneg : 0 ≤ (n.divisors.card : ℝ) / Real.sqrt n := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  by_contra hnot
  have hlow : ε * Real.sqrt n ≤ (n.divisors.card : ℝ) :=
    (le_div_iff₀ hspos).mp (le_of_not_gt hnot)
  have hcube := pow_le_pow_left₀ (show 0 ≤ ε * Real.sqrt n by positivity) hlow 3
  have hmul := mul_lt_mul_of_pos_right hlarge hnpos
  have hident : (ε * Real.sqrt n) ^ 3 = (ε ^ 3 * Real.sqrt n) * n := by
    calc
      _ = (ε ^ 3 * Real.sqrt n) * (Real.sqrt n) ^ 2 := by ring
      _ = _ := by rw [hsq]
  rw [hident] at hcube
  exact (not_lt_of_ge (hbound.trans' hcube)) hmul

end A368207DivisorLimit



namespace A368207Final

theorem divisor_identity : ∀ n : ℕ, 0 < n → 2 * OMA.S_oeis_a368341.a n = ArithmeticFunction.sigma 1 n + A368207Boundary.q30 n := by
  intro n hn
  have hc := A368207Lattice.two_color_count hn
  have hm := A368207Lattice.missing_lattice_card hn
  have hi := A368207AxisCard.colored_intersection_card hn
  have hb := A368207Boundary.boundary_identity n
  rw [hm] at hc
  change 2 * (A368207Lattice.q16 n).card =
    ArithmeticFunction.sigma 1 n + A368207Boundary.q30 n
  omega

end A368207Final


namespace A368207Boundary
open Finset

private def middle (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)

private theorem q49 (p k : ℕ) : p ^ (2 * k + 1) = (p ^ k) ^ 2 * p := by
  rw [pow_succ, Nat.mul_comm 2 k, pow_mul]

private theorem pow_gap {p i j : ℕ} (hp : 2 ≤ p) (hij : i < j) :
    2 * p ^ i ≤ p ^ j := by
  calc
    2 * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right _ hp
    _ = p ^ (i + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hij

private theorem middle_two_odd (k : ℕ) : middle (2 ^ (2 * k + 1)) = {2 ^ k} := by
  ext d
  simp only [middle, mem_filter, Nat.mem_divisors_prime_pow Nat.prime_two, mem_singleton]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h1, h2⟩
    have hm : 0 < 2 ^ k := Nat.two_pow_pos _
    have hd : 0 < 2 ^ j := Nat.two_pow_pos _
    rw [q49] at h1 h2
    rcases lt_trichotomy j k with h | rfl | h
    · have hgap := pow_gap (by omega : 2 ≤ 2) h
      nlinarith
    · rfl
    · have hgap := pow_gap (by omega : 2 ≤ 2) h
      nlinarith
  · rintro rfl
    have hm : 0 < 2 ^ k := Nat.two_pow_pos _
    refine ⟨⟨k, by omega, rfl⟩, ?_, ?_⟩ <;> rw [q49] <;> nlinarith

private theorem correction_two_odd (k : ℕ) : q30 (2 ^ (2 * k + 1)) = 1 := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos _
  have hn : (2 ^ k) ^ 2 ≠ 2 ^ (2 * k + 1) := by
    rw [q49]
    nlinarith
  have hd : 2 ^ (2 * k + 1) / 2 ^ k = 2 * 2 ^ k := by
    rw [q49]
    have he : (2 ^ k) ^ 2 * 2 = (2 * 2 ^ k) * 2 ^ k := by ring
    rw [he, Nat.mul_div_left _ hp]
  have hle : 2 ^ k ≤ 2 * 2 ^ k := by omega
  unfold q30
  change (∑ d ∈ middle (2 ^ (2 * k + 1)), _) = _
  rw [middle_two_odd, Finset.sum_singleton]
  simp [hn, hd, min_eq_left hle, max_eq_right hle]

end A368207Boundary

open OMA.S_oeis_a368341 in
theorem OMA.solution : type_of% @OMA.S_oeis_a368341.main := by
  intro k
  have hsum (m : ℕ) : (∑ i ∈ Finset.range (m + 1), (2 : ℕ) ^ i) + 1 = 2 ^ (m + 1) := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ 2 (m + 1)]
      omega
  have hr := A368207Final.divisor_identity (2 ^ (2 * k + 1)) (by positivity)
  rw [A368207Boundary.correction_two_odd k,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two] at hr
  have hd : (2 : ℕ) ^ (2 * k + 1 + 1) = 2 * 2 ^ (2 * k + 1) := by
    rw [pow_succ]
    ring
  rw [hsum, hd] at hr
  omega
import OMAStatements.S_mo_315967
open OMA.S_mo_315967 Filter Set MeasureTheory
open scoped Topology

namespace ShortVectors

lemma target_zero {r : ℝ} (hr : 3/2 < r) : hyperbolicTail r = 0 := by
  have he : domain ∩ {z : ℝ × ℝ | r < 1 / Real.sqrt z.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ ⟨⟨hy,hn,hx⟩,ht⟩
    change r < 1 / Real.sqrt y at ht
    have hxx := abs_le.mp hx
    have hx2 : x^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxx.2) (sub_nonneg.mpr hxx.1)]
    have hy2 : 1/2 ≤ y := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1/2+y by linarith)]
    have hs := Real.sq_sqrt hy.le
    have hlu : 2/3 ≤ Real.sqrt y := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2/3+Real.sqrt y by positivity)]
    have hm := (lt_div_iff₀ (Real.sqrt_pos.mpr hy)).mp ht
    nlinarith [mul_lt_mul_of_pos_right hr (Real.sqrt_pos.mpr hy)]
  rw [hyperbolicTail,he]; simp

def radius (p : ℕ) := Nat.sqrt (p/36)

noncomputable def interval (p : ℕ) : Finset ℤ := Finset.Icc (-(radius p : ℤ)) (radius p)

noncomputable def bad (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) := by
  classical
  exact (Finset.univ ×ˢ (interval p ×ˢ interval p)).image
    (fun z : ZMod p × (ℤ × ℤ) => (z.1 * (z.2.1 : ZMod p), z.1 * (z.2.2 : ZMod p)))

lemma radius_bound (p : ℕ) : 36 * radius p ^ 2 ≤ p := by
  have h := Nat.sqrt_le' (p/36)
  change 36 * (p/36).sqrt ^ 2 ≤ p
  omega

lemma interval_card (p : ℕ) : (interval p).card = 2*radius p+1 := by
  simp only [interval,Int.card_Icc]
  omega

lemma bad_card {p : ℕ} [Fact p.Prime] (hp : 36 ≤ p) :
    4 * (bad p).card ≤ p*p := by
  classical
  have hcard : (bad p).card ≤ p * ((2*radius p+1)*(2*radius p+1)) := by
    unfold bad
    exact Finset.card_image_le.trans_eq (by simp [interval_card,ZMod.card])
  have h₁ : 1 ≤ radius p := Nat.sqrt_pos.mpr (by omega)
  have hs : 2*radius p+1 ≤ 3*radius p := by omega
  have hrad := radius_bound p
  have hc : 4*((2*radius p+1)*(2*radius p+1)) ≤ p := by
    nlinarith [Nat.mul_le_mul hs hs]
  nlinarith only [hcard,Nat.mul_le_mul_left p hc]

lemma abs_bound {u v : ℤ} {p : ℕ} (h : 36*(u^2+v^2) ≤ (p : ℤ)) :
    u.natAbs ≤ radius p := by
  apply Nat.le_sqrt'.mpr
  have hu : 36*u^2 ≤ (p : ℤ) := by nlinarith [sq_nonneg v]
  have hh : 36*(u.natAbs : ℤ)^2 ≤ (p : ℤ) := by simpa [Int.natCast_natAbs] using hu
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast (show (u.natAbs : ℤ)^2*36 ≤ p by linarith))

lemma long {p : ℕ} [Fact p.Prime] (a : ZMod p × ZMod p) (ha : a ∉ bad p)
    (t u v : ℤ) (hu : (u : ZMod p) = t*a.1) (hv : (v : ZMod p) = t*a.2)
    (hn : u ≠ 0 ∨ v ≠ 0) : (p : ℤ) < 36*(u^2+v^2) := by
  by_contra! h
  have hU := abs_bound h
  have hV := abs_bound (u := v) (v := u) (by simpa [add_comm] using h)
  have hr : radius p < p := by
    obtain hp := (Fact.out : p.Prime).pos
    exact (Nat.sqrt_le_self (p/36)).trans_lt (by omega)
  have ht : (t : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hu hv
    have h₁ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu) (show u.natAbs < (p : ℤ).natAbs by simpa using hU.trans_lt hr)
    have h₂ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv) (show v.natAbs < (p : ℤ).natAbs by simpa using hV.trans_lt hr)
    exact hn.elim (· h₁) (· h₂)
  have inI {w : ℤ} (hw : w.natAbs ≤ radius p) : w ∈ interval p := by
    apply Finset.mem_Icc.mpr
    omega
  apply ha
  unfold bad
  refine Finset.mem_image.mpr ⟨((t : ZMod p)⁻¹,u,v),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨inI hU,inI hV⟩⟩
  · exact Prod.ext (by simp [hu,ht]) (by simp [hv,ht])

def liftPair {p : ℕ} (a : ZMod p × ZMod p) : ℕ × ℕ := (144*a.1.val,144*a.2.val)

lemma lift_injective {p : ℕ} [Fact p.Prime] : Function.Injective (@liftPair p) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext <;> apply ZMod.val_injective p
  · change a.val = c.val
    change 144*a.val = 144*c.val at h₁
    omega
  · change b.val = d.val
    change 144*b.val = 144*d.val at h₂
    omega

lemma lifted_above {p : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p} (ha : a ∉ bad p) :
    above (144*p) (liftPair a) 2 := by
  intro t k l
  dsimp only
  let u : ℤ := t*(a.1.val : ℤ) + p*k
  let v : ℤ := t*(a.2.val : ℤ) + p*l
  have hx : t*((liftPair a).1 : ℤ) + ((144*p : ℕ) : ℤ)*k = 144*u := by
    simp [liftPair,u]; ring
  have hy : t*((liftPair a).2 : ℤ) + ((144*p : ℕ) : ℤ)*l = 144*v := by
    simp [liftPair,v]; ring
  rw [hx,hy]
  intro hn
  have hlen := long a ha t u v (by simp [u]) (by simp [v]) (by simpa using hn)
  have hreal : (p : ℝ) < 36*((u : ℝ)^2+(v : ℝ)^2) := by exact_mod_cast hlen
  push_cast
  have hs := Real.sq_sqrt (show 0 ≤ 144*(p : ℝ) by positivity)
  have hvv := Real.sq_sqrt (show 0 ≤ (144*(u : ℝ))^2+(144*(v : ℝ))^2 by positivity)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  nlinarith only [hreal,hs,hvv]

lemma residue_lower {p : ℕ} [Fact p.Prime] (hp : 36 ≤ p) :
    (1 : ℝ)/(2*144^2) ≤ residueTail (144*p) 2 := by
  classical
  let good := (bad p)ᶜ
  have hz : ((0,0) : ZMod p × ZMod p) ∈ bad p := by
    unfold bad
    refine Finset.mem_image.mpr ⟨(0,0,0),?_,by simp⟩
    simp [interval]
  have hsub : good.image liftPair ⊆ (pairs (144*p)).filter (fun x => above (144*p) x 2) := by
    rintro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have hb := Finset.mem_compl.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨?_,?_⟩,lifted_above hb⟩
    · intro he
      have hh : a = (0,0) := lift_injective (he.trans (by simp [liftPair]))
      exact hb (hh ▸ hz)
    · apply Finset.mem_product.mpr
      simp only [liftPair,Finset.mem_range]
      exact ⟨by have := ZMod.val_lt a.1; omega, by have := ZMod.val_lt a.2; omega⟩
  let H := ((pairs (144*p)).filter fun x => above (144*p) x 2).card
  let N := (pairs (144*p)).card
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ lift_injective] at hcount
  change good.card ≤ H at hcount
  have hg : good.card + (bad p).card = p*p := by simp [good,ZMod.card]
  have hsize := bad_card (p := p) hp
  have hH : p*p ≤ 2*H := by omega
  have hN : N ≤ (144*p)*(144*p) := Finset.card_erase_le.trans_eq (by simp)
  have hHN : H ≤ N := Finset.card_le_card (Finset.filter_subset ..)
  have hpp : 0 < p*p := by positivity
  have hN0 : 0 < N := by omega
  change _ ≤ (H : ℝ)/N
  apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast hN0)).mpr
  exact_mod_cast (show 1*N ≤ H*(2*144^2) by nlinarith [Nat.mul_le_mul_left (144^2) hH])

end ShortVectors

theorem OMA.solution : type_of% @OMA.S_mo_315967.main := by
  intro h
  have hzero := ShortVectors.target_zero (r := 2) (by norm_num)
  have hc : ContinuousAt hyperbolicTail 2 := by
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (3:ℝ)/2 < 2 by norm_num)] with r hr
    exact ShortVectors.target_zero hr
  have ht := h 2 hc
  rw [hzero] at ht
  have hev := ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/(2*144^2) by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N 36)
  let : Fact p.Prime := ⟨hprime⟩
  have hp36 : 36 ≤ p := (le_max_right _ _).trans hp
  exact (not_lt_of_ge (ShortVectors.residue_lower hp36)) (hN (144*p) (by omega))

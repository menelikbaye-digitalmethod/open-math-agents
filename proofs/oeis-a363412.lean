import OMAStatements.S_oeis_a363412
import Mathlib


namespace BalaField

private theorem fieldCriterion (p : ℕ) [Fact p.Prime]
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    (∃ j : ZMod p, 1 + 3*j^2 = 0) ↔ 3 ∣ p-1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · rintro ⟨j,hj⟩
    have hj0 : j ≠ 0 := by rintro rfl; simp at hj
    let x : ZMod p := (1-j)/(2*j)
    have hx : x^2 + x + 1 = 0 := by
      dsimp [x]
      field_simp
      linear_combination hj
    have hx0 : x ≠ 0 := by intro h; simp [h] at hx
    have hx1 : x ≠ 1 := by
      intro h
      apply h3
      linear_combination (hx : x^2+x+1=0) - (x+2)*h
    have hc : x^3=1 := by linear_combination (x-1)*hx
    have ho : orderOf x = 3 := orderOf_eq_prime hc hx1
    simpa [ho] using ZMod.orderOf_dvd_card_sub_one hx0
  · intro hd
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3
      (by rw [ZMod.card_units]; exact hd)
    obtain ⟨hc,hn⟩ := orderOf_eq_prime_iff.mp hu
    let x : ZMod p := u
    have hc' : x^3=1 := by simpa only [x, Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hc
    have hn' : x≠1 := by intro h; exact hn (Units.ext h)
    have hprod : (x-1)*(x^2+x+1)=0 := by linear_combination hc'
    have hq := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hn')
    have hs : (2*x+1)^2 = -3 := by linear_combination 4*hq
    have hs0 : 2*x+1 ≠ 0 := by
      intro h
      rw [h] at hs
      exact h3 (by simpa using hs.symm)
    refine ⟨(2*x+1)⁻¹, ?_⟩
    field_simp
    linear_combination hs

theorem normCriterion (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∀ j : ZMod p, 1 + 3*j^2 ≠ 0) ↔ p = 3 ∨ p % 6 = 5 := by
  have hprime : p.Prime := Fact.out
  by_cases e : p=3
  · subst p
    constructor
    · exact fun _ => Or.inl rfl
    · intro _ j
      have hz : (3 : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff 3 3).2 (dvd_refl 3)
      simp [hz]
  have lo : 3 < p := by have := hprime.two_le; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) lo
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have ho := hprime.eq_two_or_odd.resolve_left hp
  have hnd3 : ¬3 ∣ p := by
    intro h
    exact e ((Nat.dvd_prime hprime).mp h |>.resolve_left (by decide)).symm
  rw [← not_exists, fieldCriterion p h2 h3]
  have hrem2 : (p%6)%2 = p%2 := Nat.mod_mod_of_dvd _ (by decide)
  have hrem3 : (p%6)%3 = p%3 := Nat.mod_mod_of_dvd _ (by decide)
  have hh : p%6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : p%6 <;> omega

end BalaField

namespace BalaProduct
open OMA.S_oeis_a363412

private abbrev Q := Zsqrtd (-3)

private lemma succ_prod (n : ℕ) : P (n+1) = P n * factor (n+1) := by
  simp [P, Finset.prod_range_succ]

private lemma succ_im (n : ℕ) : b (n+1) = b n + (n+1 : ℤ)*(P n).re := by
  simp [b, succ_prod, Zsqrtd.im_mul, factor]
  ring

private lemma succ_re (n : ℕ) : (P (n+1)).re = (P n).re - 3*(n+1 : ℤ)*b n := by
  simp [b, succ_prod, Zsqrtd.re_mul, factor]
  ring

private lemma pair (N : ℕ) (hN : Odd N) : (N : ℤ) ∣ b (N-1) := by
  obtain ⟨s, rfl⟩ := hN
  have hp : P (s+s) = ∏ j ∈ Finset.range s, factor (j+1) * factor (s+(s-1-j)+1) := by
    unfold P
    rw [Finset.prod_range_add, Finset.prod_mul_distrib,
      Finset.prod_range_reflect (fun j => factor (s+j+1)) s]
  have aux (S : Finset ℕ) (hs : ∀ j ∈ S, j < s) :
      ((2*s+1 : ℕ) : ℤ) ∣ (∏ j ∈ S, factor (j+1) * factor (s+(s-1-j)+1)).im := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      have hjs := hs j (Finset.mem_insert_self j S)
      have hb : (factor (j+1) * factor (s+(s-1-j)+1)).im = ((2*s+1 : ℕ) : ℤ) := by
        simp only [Zsqrtd.im_mul, factor, one_mul, mul_one]
        exact_mod_cast (by omega : s+(s-1-j)+1+(j+1)=2*s+1)
      rw [Finset.prod_insert hj, Zsqrtd.im_mul, hb]
      exact dvd_add (dvd_mul_of_dvd_right (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)) _)
        (dvd_mul_right _ _)
  change ((2*s+1 : ℕ) : ℤ) ∣ (P (2*s+1-1)).im
  rw [show 2*s+1-1=s+s by omega, hp]
  exact aux _ (fun _ h => Finset.mem_range.mp h)

private lemma norm_factor (j : ℕ) : (factor j).norm = 1+3*(j:ℤ)^2 := by
  simp [factor, Zsqrtd.norm]; ring

private lemma norm_pos (n : ℕ) : 0 < (P n).norm := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [succ_prod, Zsqrtd.norm_mul, norm_factor]
    exact mul_pos ih (by positivity)

private lemma norm_unit (p : ℕ) [Fact p.Prime]
    (hf : ∀ j : ZMod p, 1+3*j^2 ≠ 0) (n : ℕ) : ((P n).norm : ZMod p) ≠ 0 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [succ_prod, Zsqrtd.norm_mul, Int.cast_mul, norm_factor]
    apply mul_ne_zero ih
    push_cast
    exact hf _

private lemma adj_nonzero (n : ℕ) : b n ≠ 0 ∨ b (n+1) ≠ 0 := by
  by_contra! h
  have ha := succ_im n
  rw [h.1, h.2, zero_add] at ha
  have hr : (P n).re = 0 := (mul_eq_zero.mp ha.symm).resolve_left (by positivity)
  have hz := norm_pos n
  simp [Zsqrtd.norm, hr, show (P n).im = 0 from h.1] at hz

/-- At each odd prime power, the two neighboring terms have a difference equal to
the prime power times a unit whenever every factor has unit norm. -/
private lemma inert_local (p e : ℕ) [Fact p.Prime] (ho : Odd p)
    (hf : ∀ j : ZMod p, 1+3*j^2 ≠ 0) (he : 0 < e) :
    let m := p^e-1
    (¬ (p:ℤ) ∣ b (m+2)) ∧
      (∃ n, m ≤ n ∧ b n ≠ 0 ∧ (p:ℤ)^e ∣ b n) := by
  let N := p^e
  let m := N-1
  have hp := Fact.out (p:=p.Prime)
  have hn : 0 < N := pow_pos hp.pos _
  have hm : m+1=N := Nat.sub_add_cancel hn
  have hpN : p ∣ N := dvd_pow_self _ (by omega)
  have hz : (N : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hb : (N:ℤ) ∣ b m := pair N (ho.pow)
  have hbi : (b m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    ((by exact_mod_cast hpN : (p:ℤ) ∣ (N:ℤ)).trans hb)
  have hr : ((P m).re : ZMod p) ≠ 0 := by
    have hu := norm_unit p hf m
    rw [Zsqrtd.norm_def] at hu
    push_cast at hu
    change ((P m).im : ZMod p) = 0 at hbi
    intro h
    simp [h,hbi] at hu
  have hstep : b (m+1) = b m + (N:ℤ)*(P m).re := by
    simpa only [← hm, Nat.cast_add, Nat.cast_one] using succ_im m
  have hbn : (N:ℤ) ∣ b (m+1) := hstep ▸ dvd_add hb (dvd_mul_right _ _)
  have hnr : ((P (m+1)).re : ZMod p) = ((P m).re : ZMod p) := by
    rw [succ_re]
    push_cast
    have hmn : (m : ZMod p)+1 = 0 := by simpa only [← hm, Nat.cast_add, Nat.cast_one] using hz
    rw [hmn]; ring
  have hbnz : (b (m+1) : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    ((by exact_mod_cast hpN : (p:ℤ) ∣ (N:ℤ)).trans hbn)
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, succ_im (m+1)]
    push_cast
    have hmz : (((m+1 : ℕ) : ZMod p))=0 := by rw [hm,hz]
    push_cast at hmz
    simpa only [hbnz, hnr, hmz, zero_add, one_mul] using hr
  · obtain h | h := adj_nonzero m
    · exact ⟨m, le_rfl, h, by simpa [N] using hb⟩
    · exact ⟨m+1, Nat.le_succ _, h, by simpa [N] using hbn⟩

private lemma inert_osc (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (hf : ∀ j : ZMod p, 1+3*j^2 ≠ 0) : Oscillates p := by
  have h (t k : ℕ) := inert_local p (t+k+1) ho hf (by omega)
  have hp := Fact.out (p:=p.Prime)
  have hlarge (t k : ℕ) : t ≤ p^(t+k+1)-1 := by
    have h' : t+k+1 < p^(t+k+1) := Nat.lt_pow_self hp.one_lt
    omega
  constructor
  · intro t
    exact ⟨_, by have := hlarge t 0; omega, (h t 0).1⟩
  · intro t k
    obtain ⟨n,hn,hb,hd⟩ := (h t k).2
    exact ⟨n,(hlarge t k).trans hn,hb,(pow_dvd_pow (p:ℤ) (by omega : k ≤ t+k+1)).trans hd⟩

private lemma scalar_dvd (d : ℕ) (z : Q) :
    ((d:Q) ∣ z) ↔ ((d:ℤ) ∣ z.re ∧ (d:ℤ) ∣ z.im) := by
  constructor
  · rintro ⟨y, rfl⟩
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  · rintro ⟨⟨a,ha⟩,⟨b',hb⟩⟩
    refine ⟨⟨a,b'⟩, ?_⟩
    ext <;> simp [ha, hb]

private lemma norm_dvd (j m : ℕ) (hj : 0 < j) (hm : j ≤ m) :
    (factor j).norm ∣ (P m).norm := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [succ_prod, Zsqrtd.norm_mul]
    rcases Nat.eq_or_lt_of_le hm with h | h
    · subst j; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

private lemma split_block (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (hr : ∃ j : ZMod p, 1+3*j^2 = 0) : (p:Q) ∣ P p := by
  have hp := Fact.out (p:=p.Prime)
  let m := p-1
  have hm : m+1=p := Nat.sub_add_cancel hp.pos
  obtain ⟨j,hj⟩ := hr
  have hj0 : j≠0 := by intro hz; simp [hz] at hj
  have hjv : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 ((ZMod.val_eq_zero j).mp h))
  have hfac : (p:ℤ) ∣ (factor j.val).norm := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,norm_factor]
    push_cast
    simpa using hj
  have hN := hfac.trans (norm_dvd j.val m hjv (by have := j.val_lt; dsimp [m]; omega))
  have hi : (p:ℤ) ∣ (P m).im := pair p ho
  have hr0 : (p:ℤ) ∣ (P m).re := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hi hN ⊢
    rw [Zsqrtd.norm_def] at hN
    push_cast at hN
    simpa [hi] using hN
  have hfinal : (p:Q) ∣ P (m+1) := by
    rw [succ_prod]
    exact dvd_mul_of_dvd_left ((scalar_dvd _ _).2 ⟨hr0,hi⟩) _
  simpa only [hm] using hfinal

private lemma block_exists (p : ℕ) [Fact p.Prime] (hf : ¬(p=3 ∨ p%6=5)) :
    ∃ M : ℕ, p ∣ M ∧ (p:Q) ∣ P M := by
  by_cases hp : p=2
  · subst p
    refine ⟨4,by decide,(scalar_dvd _ _).2 ?_⟩
    decide
  · have ho : Odd p := (Fact.out (p:=p.Prime)).odd_of_ne_two hp
    have h := mt (BalaField.normCriterion p hp).mp hf
    push Not at h
    exact ⟨p,dvd_rfl,split_block p ho h⟩

/-- Translation of a full block by a multiple of p preserves its residue
in the quotient of the quadratic ring by the principal ideal (p). -/
private lemma block_translate (p M t : ℕ) (ht : p ∣ t) (hM : (p:Q) ∣ P M) :
    (p:Q) ∣ ∏ i ∈ Finset.range M, factor (t+i+1) := by
  obtain ⟨s, rfl⟩ := ht
  let φ := Ideal.Quotient.mk (Ideal.span ({(p:Q)} : Set Q))
  have hp0 : φ (p:Q)=0 := Ideal.Quotient.mk_singleton_self _
  have hfactor (i : ℕ) : φ (factor (p*s+i+1))=φ (factor (i+1)) := by
    have h : factor (p*s+i+1) = factor (i+1) + (p:Q)*(⟨0,s⟩ : Q) := by
      ext <;> simp [factor]
      ring
    rw [h,map_add,map_mul,hp0,zero_mul,add_zero]
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  change φ _ = 0
  rw [map_prod]
  simp_rw [hfactor]
  rw [←map_prod]
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hM

private lemma eventual (p : ℕ) [Fact p.Prime] (hf : ¬(p=3 ∨ p%6=5)) (k : ℕ) :
    ∃ t : ℕ, ∀ n ≥ t, (p:ℤ)^k ∣ b n := by
  obtain ⟨M,hpM,hM⟩ := block_exists p hf
  have hc (e : ℕ) : ((p:Q)^e) ∣ P (M*e) := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Nat.mul_succ, pow_succ]
      unfold P
      rw [Finset.prod_range_add]
      exact mul_dvd_mul ih (block_translate p M (M*e) (dvd_mul_of_dvd_left hpM _) hM)
  refine ⟨M*k, ?_⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hz : ((p^k:ℕ):Q) ∣ P (M*k+r) := by
    rw [Nat.cast_pow]
    unfold P
    rw [Finset.prod_range_add]
    exact dvd_mul_of_dvd_left (hc k) _
  simpa [b] using ((scalar_dvd _ _).mp hz).2

theorem classification (p : ℕ) (hp : p.Prime) :
    (∃ n : ℕ, b n ≠ 0 ∧ (p : ℤ) ∣ b n) ∧
    (Oscillates p ↔ p = 3 ∨ p % 6 = 5) ∧
    ((p ≠ 3 ∧ p % 6 ≠ 5) → ∀ k : ℕ, ∃ t : ℕ, ∀ n ≥ t, (p : ℤ)^k ∣ b n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : p=3 ∨ p%6=5
  · have h2 : p ≠ 2 := by rintro rfl; norm_num at h
    have hosc := inert_osc p (hp.odd_of_ne_two h2) ((BalaField.normCriterion p h2).mpr h)
    obtain ⟨n,_,hn,hd⟩ := hosc.2 1 1
    exact ⟨⟨n,hn,by simpa using hd⟩, ⟨fun _ => h, fun _ => hosc⟩,
      fun hf => False.elim (h.elim hf.1 hf.2)⟩
  · obtain ⟨t,ht⟩ := eventual p h 1
    have htail (n) (hn : t ≤ n) : (p:ℤ) ∣ b n := by simpa using ht n hn
    have hnosc : ¬Oscillates p := by
      intro hh
      obtain ⟨n,hn,hd⟩ := hh.1 t
      exact hd (htail n hn)
    refine ⟨?_, ⟨fun ho => (hnosc ho).elim, fun hh => (h hh).elim⟩, fun _ => eventual p h⟩
    rcases adj_nonzero t with hb | hb
    · exact ⟨t,hb,htail t le_rfl⟩
    · exact ⟨t+1,hb,htail _ (Nat.le_succ _)⟩

end BalaProduct

theorem OMA.solution : type_of% @OMA.S_oeis_a363412.main := BalaProduct.classification

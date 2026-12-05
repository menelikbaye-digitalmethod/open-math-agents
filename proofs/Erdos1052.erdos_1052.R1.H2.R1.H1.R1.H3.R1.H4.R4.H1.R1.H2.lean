import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H1_R1

/-!
# Uniform size of a dispersed repeated-prime support

Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high

For k repeated odd primes all at least k+3, split the primes at 12k. The primorial bound
forces few primes in the first interval when k is large. Hence their Euler product is small,
contradicting the reciprocal mass of the simple and repeated odd components.

The forest and finite Euler-product estimates are adapted from our PR 94805,
including dtcrb's path weights from PR 70583. The no-three residue information and unitary
balance come from adammcarter's ancestor reductions. The elementary product lower bound is
the finite Weierstrass inequality, also used in the merged three-prime certificate.
-/

namespace FreiMass
private theorem split_sum {P I : Finset ℕ} (hi : I ⊆ P) (f : ℕ → ℚ) :
    (∑ q ∈ I, f q) + (∑ q ∈ P \ I, f q) = ∑ q ∈ P, f q := by
  classical
  rw [add_comm, Finset.sum_sdiff hi]

/-- Telescoping additive path weights in a finite directed graph. -/
theorem root_bound (P : Finset ℕ) (g : ℕ → ℕ) (c w : ℕ → ℚ)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, g p ∈ P → g p = g q → p = q)
    (hc : ∀ p ∈ P, c p ≤ w p)
    (hedge : ∀ p ∈ P, g p ∈ P → c (g p) + w p ≤ w (g p)) :
    (∑ p ∈ P, c p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), w p := by
  classical
  let D := P.filter (fun p => g p ∈ P)
  let I := D.image g
  have subD : D ⊆ P := Finset.filter_subset _ _
  have inD : ∀ p ∈ D, g p ∈ P := fun p hp => (Finset.mem_filter.mp hp).2
  have subI : I ⊆ P := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact inD q hq
  have injD : Set.InjOn g (D : Set ℕ) := by
    intro p hp q hq hpq
    exact hinj p (subD hp) q (subD hq) (inD p hp) hpq
  have sumc : (∑ p ∈ I, c p) = ∑ p ∈ D, c (g p) := Finset.sum_image injD
  have sumw : (∑ p ∈ I, w p) = ∑ p ∈ D, w (g p) := Finset.sum_image injD
  have hD : (∑ p ∈ D, (c (g p)+w p)) ≤ ∑ p ∈ D, w (g p) :=
    Finset.sum_le_sum (fun p hp => hedge p (subD hp) (inD p hp))
  rw [Finset.sum_add_distrib, ← sumc, ← sumw] at hD
  have hRest : (∑ p ∈ P \ I, c p) ≤ ∑ p ∈ P \ I, w p :=
    Finset.sum_le_sum (fun p hp => hc p (Finset.mem_sdiff.mp hp).1)
  have hRoot : P \ D = P.filter (fun p => g p ∉ P) := by
    ext p
    by_cases hp : p ∈ P <;> simp [D,hp]
  have h1 := split_sum subI c
  have h2 := split_sum subI w
  have h3 := split_sum subD w
  rw [hRoot] at h3
  linarith

def geo (p : ℕ) : ℚ := 2 / ((p:ℚ)-1)
def inv (p : ℕ) : ℚ := 1 / (p:ℚ)

/-- Only the six exceptional vertices need better-than-geometric weights. -/
def w (p : ℕ) : ℚ :=
  if p=7 then 23940/100000 else if p=13 then 9654/100000 else
  if p=31 then 5277/100000 else if p=61 then 2051/100000 else
  if p=37 then 4269/100000 else if p=73 then 1566/100000 else geo p

theorem weight_basic {p : ℕ} (hp : 2 ≤ p) : inv p ≤ w p ∧ w p ≤ geo p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold w
  split_ifs with h7 h13 h31 h61 h37 h73
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · refine ⟨?_,le_rfl⟩
    unfold inv geo
    have pos : (0:ℚ)< p := by linarith
    have pos' : 0 < (p:ℚ)-1 := by linarith
    apply (div_le_div_iff₀ pos pos').mpr
    linarith

private theorem geo_decrease {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) : geo b ≤ geo a := by
  have hA : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hB : (a:ℚ) ≤ b := by exact_mod_cast hb
  unfold geo
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

theorem weight_edge {a b d : ℕ} (ha : 2 ≤ a) (hb : b.Prime)
    (hd : d%6=2) (he : d*a=b+1) : inv a + w b ≤ w a := by
  have hdmin : 2 ≤ d := by omega
  have hcore : 2*a ≤ b+1 := le_trans (Nat.mul_le_mul_right _ hdmin) he.le
  have hbgeo := (weight_basic hb.two_le).2
  have dlarge : d≠2 → 8 ≤ d := by omega
  have grow {D B : ℕ} (hh : D≤d) (hD : B+1=D*a) : B≤b := by
    have := (Nat.mul_le_mul_right a hh).trans he.le
    omega
  conv_rhs => unfold w
  -- Close each exceptional branch with its two or three explicit successors.
  split
  · rename_i heq
    subst a
    by_cases hj : d=2
    · have h : b=13 := by omega
      subst b
      norm_num [inv,w]
    · have gg := hbgeo.trans (geo_decrease (by decide : 2≤55) (grow (dlarge hj) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
  · split
    · rename_i heq
      subst a
      have no : d≠2 := by
        intro hh
        have h : b=25 := by omega
        subst b
        norm_num at hb
      have gg := hbgeo.trans (geo_decrease (by decide : 2≤103) (grow (dlarge no) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
    · split
      · rename_i heq
        subst a
        by_cases hj : d=2
        · have h : b=61 := by omega
          subst b
          norm_num [inv,w]
        · have gg := hbgeo.trans (geo_decrease (by decide : 2≤247) (grow (dlarge hj) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
      · split
        · rename_i heq
          subst a
          have no : d≠2 := by
            intro hh
            have h : b=121 := by omega
            subst b
            norm_num at hb
          have gg := hbgeo.trans (geo_decrease (by decide : 2≤487) (grow (dlarge no) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
        · split
          · rename_i heq
            subst a
            by_cases hj : d=2
            · have h : b=73 := by omega
              subst b
              norm_num [inv,w]
            · have gg := hbgeo.trans (geo_decrease (by decide : 2≤295) (grow (dlarge hj) (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
          · split
            · rename_i heq
              subst a
              have no : d≠2 := by
                intro hh
                have h : b=145 := by omega
                subst b
                norm_num at hb
              have no' : d≠8 := by
                intro hh
                have h : b=583 := by omega
                subst b
                norm_num at hb
              have dd : 14≤d := by omega
              have gg := hbgeo.trans (geo_decrease (by decide : 2≤1021) (grow dd (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
            · have ha' : (2:ℚ) ≤ a := by exact_mod_cast ha
              have hbb : 2*(a:ℚ) ≤ (b:ℚ)+1 := by exact_mod_cast hcore
              have hb' : (2:ℚ) ≤ b := by exact_mod_cast hb.two_le
              have g1 : geo b ≤ 1/((a:ℚ)-1) := by
                unfold geo
                apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
                linarith
              have g2 : inv a ≤ 1/((a:ℚ)-1) := by
                unfold inv
                apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
              calc
                inv a + w b ≤ 1/((a:ℚ)-1)+1/((a:ℚ)-1) := add_le_add g2 (hbgeo.trans g1)
                _ = geo a := by unfold geo; ring



end FreiMass

namespace FreiMass
open scoped BigOperators

def euler (S : Finset ℕ) : ℚ := ∏ p ∈ S, (p:ℚ)/(p-1)

theorem smooth_recip (B S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hB : ∀ b∈B, ∀ q, q.Prime → q∣b → q∈S) :
    ∑ b ∈ B, (1:ℚ)/b ≤ euler S := by
  classical
  let f (n : ℕ) := (1:ℝ)/n
  have hf : f 1=1 := by norm_num [f]
  have hm {m n : ℕ} (_ : m.Coprime n) : f (m*n)=f m*f n := by simp [f,mul_comm]
  have gp {p : ℕ} (hp : p.Prime) :
      HasSum (fun n : ℕ => f (p^n)) ((p:ℝ)/(p-1)) := by
    have h : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have h0 : 0 < (p:ℝ) := by linarith
    have hg := hasSum_geometric_of_lt_one (by positivity : 0≤(1:ℝ)/p)
      (by rw [div_lt_iff₀ h0]; linarith : (1:ℝ)/p<1)
    convert hg using 1
    · funext n
      simp [f]
    · field_simp [h0.ne',show (p:ℝ)-1 ≠ 0 by linarith]
  have ha := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf (@hm)
    (fun {p} hp => (gp hp).summable.norm) S
  have ht : (∑' b : Nat.factoredNumbers S, f b) =
      ∏ p ∈ S, (p:ℝ)/(p-1) := by
    rw [ha.2.tsum_eq]
    simp only [Finset.filter_true_of_mem hS]
    exact Finset.prod_congr rfl (fun p hp => (gp (hS p hp)).tsum_eq)
  let inc (b : B) : Nat.factoredNumbers S := ⟨b.val,Nat.mem_factoredNumbers'.mpr (hB _ b.property)⟩
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun t : Nat.factoredNumbers S => (t:ℕ)) h)
  have withTypes := ha.2.summable.sum_le_tsum (s := B.attach.image inc)
    (fun (b : Nat.factoredNumbers S) _ => by dsimp [f]; positivity)
  rw [Finset.sum_image (fun _ _ _ _ h => inj h),ht] at withTypes
  change ∑ b ∈ B.attach, f b.val ≤ _ at withTypes
  rw [Finset.sum_attach] at withTypes
  unfold euler
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact withTypes

theorem nonunit_recip (B S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hB : ∀ b∈B, ∀ q, q.Prime → q∣b → q∈S) (h1 : 1 ∉ B) :
    ∑ b ∈ B, (1:ℚ)/b ≤ euler S - 1 := by
  have h := smooth_recip (insert 1 B) S hS (by
    intro b hb q hq hd
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hq.not_dvd_one hd).elim
    · exact hB b hb q hq hd)
  rw [Finset.sum_insert h1] at h
  simp only [Nat.cast_one,div_one] at h
  linarith

end FreiMass

namespace FreiMass
open scoped BigOperators

private theorem geometric (T : Finset ℕ) (f : ℕ → ℕ) (c : ℚ) (hc : 0≤c)
    (h : ∀ q∈T, ∃ i, f i=q ∧ w q ≤ c*(1/4)^i) :
    ∑ q∈T, w q ≤ c*(4/3) := by
  classical
  choose! k hk using h
  let N := T.sup k + 1
  have inj : Set.InjOn k (T : Set ℕ) := fun x hx y hy he =>
    (hk x hx).1.symm.trans ((congrArg f he).trans (hk y hy).1)
  have sub : T.image k ⊆ Finset.range N := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hq))
  calc
    _ ≤ ∑ q∈T, c*(1/4:ℚ)^(k q) := Finset.sum_le_sum fun q hq => (hk q hq).2
    _ = ∑ i∈T.image k, c*(1/4:ℚ)^i := by rw [Finset.sum_image inj]
    _ ≤ ∑ i∈Finset.range N, c*(1/4:ℚ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      have hg := geom_sum_mul_neg (1/4:ℚ) N
      have hn : 0≤(1/4:ℚ)^N := by positivity
      linarith

def oddpart (q : ℕ) := ordCompl[2] (q+1)

private theorem powers {q : ℕ} (hp : q.Prime) (hr : q%3=1) :
    ∃ a : ℕ, 0<a ∧ q+1=2^a * oddpart q := by
  refine ⟨(q+1).factorization 2,?_,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  apply Nat.prime_two.factorization_pos_of_dvd (by omega)
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private theorem envelope {q b i : ℕ} (hp : q.Prime) (hb : 2<b) (h : b*4^i ≤ q+1) :
    w q ≤ (2/((b:ℚ)-2))*(1/4)^i := by
  have Q := (weight_basic hp.two_le).2
  apply Q.trans
  have B : (2:ℚ)<b := by exact_mod_cast (show 2<b by omega)
  have H : (b:ℚ)*4^i ≤ q+1 := by exact_mod_cast h
  have P : (1:ℚ)≤4^i := one_le_pow₀ (by norm_num)
  have q' : (2:ℚ)≤q := by exact_mod_cast hp.two_le
  rw [one_div_pow, mul_one_div, div_div]
  unfold geo
  rw [div_le_div_iff₀ (by linarith) (by exact mul_pos (by linarith) (by positivity))]
  nlinarith

theorem mixed_fiber (T : Finset ℕ) {b : ℕ} (hb : 7≤b)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=b) :
    ∑ q∈T,w q ≤ (14/9)*(1/b) := by
  let code (i : ℕ) := if (2*b*4^i)%3=2 then 2*b*4^i-1 else 4*b*4^i-1
  have h := geometric T code ((7/6:ℚ)/b) (by positivity) (by
    intro q hq
    obtain ⟨hp,hr,hbq⟩ := ht q hq
    obtain ⟨a,ha,he⟩ := powers hp hr
    rw [hbq] at he
    let i := (a-1)/2
    have hcase : a=1+2*i ∨ a=2+2*i := by dsimp [i]; omega
    have sq : q+1=2*b*4^i ∨ q+1=4*b*4^i := by
      rcases hcase with H|H <;> rw [H,pow_add,pow_mul] at he
      · left; rw [he]; ring
      · right; rw [he]; ring
    have H : 2*b*4^i≤q+1 := by
      rcases sq with h|h
      · exact h.ge
      · rw [h]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b (by decide : 2≤4))
    refine ⟨i,?_,?_⟩
    · rcases sq with h|h
      · have hm : (2*b*4^i)%3=2 := by rw [← h]; omega
        unfold code
        rw [if_pos hm,←h]; omega
      · have hm : (2*b*4^i)%3≠2 := by
          have eq : 4*b*4^i=2*(2*b*4^i) := by ring
          rw [eq] at h
          omega
        unfold code
        rw [if_neg hm,←h]; omega
    · have cap := envelope hp (show 2<2*b by omega) H
      have b' : (7:ℚ)≤b := by exact_mod_cast hb
      apply cap.trans (mul_le_mul_of_nonneg_right _ (by positivity))
      push_cast
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith)
  convert h using 1; ring

theorem pure_tail (T : Finset ℕ)
    (ht : ∀ q∈T, q.Prime ∧ q%3=1 ∧ oddpart q=1 ∧ q≠7 ∧ q≠31) :
    ∑ q∈T,w q ≤ 4/189 := by
  have h := geometric T (fun i=>128*4^i-1) (2/126) (by norm_num) (by
    intro q hq
    obtain ⟨hp,hr,hb,h7,h31⟩ := ht q hq
    obtain ⟨a,ha,he⟩ := powers hp hr
    rw [hb,mul_one] at he
    have hpar : a%2=1 := by
      by_contra! hh
      have hh' : a=2*(a/2) := by omega
      have hm := congrArg (fun v : ℕ => v%3) he
      change (q+1)%3=2^a%3 at hm
      rw [hh',pow_mul,Nat.pow_mod] at hm
      norm_num at hm
      omega
    have hmin : 7≤a := by
      have hp2 := hp.two_le
      by_contra! h
      interval_cases a <;> norm_num at he ha hpar <;> omega
    let i := (a-7)/2
    have hi : a=7+2*i := by dsimp [i]; omega
    have sq : q+1=128*4^i := by rw [he,hi,pow_add,pow_mul]; norm_num
    refine ⟨i,by simp [←sq],?_⟩
    convert envelope hp (show 2<128 by decide) sq.ge using 1
    norm_num)
  linarith

end FreiMass

namespace FreiMass
open scoped BigOperators

def base (S : Finset ℕ) : ℚ :=
  (if 7 ∈ S then 0 else 23940/100000) + 5277/100000 + 4/189

theorem root_mass (R S : Finset ℕ)
    (hr : ∀ q∈R, q.Prime ∧ q%3=1) (hs : ∀ p∈S, p.Prime ∧ 7≤p)
    (h7 : 7∈S → 7∉R)
    (supp : ∀ q∈R, ∀ p, p.Prime → p∣oddpart q → p∈S) :
    ∑ q∈R, w q ≤ base S + (14/9)*(euler S-1) := by
  classical
  let U := R.filter (fun q=>oddpart q≠1)
  let V := R.filter (fun q=>oddpart q=1)
  let B := U.image oddpart
  have bd (b : ℕ) (hb : b∈B) : 7≤b := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq
    have hpos : 0<oddpart q := Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)
    have hh := Nat.minFac_prime hn
    have hd := Nat.minFac_dvd (oddpart q)
    exact (hs _ (supp q hm _ hh hd)).2.trans (Nat.le_of_dvd hpos hd)
  have total := nonunit_recip B S (fun p hp => (hs p hp).1) (by
    intro b hb p hp hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact supp q (Finset.mem_filter.mp hq).1 p hp hd) (by
    intro h; have := bd 1 h; omega)
  have mixed : ∑ q∈U,w q ≤ (14/9)*(euler S-1) := calc
    _ = ∑ b∈B, ∑ q∈U.filter (fun q=>oddpart q=b),w q :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem oddpart) w).symm
    _ ≤ ∑ b∈B,(14/9:ℚ)*(1/b) := by
      apply Finset.sum_le_sum
      intro b hb
      apply mixed_fiber _ (bd b hb)
      intro q hq
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hq
      exact ⟨(hr q (Finset.mem_filter.mp hm).1).1,(hr q (Finset.mem_filter.mp hm).1).2,he⟩
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left total (by norm_num)
  have tail := pure_tail ((V.erase 7).erase 31) (by
    intro q hq
    obtain ⟨h31,hm⟩ := Finset.mem_erase.mp hq
    obtain ⟨h77,hm⟩ := Finset.mem_erase.mp hm
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
    exact ⟨(hr q hm).1,(hr q hm).2,he,h77,h31⟩)
  have s31 : ∑ q∈V.erase 7,w q ≤ 5277/100000+4/189 := by
    by_cases h : 31∈V.erase 7
    · rw [← Finset.add_sum_erase _ w h]
      rw [show w 31 = 5277/100000 by norm_num [w]]
      linarith
    · rw [Finset.erase_eq_of_notMem h] at tail
      linarith
  have pure : ∑ q∈V,w q ≤ base S := by
    unfold base
    by_cases h : 7∈V
    · have H : 7∉S := fun hS => h7 hS (Finset.mem_filter.mp h).1
      rw [if_neg H,← Finset.add_sum_erase _ w h]
      rw [show w 7 = 23940/100000 by norm_num [w]]
      linarith
    · rw [Finset.erase_eq_of_notMem h] at s31
      split <;> linarith
  have split := Finset.sum_filter_add_sum_filter_not R (fun q=>oddpart q=1) w
  change (∑ q∈V,w q)+(∑ q∈U,w q)=_ at split
  linarith

theorem forest (P S : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p%3=1) (hS : ∀ p∈S, p.Prime ∧ 7≤p)
    (h7 : 7∈S → 7∉P)
    (hdiv : ∀ p∈P, ∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈S ∨ q∈P)
    (hunique : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) :
    (∑ p∈P,(1:ℚ)/p) ≤ base S + (14/9)*(euler S-1) := by
  classical
  let g : ℕ → ℕ := fun p => if h : ∃ r∈P, r∣p+1 then Classical.choose h else 0
  have gs (p : ℕ) (h : ∃ r∈P, r∣p+1) : g p∈P ∧ g p∣p+1 := by
    simpa only [g,dif_pos h] using Classical.choose_spec h
  have gd (p : ℕ) (hg : g p∈P) : g p∣p+1 := by
    by_cases h : ∃ r∈P, r∣p+1
    · exact (gs p h).2
    · have h0 : 0∈P := by simpa [g,h] using hg
      exact (Nat.not_prime_zero (hP 0 h0).1).elim
  have pp (p : ℕ) (hp : p∈P) : p≠2 := by
    have := (hP p hp).2
    omega
  have step : (∑ p ∈ P, inv p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), w p := by
    apply root_bound P g inv w
    · intro p hp q hq hgp he
      exact hunique (g p) hgp p hp q hq (gd p hgp) (he.symm ▸ gd q (he ▸ hgp))
    · intro p hp
      exact (weight_basic (hP p hp).1.two_le).1
    · intro p hp hgp
      obtain ⟨d,hd⟩ := gd p hgp
      have hpr := (hP p hp).1
      have hgr := (hP (g p) hgp).1
      have hm : p%3=1 := (hP p hp).2
      have hgm : (g p)%3=1 := (hP (g p) hgp).2
      have h2p := Nat.odd_iff.mp (hpr.odd_of_ne_two (pp p hp))
      have h2g := Nat.odd_iff.mp (hgr.odd_of_ne_two (pp (g p) hgp))
      have m2 := congrArg (fun n : ℕ => n%2) hd
      have m3 := congrArg (fun n : ℕ => n%3) hd
      change (p+1)%2 = (g p*d)%2 at m2
      change (p+1)%3 = (g p*d)%3 at m3
      rw [Nat.mul_mod,h2g,one_mul,Nat.mod_mod] at m2
      rw [Nat.mul_mod,hgm,one_mul,Nat.mod_mod] at m3
      have h6 : d%6=2 := by omega
      apply weight_edge hgr.two_le hpr h6
      exact (Nat.mul_comm d (g p)).trans hd.symm
  apply step.trans (root_mass _ S (fun q hq => hP q (Finset.mem_filter.mp hq).1) hS
    (fun hh hm => h7 hh (Finset.mem_filter.mp hm).1) ?_)
  intro q hq p hp hd
  obtain ⟨hm,hout⟩ := Finset.mem_filter.mp hq
  have hn : p≠2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) hd
  have dv := hd.trans (Nat.ordCompl_dvd (q+1) 2)
  exact (hdiv q hm p hp hn dv).resolve_right fun h => hout (gs q ⟨p,h,dv⟩).1

end FreiMass

namespace FreiMass
open scoped BigOperators

theorem product_exponential (T : Finset ℕ) (v : ℕ → ℚ) (D : ℚ)
    (hv : ∀p∈T,0≤v p) (hd : D<128) (hs : ∑p∈T,v p ≤ D) :
    ∏ p∈T,(1+v p) ≤ ((1-D/128)⁻¹)^128 := by
  have hd' : (D:ℝ)<128 := by exact_mod_cast hd
  have hs' : ∑ p∈T, (v p:ℝ) ≤ (D:ℝ) := by exact_mod_cast hs
  have h := Finset.prod_le_prod (s := T)
    (f := fun p => 1+(v p:ℝ)) (g := fun p => Real.exp (v p))
    (fun p hp => by
      have h0 : (0:ℝ)≤v p := by exact_mod_cast hv p hp
      linarith)
    (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (v p:ℝ))
  rw [← Real.exp_sum] at h
  have hE := Real.add_one_le_exp (-((D:ℝ)/128))
  rw [Real.exp_neg] at hE
  have z : 0< -((D:ℝ)/128)+1 := by linarith
  rw [le_inv_comm₀ z (Real.exp_pos _)] at hE
  have upper : Real.exp (D:ℝ) ≤ ((1-(D:ℝ)/128)⁻¹)^128 := calc
    _ = Real.exp ((128:ℕ)*((D:ℝ)/128)) := by congr 1; push_cast; ring
    _ = _ := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by simpa [sub_eq_add_neg,add_comm] using hE) _
  exact_mod_cast h.trans ((Real.exp_le_exp.mpr hs').trans upper)

end FreiMass

namespace FreiMass
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

theorem saturation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1+(1:ℚ)/(p^n.factorization p)))=2 := by
  have hp := prod_eq_two_mul hn
  have hn0 := hn.2.ne'
  have hd := Nat.prod_primeFactors_pow_factorization hn0
  have hprod : ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) = 2*n := by exact_mod_cast hp
  have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by exact_mod_cast hd.symm
  have nonzero (p : ℕ) (h : p∈n.primeFactors) : (p:ℚ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)
  calc
    _ = ∏ p ∈ n.primeFactors, ((1+(p:ℚ)^n.factorization p)/((p:ℚ)^n.factorization p)) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [nonzero p h]
      ring
    _ = _ := by
      rw [Finset.prod_div_distrib,hprod,hden]
      field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn0]

theorem shift_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P S : Finset ℕ) (hP : ∀ p, p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p∉S)
    (h1 : ∀ p∈P, n.factorization p=1) :
    (∀ q∈P, ∀ t, t.Prime → t≠2 → t∣q+1 → t∈S ∨ t∈P) ∧
    (∀ t∈P, ∀ x∈P, ∀ y∈P, t∣x+1 → t∣y+1 → x=y) := by
  let F (p : ℕ) := 1+p^n.factorization p
  have bal : ∏ p ∈ n.primeFactors, F p = 2*n := prod_eq_two_mul hn
  have f (p : ℕ) (h : p∈P) : F p=p+1 := by simp [F,h1 p h,Nat.add_comm]
  constructor
  · intro q hq t htp ht2 htd
    by_cases ht : t∈S
    · exact Or.inl ht
    apply Or.inr <| (hP t).2 ⟨?_,ht2,ht⟩
    have dv := Finset.dvd_prod_of_mem F ((hP q).1 hq).1
    rw [bal,f q hq] at dv
    have htn := (htp.dvd_mul.mp (htd.trans dv)).resolve_left (by
      intro hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      have := htp.two_le
      omega)
    exact Nat.mem_primeFactors.mpr ⟨htp,htn,hn.2.ne'⟩
  · intro t ht x hx y hy htx hty
    by_contra hxy
    have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ((hP _).1 hx).1
      · exact ((hP _).1 hy).1
    have dv := Finset.prod_dvd_prod_of_subset _ _ F sub
    rw [bal,Finset.prod_pair hxy,f x hx,f y hy] at dv
    have dsq : t^2 ∣ 2*n := (show t^2 ∣ (x+1)*(y+1) by
      simpa only [pow_two] using Nat.mul_dvd_mul htx hty).trans dv
    have htp := Nat.prime_of_mem_primeFactors ((hP t).1 ht).1
    have cop : t.Coprime 2 := (Nat.coprime_primes htp Nat.prime_two).mpr ((hP t).1 ht).2.1
    have hd : t^2 ∣ n := (cop.pow_left 2).dvd_of_dvd_mul_left dsq
    have hg := (htp.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    have := h1 t ht
    omega

end FreiMass

namespace FreiMass
open scoped BigOperators

private theorem complement_product (A : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p∈A, 0≤f p ∧ f p≤1) :
    1 - ∑ p∈A, f p ≤ ∏ p∈A, (1-f p) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    have h := hf a (Finset.mem_insert_self a s)
    have z : 0≤∑ p∈s,f p := Finset.sum_nonneg fun p hp => (hf p (Finset.mem_insert_of_mem hp)).1
    have h' := ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    nlinarith

/-- The primorial bound controls the number of support primes in the interval [k,12k].
The rest of the support has cardinality at most k. -/
theorem packing (S : Finset ℕ) (hS : ∀p∈S,p.Prime ∧ S.card+3≤p)
    (hk : 2^256 ≤ S.card) : euler S ≤ 96/79 := by
  classical
  let k := S.card
  let T := S.filter (fun p=>p≤12*k)
  have hpos : 0<k := lt_of_lt_of_le (by positivity : 0<2^256) hk
  have hsub : T⊆S := Finset.filter_subset _ _
  have sub : T⊆(Finset.range (12*k+1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega),
      (hS p (hsub hp)).1⟩
  have count : 32*T.card ≤ 3*k := by
    have lower : (2^256:ℕ)^T.card ≤ ∏ p∈T,p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' (fun p hp => hk.trans (by have := (hS p (hsub hp)).2; omega))
    have upper : ∏ p∈T,p ≤ primorial (12*k) :=
      Finset.prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
    have H := lower.trans (upper.trans (primorial_le_four_pow (12*k)))
    rw [← pow_mul,show (4:ℕ)=2^2 by decide,← pow_mul] at H
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp H
    omega
  have K : (0:ℚ)<k := by exact_mod_cast hpos
  have localSum : (∑p∈T,(1:ℚ)/p) ≤ 3/32 := calc
    _ ≤ ∑ _p∈T,(1:ℚ)/k := Finset.sum_le_sum (fun p hp =>
      div_le_div_of_nonneg_left (by norm_num) K (by exact_mod_cast (show k≤p by
        have := (hS p (hsub hp)).2; dsimp [k]; omega)))
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [mul_one_div,div_le_div_iff₀ K (by norm_num)]
      exact_mod_cast (by omega : T.card*32 ≤ 3*k)
  have tail : (∑p∈S\T,(1:ℚ)/p) ≤ 1/12 := calc
    _ ≤ ∑ _p∈S\T, (1:ℚ)/(12*k) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hp
      have h : 12*k≤p := by by_contra! hh; exact ht (Finset.mem_filter.mpr ⟨hs,hh.le⟩)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have c : (S\T).card ≤ k := Finset.card_le_card Finset.sdiff_subset
      have c' : ((S\T).card:ℚ) ≤ k := by exact_mod_cast c
      linarith
  have split := Finset.sum_sdiff hsub (f:=fun p : ℕ => (1:ℚ)/p)
  have H := complement_product S (fun p => (1:ℚ)/p) (by
    intro p hp
    have p2 : (2:ℚ)≤p := by exact_mod_cast (hS p hp).1.two_le
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩)
  have lower : (79/96:ℚ) ≤ ∏ p∈S,(1-(1:ℚ)/p) := by linarith
  have eq : euler S = (∏ p∈S,(1-(1:ℚ)/p))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have p2 : (2:ℚ)≤p := by exact_mod_cast (hS p hp).1.two_le
    field_simp [show (p:ℚ) ≠ 0 by linarith,show (p:ℚ)-1 ≠0 by linarith]
  rw [eq,inv_le_comm₀ (by linarith) (by norm_num)]
  norm_num
  simpa only [one_div] using lower

end FreiMass

namespace FreiMass
open scoped BigOperators

theorem bounded : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H1_R1.H2 := by
  classical
  refine ⟨2^256,?_⟩
  intro n S hn h3 hS _ hmin _ _ ha _
  by_contra! hk
  have big : 5≤S.card := by
    have h : 256 < (2:ℕ)^256 := Nat.lt_pow_self (by decide : 1<2)
    omega
  have cap := packing S (fun p hp => ⟨((hS p).1 hp).1,hmin p hp⟩) hk.le
  have branch := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn hS h3
  let O := n.primeFactors.erase 2
  let P := O \ S
  let v (p : ℕ) := (1:ℚ)/((p:ℚ)^n.factorization p)
  have subS : S ⊆ O := by
    intro p hp
    obtain ⟨pr,ne,sq⟩ := (hS p).1 hp
    exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have pos (p : ℕ) (hp : p∈n.primeFactors) : 0<n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hP (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p∉S := by
    simp [P,O, and_left_comm, and_assoc, and_comm]
  have one (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨hm,hs⟩ := Finset.mem_sdiff.mp hp
    have := pos p (Finset.mem_erase.mp hm).2
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hm).2
    have h : ¬2≤n.factorization p := fun he => hs ((hS p).2
      ⟨pr,(Finset.mem_erase.mp hm).1,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    omega
  have good (p : ℕ) (hp : p∈P) : p.Prime ∧ p%3=1 := by
    obtain ⟨hm',hne,_⟩ := (hP p).1 hp
    exact ⟨Nat.prime_of_mem_primeFactors hm',branch.2.2.1 p hm' hne (one p hp)⟩
  have large (p : ℕ) (hp : p∈S) : p.Prime ∧ 7≤p :=
    ⟨((hS p).1 hp).1,by have := hmin p hp; omega⟩
  obtain ⟨divs,unique⟩ := shift_sources hn P S hP one
  have simple := forest P S good large (fun hs hp => (Finset.mem_sdiff.mp hp).2 hs) divs unique
  have repeated := nonunit_recip S S (fun p hp => (large p hp).1) (by
    intro p hp t ht hd
    exact ((Nat.prime_dvd_prime_iff_eq ht (large p hp).1).mp hd).symm ▸ hp)
    (fun h => Nat.not_prime_one (large 1 h).1)
  have sumS : ∑p∈S,v p ≤ (1/7)*(euler S-1) := calc
    _ ≤ ∑p∈S,(1/7:ℚ)*(1/p) := by
      apply Finset.sum_le_sum
      intro p hp
      have l : (7:ℚ)≤p := by exact_mod_cast (large p hp).2
      have pow : (p:ℚ)^2 ≤ (p:ℚ)^n.factorization p :=
        pow_le_pow_right₀ (by linarith) ((((hS p).1 hp).1.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS p).1 hp).2.2)
      change (1:ℚ)/((p:ℚ)^n.factorization p) ≤ _
      rw [one_div_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left repeated (by norm_num)
  have split := Finset.sum_sdiff subS (f:=v)
  change (∑p∈P,v p)+(∑p∈S,v p)=∑p∈O,v p at split
  have simple' : (∑p∈P,v p) = ∑p∈P,(1:ℚ)/p := Finset.sum_congr rfl (fun p hp => by simp [v,one p hp])
  have mass : ∑p∈O,v p ≤ base S + (14/9+1/7)*(euler S-1) := by
    rw [simple'] at split
    linarith
  have ha' : 50 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2 : 2∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have eq := saturation hn
  change (∏p∈n.primeFactors, (1+v p))=2 at eq
  rw [← Finset.mul_prod_erase _ _ h2] at eq
  change (1+v 2)*(∏p∈O,(1+v p))=2 at eq
  have d2 : (2:ℚ)^20 ≤ (2:ℚ)^n.factorization 2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have top : 1+v 2 ≤ 1+1/(2:ℚ)^20 := by
    apply add_le_add_right
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) d2
  have impossible (D : ℚ) (hd : D<128) (hd' : ∑p∈O,v p ≤ D)
      (hh : (1+1/(2:ℚ)^20)*((1-D/128)⁻¹)^128 < 2) : False := by
    have h := product_exponential O v D (fun _ _ => by dsimp [v]; positivity) hd hd'
    have b := mul_le_mul top h (Finset.prod_nonneg (fun _ _ => by dsimp [v]; positivity)) (by norm_num)
    rw [eq] at b
    exact (not_lt_of_ge b) hh
  apply impossible (39166039/56700000) (by norm_num) _ (by norm_num)
  unfold base at mass
  split at mass <;> linarith

end FreiMass

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H1_R1.H2 := FreiMass.bounded

import OMAStatements.S_oeis_a225868
import Mathlib.Tactic

namespace OMA.R_oeis_a225868_R1
open OMA.S_oeis_a225868

/-- A uniform exclusion for every possible exception identified in the OEIS entry. -/
theorem obstruction (t : ℕ) : ¬ InSeq ((60*t+37)^3-2) := by
  let m := (60*t+37)^3-2
  let a := 20*t+13
  let b := 1200*t^2+1440*t+433
  have hm : m = 216000*t^3+399600*t^2+246420*t+50651 := by
    dsimp [m]; have : (60*t+37)^3 = 216000*t^3+399600*t^2+246420*t+50653 := by ring
    omega
  have hfac : m+10 = 9*a*b := by rw [hm]; dsimp [a,b]; ring
  have hb : 3 < b := by dsimp [b]; omega
  have ha : 3 < a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a,b]; omega
  let s : Finset ℕ := {9, 3*a, 3*b, a*b}
  have h12 : 9 < 3*a := by omega
  have h23 : 3*a < 3*b := by omega
  have h34 : 3*b < a*b := Nat.mul_lt_mul_of_pos_right ha (by omega)
  have hs : s.card = 4 := by
    dsimp [s]; simp [ne_of_lt h12, ne_of_lt h23, ne_of_lt h34,
      ne_of_lt (h12.trans h23), ne_of_lt (h23.trans h34), ne_of_lt ((h12.trans h23).trans h34)]
  have hsub : s ⊆ (m+10).divisors.filter (fun d => 1 < d ∧ 10 ∣ m+d) := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    have test (d : ℕ) (h : d ∣ 9*a*b) (hd : 1 < d) (hres : 10 ∣ m+d) :
        d ∈ (m+10).divisors.filter (fun x => 1 < x ∧ 10 ∣ m+x) := by
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸ h, by omega⟩, hd, hres⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact test _ ⟨a*b, by ring⟩ (by omega) (by
        rw [hm]; exact ⟨21600*t^3+39960*t^2+24642*t+5066, by ring⟩)
    · exact test _ ⟨3*b, by ring⟩ (by omega) (by
        rw [hm]; dsimp [a]; exact ⟨21600*t^3+39960*t^2+24648*t+5069, by ring⟩)
    · exact test _ ⟨3*a, by ring⟩ (by omega) (by
        rw [hm]; dsimp [b]; exact ⟨21600*t^3+40320*t^2+25074*t+5195, by ring⟩)
    · exact test _ ⟨9, by ring⟩ (by omega) (by
        rw [hm]; dsimp [a,b]; exact ⟨24000*t^3+44400*t^2+27380*t+5628, by ring⟩)
  have hc : 4 ≤ cnt m 10 := hs ▸ Finset.card_le_card hsub
  have hk : 10 ∈ Finset.Icc 2 ((m-2)/2) := by rw [hm]; simp; omega
  have hf : cnt m 10 ≤ f m := Finset.le_sup (f := cnt m) hk
  change f m ≠ 3
  omega


private theorem k3 (m u v c : ℕ) (hm : InSeq m) (hm8 : 8 ≤ m)
    (hfac : m+3 = 2*u*v) (hm3 : m%3 = 2) (hu : u%3 = 1) (hv : v%3 = 1)
    (hc : c%3 = 1) (hc2 : c ∣ 2*u) (hc1 : 1<c) (hcu : c<u) (huv : u<v) : False := by
  let s : Finset ℕ := {c,u,v,c*v}
  have hvp : v < c*v := by nlinarith
  have hs : s.card=4 := by
    simp [s,ne_of_lt hcu,ne_of_lt huv,ne_of_lt hvp,ne_of_lt (hcu.trans huv),
      ne_of_lt (huv.trans hvp),ne_of_lt ((hcu.trans huv).trans hvp)]
  have hsub : s ⊆ (m+3).divisors.filter (fun d => 1<d ∧ 3 ∣ m+d) := by
    have mem (d : ℕ) (h1 : 1<d) (hmod : d%3=1) (hdv : d ∣ 2*u*v) :
        d ∈ (m+3).divisors.filter (fun x => 1<x ∧ 3 ∣ m+x) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸ hdv, by omega⟩,h1,by omega⟩
    intro d hd; simp only [s,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact mem _ hc1 hc (hc2.trans (dvd_mul_right _ _))
    · exact mem _ (by omega) hu ⟨2*v,by ring⟩
    · exact mem _ (by omega) hv (dvd_mul_left _ _)
    · exact mem _ (by omega) (by rw [Nat.mul_mod,hc,hv]) (by obtain ⟨w,hw⟩ := hc2; exact ⟨w,by rw [hw]; ring⟩)
  have bound : 4 ≤ cnt m 3 := hs ▸ Finset.card_le_card hsub
  have hk : 3 ∈ Finset.Icc 2 ((m-2)/2) := by simp; omega
  have hf : cnt m 3 ≤ f m := Finset.le_sup (f:=cnt m) hk
  change f m = 3 at hm; omega

private theorem exclude7 (t : ℕ) : ¬ InSeq ((12*t+19)^3-2) := by
  intro hm
  let m := (12*t+19)^3-2
  let u := 6*t+10
  let v := 144*t^2+444*t+343
  have he : m = 1728*t^3+8208*t^2+12996*t+6857 := by
    have hh : (12*t+19)^3=1728*t^3+8208*t^2+12996*t+6859 := by ring
    dsimp [m]; omega
  apply k3 m u v 4 hm
  · rw [he]; omega
  · rw [he]; dsimp [u,v]; ring
  · rw [he]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · decide
  · exact ⟨3*t+5,by dsimp [u]; ring⟩
  · decide
  · dsimp [u]; omega
  · dsimp [u,v]; omega

private theorem exclude49 (t : ℕ) : ¬ InSeq ((60*t+49)^3-2) := by
  intro hm
  let m := (60*t+49)^3-2
  let u := 30*t+25
  let v := 3600*t^2+5820*t+2353
  have he : m = 216000*t^3+529200*t^2+432180*t+117647 := by
    have hh : (60*t+49)^3=216000*t^3+529200*t^2+432180*t+117649 := by ring
    dsimp [m]; omega
  apply k3 m u v 10 hm
  · rw [he]; omega
  · rw [he]; dsimp [u,v]; ring
  · rw [he]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · decide
  · exact ⟨6*t+5,by dsimp [u]; ring⟩
  · decide
  · dsimp [u]; omega
  · dsimp [u,v]; omega

/-- A prime cube in the sequence must have base `1` or `37` modulo sixty. -/
theorem two_residues (m q : ℕ) (hm : InSeq m) (hp : m.Prime) (hq : q.Prime)
    (h : m+2=q^3) : q%60=1 ∨ q%60=37 := by
  have hm' : m = q^3-2 := by omega
  have hq8 : 8≤q := by
    by_contra! small
    interval_cases q <;> norm_num at hq <;> subst m <;> norm_num at hp
  have odd := hq.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩ := odd
  have small (p : ℕ) (pp : p.Prime) (lt : p < m) : ¬ p ∣ m := by
    intro hd; rcases (Nat.dvd_prime hp).mp hd with h|h <;> have := pp.two_le <;> omega
  have hq3 : q%3≠0 := by
    intro hh; have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hh
    rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega
  have hq5 : q%5≠0 := by
    intro hh; have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero hh
    rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega
  have hm5 : 5 < m := by nlinarith [Nat.pow_le_pow_left hq8 3]
  have good3 : q%3 ≠ 2 := by
    intro hh
    have hg : (m+2)%3=2 := by rw [h,Nat.pow_mod,hh]
    exact small 3 (by decide) (by omega) (by omega)
  have good5 : q%5 ≠ 3 := by
    intro hh
    have hg : (m+2)%5=2 := by rw [h,Nat.pow_mod,hh]
    exact small 5 (by decide) hm5 (by omega)
  have good7 : q%12 ≠ 7 := by
    intro hh
    have eq : q = 12*((q-19)/12)+19 := by omega
    exact exclude7 ((q-19)/12) (by rwa [← eq, ← hm'])
  have good49 : q%60 ≠ 49 := by
    intro hh
    have eq : q = 60*(q/60)+49 := by omega
    exact exclude49 (q/60) (by rwa [← eq, ← hm'])
  have parity : q % 2 = 1 := by omega
  have mod2 := Nat.mod_mod_of_dvd q (by decide : 2 ∣ 60)
  have mod3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 60)
  have mod5 := Nat.mod_mod_of_dvd q (by decide : 5 ∣ 60)
  have mod12 := Nat.mod_mod_of_dvd q (by decide : 12 ∣ 60)
  have lim := Nat.mod_lt q (by decide : 0 < 60)
  generalize hrem : q%60 = a at *
  interval_cases a <;> norm_num at * <;> omega



private theorem factor_pair (m u v : ℕ) (hm : InSeq m) (hm8 : 8 ≤ m)
    (hfac : m+3=2*u*v) (hm3 : m%3=2) (hu3 : u%3=1) (hv3 : v%3=1)
    (hu2 : u%2=1) (hv2 : v%2=1) (hu : 1<u) (huv : u<v) (hnd : ¬u∣v) : u.Prime ∧ v.Prime := by
  have hv : 1<v := by omega
  have hprod : v<u*v := by nlinarith
  have prod3 : (u*v)%3=1 := by rw [Nat.mul_mod,hu3,hv3]
  have prod2 : (u*v)%2=1 := by rw [Nat.mul_mod,hu2,hv2]
  have forbid (x : ℕ) (hdx : x ∣ u*v) (hx : 1<x) (hxv : x<v) (hxu : x≠u) : False := by
    have hx3 : x%3 ≠ 0 := by
      intro h; have hd : 3 ∣ u*v := (Nat.dvd_of_mod_eq_zero h).trans hdx; omega
    let d := if x%3=1 then x else 2*x
    have hd1 : 1<d := by dsimp [d]; split <;> omega
    have hd3 : d%3=1 := by dsimp [d]; split <;> omega
    have hdu : d ≠ u := by dsimp [d]; split <;> omega
    have hdv : d ≠ v := by dsimp [d]; split <;> omega
    have hdp : d ≠ u*v := by dsimp [d]; split <;> omega
    have hdvd : d ∣ 2*u*v := by
      obtain ⟨w,hw⟩ := hdx
      dsimp [d]; split
      · exact ⟨2*w,by rw [mul_assoc,hw]; ring⟩
      · exact ⟨w,by rw [mul_assoc,hw]; ring⟩
    let s : Finset ℕ := {d,u,v,u*v}
    have hs : s.card=4 := by simp [s,hdu,hdv,hdp,ne_of_lt huv,ne_of_lt hprod,ne_of_lt (huv.trans hprod)]
    have mem (j : ℕ) (hj : 1<j) (hr : j%3=1) (hjd : j∣2*u*v) :
        j ∈ (m+3).divisors.filter (fun x => 1<x ∧ 3 ∣ m+x) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸ hjd,by omega⟩,hj,by omega⟩
    have hsub : s ⊆ (m+3).divisors.filter (fun x => 1<x ∧ 3 ∣ m+x) := by
      intro j hj; simp only [s,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · exact mem _ hd1 hd3 hdvd
      · exact mem _ hu hu3 ⟨2*v,by ring⟩
      · exact mem _ hv hv3 (dvd_mul_left _ _)
      · exact mem _ (by omega) prod3 ⟨2,by ring⟩
    have bound : 4 ≤ cnt m 3 := hs ▸ Finset.card_le_card hsub
    have hk : 3 ∈ Finset.Icc 2 ((m-2)/2) := by simp; omega
    have hf : cnt m 3 ≤ f m := Finset.le_sup (f:=cnt m) hk
    change f m = 3 at hm; omega
  constructor
  · by_contra hn
    obtain ⟨x,hd,hx,hxu⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ u) hn
    exact forbid x (hd.trans (dvd_mul_right _ _)) hx (by omega) (ne_of_lt hxu)
  · by_contra hn
    obtain ⟨x,hd,hx,hxv⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ v) hn
    exact forbid x (hd.trans (dvd_mul_left _ _)) hx hxv (by rintro rfl; exact hnd hd)

theorem residual_quartet (t : ℕ) (hm : InSeq ((60*t+61)^3-2)) :
    (30*t+31).Prime ∧ (3600*t^2+7260*t+3661).Prime := by
  let m := (60*t+61)^3-2
  let u := 30*t+31
  let v := 3600*t^2+7260*t+3661
  have he : m = 216000*t^3+658800*t^2+669780*t+226979 := by
    have h : (60*t+61)^3=216000*t^3+658800*t^2+669780*t+226981 := by ring
    dsimp [m]; omega
  apply factor_pair m u v hm
  · rw [he]; omega
  · rw [he]; dsimp [u,v]; ring
  · rw [he]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · dsimp [u]; omega
  · dsimp [u,v]; omega
  · intro hd
    have hv' : v = u*(120*t+118)+3 := by dsimp [u,v]; ring
    rw [hv'] at hd
    have h3 : u ∣ 3 := (Nat.dvd_add_iff_right (dvd_mul_right u (120*t+118))).mpr hd
    have := Nat.le_of_dvd (by decide : 0<3) h3
    dsimp [u] at this; omega


/-- Shevelev's classification by the number of prime factors of `m+2`. -/
def H1 : Prop := ∀ m : ℕ, InSeq m → m.Prime →
    (m + 2).Prime ∨ (m + 2).primeFactorsList.length = 2 ∨
      ∃ q : ℕ, q.Prime ∧ m + 2 = q^3

/-- Exclude the remaining prime quadruples with cube base `1` modulo sixty. -/
def H2 : Prop := ∀ t : ℕ, (30*t+31).Prime → (60*t+61).Prime →
    (3600*t^2+7260*t+3661).Prime → ((60*t+61)^3-2).Prime →
    ¬ OMA.S_oeis_a225868.InSeq ((60*t+61)^3-2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225868.main := by
  intro h₁ h₂ m hm hp
  rcases h₁ m hm hp with h | h | ⟨q, hq, heq⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    rcases two_residues m q hm hp hq heq with hr|hr
    · let t := (q-61)/60
      have hl := hq.two_le
      have hqform : 60*t+61 = q := by dsimp [t]; omega
      have he : (60*t+61)^3-2 = m := by rw [hqform, ← heq]; omega
      have hmem : OMA.S_oeis_a225868.InSeq ((60*t+61)^3-2) := he.symm ▸ hm
      obtain ⟨pr,pv⟩ := residual_quartet t hmem
      exact h₂ t pr (hqform.symm ▸ hq) pv (he.symm ▸ hp) hmem
    · have hqform : 60*(q/60)+37 = q := by omega
      have he : (60*(q/60)+37)^3-2 = m := by rw [hqform, ← heq]; omega
      exact obstruction (q/60) (he.symm ▸ hm)

end OMA.R_oeis_a225868_R1

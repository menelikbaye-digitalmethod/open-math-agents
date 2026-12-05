import OMAStatements.S_oeis_a379748

-- Credit: @minimumnz
/-!
Each multiplicity in A379748 occurs infinitely often. The written argument
in desk note #533989 proves the two avoidance estimates by, respectively,
an elementary congruence sieve and separation of rational slopes on conics.
The deduction below proves the exact finite height test, its realization
at arbitrary large prime multiples, the one-height extension rule and
induction for the original rectangle count.
-/
namespace OMA.R_oeis_a379748_R1
open Finset OMA.S_oeis_a379748
open Filter

/-- The small and moderate unwanted heights exclude fewer than half the progression. -/
def H1 : Prop := by
  classical
  let pair (h : ℕ) := h*(h+1)
  let medium (Q H M N : ℕ) : Finset ℕ := by
    classical
    exact (range (N^8)).filter fun j => ∃ h, H<h ∧ h≤N^7 ∧ pair h ∣ 3*Q*pair (1+M*(N^8+j))
  exact ∀ Q, 0<Q → ∃ H, 6*Q<H ∧ ∀ᶠ N : ℕ in Filter.atTop, 2*(medium Q H (12*(H+1).factorial) N).card < N^8

/-- The large unwanted heights exclude fewer than half the progression. -/
def H2 : Prop := by
  classical
  let pair (h : ℕ) := h*(h+1)
  let far (Q M N : ℕ) : Finset ℕ := by
    classical
    exact (range (N^8)).filter fun j => ∃ h, N^7<h ∧ h ≠ 1+M*(N^8+j) ∧ pair h ∣ 3*Q*pair (1+M*(N^8+j))
  exact ∀ Q M, 0<Q → 0<M → ∀ᶠ N : ℕ in Filter.atTop, 2*(far Q M N).card < N^8

set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379748.main := by
  classical
  intro hm hf
  let pair (h : ℕ) := h*(h+1)
  let test (Q h : ℕ) : Prop := pair h ∣ 6*Q ∧ 6*Q / pair h + h ≡ 1 [MOD 3]
  let S (Q : ℕ) : Finset ℕ := (Icc 1 (6*Q)).filter (fun h => decide (pair h ∣ 6*Q) && decide ((6*Q / pair h + h)%3 = 1))
  have memS {Q h : ℕ} (hQ : 0<Q) : h∈S Q ↔ 1≤h ∧ test Q h := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq]
    change (1≤h ∧ h≤6*Q) ∧ pair h ∣ 6*Q ∧ (6*Q/pair h+h)%3=1 ↔ _
    constructor
    · rintro ⟨⟨hp,_⟩,hd,hm⟩
      exact ⟨hp,hd,hm⟩
    · rintro ⟨hp,hd,hm⟩
      have h1 : h≤pair h := by dsimp [pair]; nlinarith
      exact ⟨⟨hp,h1.trans (Nat.le_of_dvd (by omega) hd)⟩,hd,hm⟩
  have size_one : S 1 = {1} := by decide

  have saturation {Q p : ℕ} (hQ : 0<Q) (hp : p.Prime) (big : 6*Q+3<p)
      (hp3 : p ≡ 1 [MOD 3]) : a (Q*p) = (S Q).card := by
    classical
    unfold a
    apply Finset.card_bij (fun u _ => u.2)
    · rintro ⟨w,h⟩ hu
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
      obtain ⟨⟨⟨hw,hw'⟩,⟨hh,hh'⟩⟩,hle,he⟩ := hu
      have ht : 6*Q*p = pair h * (3*w-h+1) := by simpa [pair,Nat.mul_assoc] using he
      have hpgt : h+1<p := by
        by_contra! hn
        have hbig : 6*Q<h := by omega
        have hlow : h≤3*w-h+1 := by omega
        have hs : 6*Q*p < h*(h+1) := by
          exact (Nat.mul_lt_mul_of_pos_right hbig hp.pos).trans_le (Nat.mul_le_mul_left h hn)
        dsimp [pair] at ht
        nlinarith [Nat.le_mul_of_pos_right (h*(h+1)) (show 0<3*w-h+1 by omega)]
      have cop : (pair h).Coprime p := by
        apply Nat.Coprime.mul_left
        · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
        · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hpgt)).symm
      have hd : pair h ∣ 6*Q := cop.dvd_of_dvd_mul_right (Dvd.intro _ ht.symm)
      have htpos : 0<pair h := by dsimp [pair]; positivity
      have eqf : 6*Q /pair h*p = 3*w-h+1 := by
        apply Nat.eq_of_mul_eq_mul_left htpos
        simpa only [←Nat.mul_assoc,Nat.mul_div_cancel' hd] using ht
      have hc := (hp3.mul_left (6*Q /pair h)).add_right h
      have hcon : (6*Q/pair h*p+h) ≡ 1 [MOD 3] := by
        rw [eqf,show 3*w-h+1+h=1+3*w by omega]
        simp [Nat.ModEq,Nat.add_mod]
      apply (memS hQ).2
      exact ⟨hh,hd, (by simpa using hc.symm.trans hcon)⟩
    · rintro ⟨w,h⟩ hu ⟨v,k⟩ hv eq
      change h=k at eq
      subst k
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu hv
      have htpos : 0<h*(h+1) := by have := hu.1.2.1; positivity
      have hc := Nat.eq_of_mul_eq_mul_left htpos (hu.2.2.symm.trans hv.2.2)
      have := hu.2.1
      have := hv.2.1
      congr 1
      omega
    · intro h hm
      obtain ⟨hh,hd,hc⟩ := (memS hQ).1 hm
      let z := 6*Q / pair h
      have htpos : 0<pair h := by dsimp [pair]; positivity
      have hprod : pair h*z=6*Q := Nat.mul_div_cancel' hd
      have hz : 0<z := Nat.div_pos (Nat.le_of_dvd (by omega) hd) htpos
      have hle : h≤6*Q := (show h≤pair h by dsimp [pair]; nlinarith).trans (Nat.le_of_dvd (by omega) hd)
      have hm3 : z*p+h ≡ 1 [MOD 3] := by
        simpa only [mul_one] using ((hp3.mul_left z).add_right h).trans (by simpa [z] using hc : z*1+h ≡ 1 [MOD 3])
      have h3 : 3∣z*p+h-1 := hm3.symm.dvd'
      let w := (z*p+h-1)/3
      have h3w : 3*w=z*p+h-1 := Nat.mul_div_cancel' h3
      have hpair : 2*h≤pair h := by dsimp [pair]; nlinarith
      have h2 : 2*h≤6*Q := hpair.trans (Nat.le_of_dvd (by omega) hd)
      have hzp : p≤z*p := Nat.le_mul_of_pos_left p hz
      have hw : h≤w := by omega
      have he : 6*(Q*p) = h*(h+1)*(3*w-h+1) := by
        rw [show 3*w-h+1=z*p by omega, ← Nat.mul_assoc (h*(h+1)) z p,show h*(h+1)*z=6*Q from hprod, Nat.mul_assoc]
      have wn : w ≤ Q*p := by
        have h2' : 2≤h*(h+1) := by nlinarith
        have hwh : 3*w-h+1 ≥ 2*w+1 := by omega
        by_cases h1 : h=1
        · subst h; simp at he; omega
        · have h6 : 6≤h*(h+1) := Nat.mul_le_mul (by omega : 2≤h) (by omega : 3≤h+1)
          nlinarith [Nat.mul_le_mul h6 hwh]
      refine ⟨(w,h),?_,rfl⟩
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
      exact ⟨⟨⟨by omega,wn⟩,⟨hh,hw.trans wn⟩⟩,hw,he⟩

  have realized (Q B : ℕ) (hQ : 0<Q) : ∃ n>B, a n=(S Q).card := by
    obtain ⟨p,hp,hgt,hcon⟩ := Nat.exists_prime_gt_modEq_one (6*Q+B+3) (by decide : 3≠0)
    exact ⟨Q*p,(show B<p by omega).trans_le (Nat.le_mul_of_pos_left p hQ),saturation hQ hp (by omega) hcon⟩
  have congr_test {Q L h : ℕ} (hh : 0<h) (hc : L ≡ 1 [MOD 3*pair h]) :
      test (Q*L) h ↔ test Q h := by
    have ht : 0<pair h := by dsimp [pair]; positivity
    have hmod := Nat.ModEq.of_dvd (show pair h ∣ 3*pair h from dvd_mul_left _ _) hc
    have hcop : (pair h).Coprime L := by
      rw [Nat.Coprime, Nat.gcd_rec]
      rw [show L % pair h = 1 % pair h from hmod]
      rw [←Nat.gcd_rec]
      simp
    have hc3 : L ≡ 1 [MOD 3] := hc.of_dvd (dvd_mul_right 3 _)
    have decomp (hd : pair h ∣ 6*Q) :
        6*(Q*L)/pair h=6*Q/pair h*L := by
      rw [←Nat.mul_assoc,Nat.mul_comm (6*Q) L,Nat.mul_div_assoc _ hd,Nat.mul_comm]
    have residue (hd : pair h ∣ 6*Q) :
        6*(Q*L)/pair h+h ≡ 6*Q/pair h+h [MOD 3] := by
      rw [decomp hd]
      simpa using (hc3.mul_left (6*Q/pair h)).add_right h
    constructor
    · rintro ⟨hd,hm⟩
      have h0 := hcop.dvd_of_dvd_mul_right (by simpa [Nat.mul_assoc] using hd : pair h ∣ 6*Q*L)
      exact ⟨h0,(residue h0).symm.trans hm⟩
    · rintro ⟨hd,hm⟩
      exact ⟨by simpa [Nat.mul_assoc] using dvd_mul_of_dvd_left hd L, (residue hd).trans hm⟩

  have added {Q l H : ℕ} (hq : 0<Q) (hH : 6*Q < H) (hl : H<l) (hl3 : l ≡ 1 [MOD 3])
      (div2 : 2 ∣ pair l)
      (low : ∀ h, 0<h → h≤H → pair l/2 ≡ 1 [MOD 3*pair h])
      (avoid : ∀ h, H<h → pair h ∣ 3*Q*pair l → h=l) :
      S (Q*(pair l/2)) = insert l (S Q) := by
    have hlp : 0<l := by omega
    have hpt : 0<pair l := by dsimp [pair]; positivity
    have hL : 0<pair l/2 := Nat.div_pos (Nat.le_of_dvd hpt div2) (by decide)
    have heq : 6*(Q*(pair l/2)) = pair l*(3*Q) := by
      have t := Nat.mul_div_cancel' div2
      calc
        _ = (2*(pair l/2))*(3*Q) := by ring
        _ = _ := by rw [t]
    have yes : l∈S (Q*(pair l/2)) := by
      apply (memS (Nat.mul_pos hq hL)).2
      refine ⟨hlp,?_,?_⟩
      · rw [heq]; exact dvd_mul_right _ _
      · rw [heq,Nat.mul_div_cancel_left _ hpt]
        exact (Nat.ModEq.modulus_mul_add (m:=3) (a:=Q) (b:=l)).trans hl3
    ext h
    rw [Finset.mem_insert]
    by_cases he : h=l
    · subst h; simp [yes]
    by_cases hh : h≤H
    · by_cases hh0 : 0<h
      · rw [memS (Nat.mul_pos hq hL),memS hq,congr_test hh0 (low h hh0 hh)]
        simp [he]
      · simp only [memS (Nat.mul_pos hq hL),memS hq,he,false_or]
        omega
    · have hnot : h ∉ S Q := by
        intro hqmem
        have h1 := ((memS hq).1 hqmem).2.1
        have h2 := Nat.le_of_dvd (by omega : 0<6*Q) h1
        have h3 : h ≤ pair h := by dsimp [pair]; nlinarith
        omega
      simp only [he,false_or,hnot,iff_false]
      intro hnew
      have hd := ((memS (Nat.mul_pos hq hL)).1 hnew).2.1
      rw [heq,Nat.mul_comm (pair l)] at hd
      exact he (avoid h (by omega) hd)
  have factor_low {H h : ℕ} (hh : 0<h) (hle : h≤H) : pair h ∣ (H+1).factorial := by
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_factorial hh (by omega)) (Nat.dvd_factorial (by omega) (by omega))

  have prep (H j : ℕ) :
      let M := 12*(H+1).factorial
      let l := 1+M*j
      l ≡ 1 [MOD 3] ∧ 2 ∣ pair l ∧
        ∀ h, 0<h → h≤H → pair l/2 ≡ 1 [MOD 3*pair h] := by
    dsimp only
    let f := (H+1).factorial
    let k := f*j
    change 1+12*f*j ≡ 1 [MOD 3] ∧ 2 ∣ pair (1+12*f*j) ∧ _
    have he : pair (1+12*f*j)=2*(1+18*k+72*k^2) := by dsimp [pair,k]; ring
    constructor
    · apply Nat.ModEq.symm
      apply Nat.modEq_of_dvd' (by omega)
      use 4*f*j
      simp <;> ring
    rw [he]
    refine ⟨dvd_mul_right _ _, ?_⟩
    intro h hh hle
    rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    obtain ⟨c,hc⟩ := factor_low hh hle
    have hkk : k=pair h*(c*j) := by dsimp [k,f]; rw [hc]; ring
    apply Nat.ModEq.symm
    apply Nat.modEq_of_dvd' (by omega)
    use 6*(c*j)+24*pair h*(c*j)^2
    rw [show 1+18*k+72*k^2-1=18*k+72*k^2 by omega,hkk]
    ring

  let medium (Q H M N : ℕ) : Finset ℕ := by
    classical
    exact (range (N^8)).filter fun j => ∃ h, H<h ∧ h≤N^7 ∧ pair h ∣ 3*Q*pair (1+M*(N^8+j))
  let far (Q M N : ℕ) : Finset ℕ := by
    classical
    exact (range (N^8)).filter fun j => ∃ h, N^7<h ∧ h ≠ 1+M*(N^8+j) ∧ pair h ∣ 3*Q*pair (1+M*(N^8+j))

  have grow (hm : ∀ Q, 0<Q → ∃ H, 6*Q<H ∧ ∀ᶠ N : ℕ in Filter.atTop,
        2*(medium Q H (12*(H+1).factorial) N).card < N^8)
      (hf : ∀ Q M, 0<Q → 0<M → ∀ᶠ N : ℕ in Filter.atTop, 2*(far Q M N).card < N^8)
      (Q : ℕ) (hq : 0<Q) : ∃ R, 0<R ∧ (S R).card=(S Q).card+1 := by
    classical
    obtain ⟨H,hH,med⟩ := hm Q hq
    let M := 12*(H+1).factorial
    have mp : 0<M := by dsimp [M]; positivity
    have g := hf Q M hq mp
    obtain ⟨N,hmN,hfN,hN⟩ := (med.and (g.and (Filter.eventually_gt_atTop H))).exists
    change 2*(medium Q H M N).card < N^8 at hmN
    have cardU := Finset.card_union_le (medium Q H M N) (far Q M N)
    have hlt : ((medium Q H M N) ∪ (far Q M N)).card < (range (N^8)).card := by
      rw [card_range]; omega
    obtain ⟨j,hj,hno⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_union,not_or] at hno
    let l := 1+M*(N^8+j)
    have nle : N≤N^8 := Nat.le_self_pow (by decide) _
    have hl : H<l := by
      have := Nat.le_mul_of_pos_left (N^8+j) mp
      dsimp [l]; omega
    obtain ⟨hl3,div2,low⟩ := prep H (N^8+j)
    have avo (h : ℕ) (hh : H<h) (hd : pair h ∣ 3*Q*pair l) : h=l := by
      by_contra ne
      by_cases small : h≤N^7
      · exact hno.1 (Finset.mem_filter.mpr ⟨hj,h,hh,small,hd⟩)
      · exact hno.2 (Finset.mem_filter.mpr ⟨hj,h,by omega,ne,hd⟩)
    have hins := added hq hH hl hl3 div2 low avo
    have hn : l ∉ S Q := by
      intro hh
      have := (mem_filter.mp hh).1
      change l ∈ Icc 1 (6*Q) at this
      have := (mem_Icc.mp this).2
      omega
    refine ⟨Q*(pair l/2),Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd (by dsimp [pair]; positivity) div2) (by decide)),?_⟩
    rw [hins,Finset.card_insert_of_notMem hn]
  have every (k : ℕ) : ∃ Q, 0<Q ∧ (S Q).card=k+1 := by
    induction k with
    | zero => exact ⟨1,by decide, by rw [size_one]; simp⟩
    | succ k ih =>
      obtain ⟨Q,hq,hs⟩ := ih
      obtain ⟨R,hr,hR⟩ := grow hm hf Q hq
      exact ⟨R,hr,by omega⟩
  intro k hk
  obtain ⟨Q,hq,hk'⟩ := every (k-1)
  obtain ⟨n,hn,ha⟩ := realized Q 0 hq
  exact ⟨n,hn,by omega⟩

end OMA.R_oeis_a379748_R1

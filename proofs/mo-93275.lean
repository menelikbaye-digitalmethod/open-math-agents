import OMAStatements.S_mo_93275
import Mathlib
open OMA.S_mo_93275

private lemma tau_im_pos (n : ℕ) (hn : 0 < n) (q : ℤ × ℤ × ℤ) (hq : 0 < q.1) :
    0 < (tau n q).im := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change 0 < Real.sqrt (24*(n : ℝ)-1)/(2*(q.1 : ℝ))
  exact div_pos (Real.sqrt_pos.2 (by linarith)) (by positivity)

private lemma tau_poly (n : ℕ) (hn : 0 < n) (q : ℤ × ℤ × ℤ)
    (hA : 0 < q.1) (hD : q.2.1^2 - 4*q.1*q.2.2 = 1 - 24*(n : ℤ)) :
    (q.1 : ℂ)*(tau n q)^2 + (q.2.1 : ℂ)*tau n q + (q.2.2 : ℂ) = 0 := by
  rcases q with ⟨A,B,C⟩
  change 0 < A at hA
  change B^2 - 4*A*C = 1 - 24*(n : ℤ) at hD
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hA)
  have hD' : (B : ℝ)^2 - 4*(A : ℝ)*(C : ℝ) = 1 - 24*(n : ℝ) := by exact_mod_cast hD
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let s := Real.sqrt (24*(n : ℝ)-1)
  have hs : s^2 = 24*(n : ℝ)-1 := Real.sq_sqrt (by linarith)
  have hre : (tau n (A,B,C)).re = -(B : ℝ)/(2*(A : ℝ)) := rfl
  have him : (tau n (A,B,C)).im = s/(2*(A : ℝ)) := rfl
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, hre, him] <;>
    field_simp <;> nlinarith only [hD',hs]

private lemma unique_tau (n : ℕ) (hn : 0 < n) (q : ℤ × ℤ × ℤ)
    (hA : 0 < q.1) (hD : q.2.1^2 - 4*q.1*q.2.2 = 1 - 24*(n : ℤ))
    (z : ℂ) (hz : 0 < z.im)
    (hp : (q.1 : ℂ)*z^2 + (q.2.1 : ℂ)*z + (q.2.2 : ℂ) = 0) : z = tau n q := by
  have ht := tau_poly n hn q hA hD
  have hti := tau_im_pos n hn q hA
  have hh : (z - tau n q)*((q.1 : ℂ)*(z + tau n q) + (q.2.1 : ℂ)) = 0 := by
    linear_combination hp - ht
  rcases mul_eq_zero.mp hh with h | h
  · exact sub_eq_zero.mp h
  · have hi := congrArg Complex.im h
    simp [Complex.mul_im] at hi
    rcases hi with hi | hi
    · exact ((ne_of_gt hA) hi).elim
    · linarith

private lemma denom (a b c d : ℤ) (hd : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    (c : ℂ)*z+d ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Complex.mul_im] at hi
  have hc : c = 0 := hi.resolve_right (ne_of_gt hz)
  have hr := congrArg Complex.re h
  simp [hc] at hr
  simp [hc, hr] at hd

private lemma mobius_im (a b c d : ℤ) (hd : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    0 < (((a : ℂ)*z+b)/((c : ℂ)*z+d)).im := by
  have hnorm := Complex.normSq_pos.mpr (denom a b c d hd z hz)
  have hdet : (a : ℝ)*d-(b : ℝ)*c=1 := by exact_mod_cast hd
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ hnorm
  simp [Complex.mul_im, Complex.mul_re]
  have he : (a : ℝ)*z.im*((c : ℝ)*z.re+d)-((a : ℝ)*z.re+b)*((c : ℝ)*z.im) = z.im := by
    linear_combination z.im*hdet
  exact sub_pos.mp (he.symm ▸ hz)

private lemma orbit_closed (n : ℕ) (hn : 0 < n) (R : Set ℤ) (P : Prop) (q : Forms n R P)
    (a b c d : ℤ) (hd : a*d-b*c=1) (hc : 6 ∣ c) :
    ∃ p : Forms n R P, ((a : ℂ)*tau n q.val+(b : ℂ))/((c : ℂ)*tau n q.val+(d : ℂ)) = tau n p.val := by
  obtain ⟨⟨A,B,C⟩, hA,hD,h6,hR,hP⟩ := q
  change 0 < A at hA
  change B^2 - 4*A*C = 1 - 24*(n : ℤ) at hD
  change 6 ∣ A at h6
  change B % 12 ∈ R at hR
  let F : ℤ := A*d^2-B*d*c+C*c^2
  let G : ℤ := -2*A*d*b+B*(a*d+b*c)-2*C*c*a
  let H : ℤ := A*b^2-B*b*a+C*a^2
  have hF : 0 < F := by
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hneg : 0 < 4*A*C-B^2 := by linarith
    by_cases hc0 : c = 0
    · have hd0 : d ≠ 0 := by intro e; simp [hc0,e] at hd
      simpa [F,hc0] using mul_pos hA (sq_pos_of_ne_zero hd0)
    · have hp := mul_pos hneg (sq_pos_of_ne_zero hc0)
      have he : 4*A*F = (2*A*d-B*c)^2 + (4*A*C-B^2)*c^2 := by dsimp [F]; ring
      by_contra! hh
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*A by positivity) hh, sq_nonneg (2*A*d-B*c)]
  have hdisc : G^2-4*F*H=1-24*(n : ℤ) := by
    calc
      _ = (B^2-4*A*C)*(a*d-b*c)^2 := by dsimp [F,G,H]; ring
      _ = _ := by rw [hd,hD]; ring
  obtain ⟨u,hu⟩ := h6
  obtain ⟨v,hv⟩ := hc
  have hf6 : 6 ∣ F := by
    refine ⟨u*d^2-B*d*v+6*C*v^2, ?_⟩
    dsimp [F]; rw [hu,hv]; ring
  have hg : G % 12 = B % 12 := by
    have hg' : G = B + 12*(-u*d*b+B*b*v-C*v*a) := by
      dsimp [G]
      have hd' : a*d = 1+b*c := by linarith
      rw [hd',hu,hv]; ring
    rw [hg']; omega
  have hprim : P → ∀ m : ℤ, m ∣ F → m ∣ G → m ∣ H → IsUnit m := by
    intro hp m hmF hmG hmH
    apply hP hp m
    · have he : A = F*a^2+G*a*c+H*c^2 := by
        calc
          A = A*(a*d-b*c)^2 := by rw [hd]; ring
          _ = _ := by dsimp [F,G,H]; ring
      rw [he]; exact dvd_add (dvd_add (dvd_mul_of_dvd_left hmF _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmG _) _)) (dvd_mul_of_dvd_left hmH _)
    · have he : B = F*(2*a*b)+G*(a*d+b*c)+H*(2*c*d) := by
        calc
          B = B*(a*d-b*c)^2 := by rw [hd]; ring
          _ = _ := by dsimp [F,G,H]; ring
      rw [he]; exact dvd_add (dvd_add (dvd_mul_of_dvd_left hmF _) (dvd_mul_of_dvd_left hmG _)) (dvd_mul_of_dvd_left hmH _)
    · have he : C = F*b^2+G*b*d+H*d^2 := by
        calc
          C = C*(a*d-b*c)^2 := by rw [hd]; ring
          _ = _ := by dsimp [F,G,H]; ring
      rw [he]; exact dvd_add (dvd_add (dvd_mul_of_dvd_left hmF _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmG _) _)) (dvd_mul_of_dvd_left hmH _)
  let p : Forms n R P := ⟨(F,G,H),hF,hdisc,hf6,hg ▸ hR,hprim⟩
  refine ⟨p, ?_⟩
  let z := tau n (A,B,C)
  have hz : 0 < z.im := tau_im_pos n hn _ hA
  apply unique_tau n hn (F,G,H) hF hdisc _ (mobius_im a b c d hd z hz)
  let x := (a : ℂ)*z+(b : ℂ)
  let y := (c : ℂ)*z+(d : ℂ)
  change (F : ℂ)*(x/y)^2 + (G : ℂ)*(x/y) + (H : ℂ) = 0
  have hden : y ≠ 0 := denom a b c d hd z hz
  apply mul_right_cancel₀ (pow_ne_zero 2 hden)
  rw [zero_mul]
  have he : ((F : ℂ)*(x/y)^2 + (G : ℂ)*(x/y) + (H : ℂ))*y^2 =
    (F : ℂ)*x^2+(G : ℂ)*x*y+(H : ℂ)*y^2 := by field_simp
  rw [he]
  have hpol := tau_poly n hn (A,B,C) hA hD
  change (A : ℂ)*z^2 + (B : ℂ)*z + (C : ℂ) = 0 at hpol
  dsimp [F,G,H,x,y]
  push_cast
  calc
    _ = ((a : ℂ)*d-(b : ℂ)*c)^2*((A : ℂ)*z^2+(B : ℂ)*z+(C : ℂ)) := by ring
    _ = 0 := by rw [hpol,mul_zero]

private lemma root_eq (n : ℕ) (k b c : ℤ) : root n (k,b,c) = tau n (6*k,b,c) := by
  apply Complex.ext <;> simp [root,tau] <;> ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_93275.main := by
  intro n hn R P
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k,b,c⟩ ht
    obtain ⟨hk,hc,hD,hR,hP⟩ := ht
    change b^2-24*k*c = 1-24*(n : ℤ) at hD
    let q : Forms n R P := ⟨(6*k,b,c), by change 0 < 6*k; exact mul_pos (by decide) hk,
      by change b^2-4*(6*k)*c = _; linarith, ⟨k,rfl⟩, hR,hP⟩
    refine ⟨q,1,0,0,1,by norm_num,by simp,?_⟩
    simpa [q] using root_eq n k b c
  · rintro ⟨k,b,c⟩ ht ⟨l,e,f⟩ hs' he
    obtain ⟨hk,hc,hD,hR,hP⟩ := ht
    obtain ⟨hl,hf,hE,hS,hQ⟩ := hs'
    change 0 < k at hk
    change 0 < l at hl
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : Real.sqrt (24*(n : ℝ)-1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hk
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hl
    have hk12 : 12*(k : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hk'
    have hl12 : 12*(l : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hl'
    have hi := congrArg Complex.im he
    simp [root] at hi
    have he' := (div_eq_div_iff hk12 hl12).mp hi
    have hkE : k = l := by
      exact_mod_cast (show (k : ℝ) = l by
        have hh : Real.sqrt (24*(n : ℝ)-1)*((k : ℝ)-l)=0 := by linear_combination -he'/12
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hs))
    subst l
    have hr := congrArg Complex.re he
    simp [root] at hr
    have hb : b = e := by
      exact_mod_cast (neg_injective (mul_right_cancel₀ hk12 ((div_eq_div_iff hk12 hk12).mp hr)))
    subst e
    change b^2-24*k*c = 1-24*(n : ℤ) at hD
    change b^2-24*k*f = 1-24*(n : ℤ) at hE
    have hz : k*(c-f)=0 := by nlinarith
    have hh := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hk)
    have hcf : c = f := sub_eq_zero.mp hh
    subst f
    rfl
  · rintro z ⟨q,a,b,c,d,hd,hc,rfl⟩
    obtain ⟨⟨⟨A,B,C⟩,hA,hD,h6,hR,hP⟩, hp⟩ := orbit_closed n hn R P q a b c d hd hc
    change 6 ∣ A at h6
    obtain ⟨k,hk⟩ := h6
    change 0 < A at hA
    change B^2-4*A*C = 1-24*(n : ℤ) at hD
    change A = 6*k at hk
    subst A
    have hk' : 0 < k := by omega
    have hD' : B^2-24*k*C = 1-24*(n : ℤ) := by linarith
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hC : 0 < C := by
      by_contra! hh
      nlinarith [sq_nonneg B, mul_nonpos_of_nonneg_of_nonpos hk'.le hh]
    exact ⟨(k,B,C), ⟨hk',hC,hD',hR,hP⟩,(root_eq n k B C).trans hp.symm⟩

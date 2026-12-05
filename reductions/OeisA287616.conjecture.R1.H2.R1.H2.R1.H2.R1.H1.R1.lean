import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

/-! # Further descents for the good-pentagonal residual branch of A287616

The rank and the elementary gcd transport lemmas are from the reduction in PR #52743.
The rational isometries are the matrices Puv, Puw and Pvw of Cao, Guo, Qiu, Feng
and Gao, arXiv:2606.26035, §4. Here we also exploit a tie in the primary weight:
strict decrease of the coordinate sum gives new descent regions within the
remaining branch. An additional modulo-three condition instead improves the
primary weight, irrespective of the coordinate sum.
-/
open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.gcd4 from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

private theorem rank_secondary {n u v w a b c : ℕ}
    (hq : 15*a^2+5*b^2+3*c^2 = 120*n+23)
    (hu : u%2=1) (hv : v%6=1) (hw : w%10=9) (hreg : (u+w)%3≠0)
    (ha : a%2=1) (hb : b%6=1) (hc : c%2=1)
    (drop : a+b+c < u+v+w ∨ (a+c)%3=0 ∨ c%10=1) :
    OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  have old : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt u v w=6 := by
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (by omega) (by omega)]; simp [hv,hw,hreg]
  have outer := OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd ha (show b%2=1 by omega) hc
  rcases drop with h | h | h
  · have new : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt a b c ≤ 6 := by rw [outer]; simp [hb]; split_ifs <;> omega
    have hmul := Nat.mul_le_mul_right (3*(120*n+23)+1) (new.trans_eq old.symm)
    unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank; omega
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hq; rw [old,outer]; simp [hb,h]; split_ifs <;> omega
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hq; rw [old,outer]; simp [hb,h]

/-- Pair (v,w), in the half of the cone complementary to Lemma 9(5). -/
theorem descend_vw {n u v w : ℕ} (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hv : v%6=1) (hw : w%10=9)
    (hreg : (u+w)%3 ≠ 0) (h8 : v%8=w%8) (hs : w ≤ 5*v)
    (hdrop : v<w ∨ (u+5*v-w)%3=0) : ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let b := (v+3*w)/4
  let c := (5*v-w)/4
  have hb : 4*b=v+3*w := by dsimp [b]; omega
  have hc : 4*c+w=5*v := by dsimp [c]; omega
  have hQ' : 15*u^2+5*b^2+3*c^2=120*n+23 := by
    zify at hQ hb hc ⊢; nlinarith only [hQ, show 5*(4*(b:ℤ)+v+3*w)*(4*b-(v+3*w))=0 by rw [sub_eq_zero.mpr hb,mul_zero], show 3*(4*(c:ℤ)+5*v-w)*(4*c+w-5*v)=0 by rw [sub_eq_zero.mpr hc,mul_zero]]
  refine ⟨u,b,c,hQ',?_,?_⟩
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k:=4) hg
    · intro d da db dc
      exact ⟨OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 4 0 0 (by push_cast; omega) da db dc,OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 1 3 (by push_cast; omega) da db dc,OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 5 (-1) (by push_cast; omega) da db dc⟩
    · intro d da _ _ dk; exact Nat.dvd_one.mp (OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.gcd4 hu ▸ Nat.dvd_gcd dk da)
  · apply rank_secondary hQ' hu hv hw hreg hu (by omega) (by omega)
    omega

/-- Pair (u,w) when the signed numerator of the new heptagonal coordinate is nonnegative. -/
theorem descend_uw {n u v w : ℕ} (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hv : v%6=1) (hw : w%10=9)
    (hreg : (u+w)%3 ≠ 0) (h3 : u%3=w%3) (hs : 2*w ≤ 5*u)
    (hdrop : u<w ∨ (7*u-w)%9=0) : ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let a := (2*u+w)/3
  let c := (5*u-2*w)/3
  have ha : 3*a=2*u+w := by dsimp [a]; omega
  have hc : 3*c+2*w=5*u := by dsimp [c]; omega
  have hQ' : 15*a^2+5*v^2+3*c^2=120*n+23 := by
    zify at hQ ha hc ⊢; nlinarith only [hQ, show 15*(3*(a:ℤ)+2*u+w)*(3*a-(2*u+w))=0 by rw [sub_eq_zero.mpr ha,mul_zero], show 3*(3*(c:ℤ)+5*u-2*w)*(3*c+2*w-5*u)=0 by rw [sub_eq_zero.mpr hc,mul_zero]]
  refine ⟨a,v,c,hQ',?_,?_⟩
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k:=3) hg
    · intro d da db dc
      exact ⟨OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 2 0 1 (by push_cast; omega) da db dc,OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 3 0 (by push_cast; omega) da db dc,OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 5 0 (-2) (by push_cast; omega) da db dc⟩
    · intro d _ db _ dk
      have hcop : Nat.gcd 3 v=1 := by rw [Nat.gcd_rec,show v%3=1 by omega]; rfl
      exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd dk db)
  · apply rank_secondary hQ' hu hv hw hreg (by omega) hv (by omega)
    omega

/-- Pair (u,v) with a new positive pentagonal coordinate of residue one. -/
theorem descend_uv {n u v w : ℕ} (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hv : v%6=1) (hw : w%10=9)
    (hreg : (u+w)%3 ≠ 0) (h4 : u%4=v%4) (hs : v ≤ 3*u)
    (hdrop : u<v ∨ (u+v+2*w)%6=0) : ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let a := (u+v)/2
  let b := (3*u-v)/2
  have ha : 2*a=u+v := by dsimp [a]; omega
  have hb : 2*b+v=3*u := by dsimp [b]; omega
  have hQ' : 15*a^2+5*b^2+3*w^2=120*n+23 := by
    zify at hQ ha hb ⊢; nlinarith only [hQ, show 15*(2*(a:ℤ)+u+v)*(2*a-(u+v))=0 by rw [sub_eq_zero.mpr ha,mul_zero], show 5*(2*(b:ℤ)+3*u-v)*(2*b+v-3*u)=0 by rw [sub_eq_zero.mpr hb,mul_zero]]
  refine ⟨a,b,w,hQ',?_,?_⟩
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k:=2) hg
    · intro d da db dc
      exact ⟨OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 1 1 0 (by push_cast; omega) da db dc,OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 3 (-1) 0 (by push_cast; omega) da db dc,OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 0 2 (by push_cast; omega) da db dc⟩
    · intro d _ _ dc dk
      have hcop : Nat.gcd 2 w=1 := by rw [Nat.gcd_rec,show w%2=1 by omega]; rfl
      exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd dk dc)
  · apply rank_secondary hQ' hu hv hw hreg (by omega) (by omega) (by omega)
    omega

/-- Inside the open geometric cone K used by the published finite certificate. -/
def H1 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) → ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

/-- Outside K, including near-diagonal states requiring arbitrarily long words. -/
def H2 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    ¬ (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) → ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro interior exterior n u v w hQ hg hu hwo hw hv hr r3 r8
  by_cases h : ∃ _ : u%3=w%3, u<w ∨ (7*u-w)%9=0
  · exact descend_uw hQ hg hu hv hw hr h.choose (r3 h.choose) h.choose_spec
  push Not at h
  by_cases j : ∃ _ : v%8=w%8, v<w ∨ (u+5*v-w)%3=0
  · exact descend_vw hQ hg hu hv hw hr j.choose (r8 j.choose) j.choose_spec
  push Not at j
  by_cases i : ∃ _ : u%4=v%4, ∃ _ : v≤3*u, u<v ∨ (u+v+2*w)%6=0
  · exact descend_uv hQ hg hu hv hw hr i.choose i.choose_spec.choose i.choose_spec.choose_spec
  push Not at i
  by_cases inside : (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u)
  · exact interior n u v w hQ hg hu hwo hw hv hr (fun e => ⟨r3 e,h e⟩)
      (fun e => ⟨r8 e,j e⟩) i inside
  · exact exterior n u v w hQ hg hu hwo hw hv hr (fun e => ⟨r3 e,h e⟩)
      (fun e => ⟨r8 e,j e⟩) i inside

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

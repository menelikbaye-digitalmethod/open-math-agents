import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2

/-!
Mix one-slice blocks and two-slice pencils on an odd axis. Only the
endpoints that pass neither test need new generic-rank arguments.
-/

open Arxiv.«0805.3777»

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1

/-- Residual endpoints of first dimension four or five. -/
def H1 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ 5 → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    IsGenericRank [a,b,N] r

/-- Residual endpoints of first dimension at least six. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 6 ≤ a → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    IsGenericRank [a,b,N] r

section Proof

/-- The active points give their rows and columns, and the exterior
rank-one products cover the remaining rectangle. -/
theorem local_singleton {a b s r : ℕ} (ha : s ≤ a) (hb : s ≤ b) (hr : s ≤ r)
    (room : (a-s)*(b-s) ≤ r-s) :
    ∃ x : Fin s → Fin a → ℂ, ∃ y : Fin s → Fin b → ℂ, ∃ z : Fin s → Fin 1 → ℂ,
    ∃ x' : Fin (r-s) → Fin a → ℂ, ∃ y' : Fin (r-s) → Fin b → ℂ,
    ∀ T : Fin a → Fin b → Fin 1 → ℂ,
      ∃ u : Fin s → Fin a → ℂ, ∃ v : Fin s → Fin b → ℂ,
      ∃ w : Fin s → Fin 1 → ℂ, ∃ w' : Fin (r-s) → Fin 1 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k) := by
  classical
  let x (t : Fin s) (i : Fin a) : ℂ := if Fin.castLE ha t = i then 1 else 0
  let y (t : Fin s) (j : Fin b) : ℂ := if Fin.castLE hb t = j then 1 else 0
  let z (_ : Fin s) (_ : Fin 1) : ℂ := 1
  let Q := (Fin (a-s) × Fin (b-s)) ⊕ Fin (r-s-(a-s)*(b-s))
  let e : Q ≃ Fin (r-s) := Fintype.equivFinOfCardEq (by
    simp only [Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let row (i : Fin (a-s)) : Fin a := ⟨s+i.val, by omega⟩
  let col (j : Fin (b-s)) : Fin b := ⟨s+j.val, by omega⟩
  let x' (t : Fin (r-s)) (i : Fin a) : ℂ :=
    (e.symm t).elim (fun p => if row p.1 = i then 1 else 0) (fun _ => 0)
  let y' (t : Fin (r-s)) (j : Fin b) : ℂ :=
    (e.symm t).elim (fun p => if col p.2 = j then 1 else 0) (fun _ => 0)
  refine ⟨x, y, z, x', y', HigherPencil.augmented_span_of_annihilator _ _ _ _ _ ?_⟩
  intro H rows cols _ ext
  funext i j k
  by_cases hi : i.val < s
  · have e₁ : Fin.castLE ha (⟨i.val, hi⟩ : Fin s) = i := Fin.ext rfl
    have hc := cols ⟨i.val, hi⟩ j
    simp only [x, z, e₁, mul_one, Fin.sum_univ_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hc
    simpa only [Pi.zero_apply, Subsingleton.elim (0 : Fin 1) k] using hc
  by_cases hj : j.val < s
  · have e₂ : Fin.castLE hb (⟨j.val, hj⟩ : Fin s) = j := Fin.ext rfl
    have hc := rows ⟨j.val, hj⟩ i
    simp only [y, z, e₂, mul_one, Fin.sum_univ_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hc
    simpa only [Pi.zero_apply, Subsingleton.elim (0 : Fin 1) k] using hc
  let i₀ : Fin (a-s) := ⟨i.val-s, by omega⟩
  let j₀ : Fin (b-s) := ⟨j.val-s, by omega⟩
  have e₁ : row i₀ = i := Fin.ext (by dsimp [row, i₀]; omega)
  have e₂ : col j₀ = j := Fin.ext (by dsimp [col, j₀]; omega)
  simpa [x', y', e₁, e₂, ite_mul, Finset.sum_ite_eq'] using ext (e (.inl (i₀,j₀))) k

/-- Assemble any number of pencils and one singleton along the third axis. -/
theorem mixed_third (a b h m s r : ℕ) (slots : h*m+s ≤ r)
    (hm : 2 ≤ m) (hma : m ≤ a) (hmb : m ≤ b) (hmr : m ≤ r)
    (hp : 2*(a*b-r) ≤ m*(a+b-2)) (hsa : s ≤ a) (hsb : s ≤ b) (hsr : s ≤ r)
    (hs : (a-s)*(b-s) ≤ r-s) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin (2*h+1) → ℂ,
    ∀ T : Fin a → Fin b → Fin (2*h+1) → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin (2*h+1) → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  let width (q : Fin (h+1)) : ℕ := if q.val<h then 2 else 1
  let mark (q : Fin (h+1)) : ℕ := if q.val<h then m else s
  have hwidth : (∑ q, width q) = 2*h+1 := by
    rw [Fin.sum_univ_castSucc]
    simp [width, Nat.mul_comm]
  have hmark : (∑ q, mark q) = h*m+s := by
    rw [Fin.sum_univ_castSucc]
    simp [mark]
  have cover := CriticalHigher.Blocks.different_block_tangent a b (h+1) r width mark
    (hmark.symm ▸ slots)
  rw [hwidth] at cover
  let localProblem (w l : ℕ) : Prop :=
    ∃ x : Fin l → Fin a → ℂ, ∃ y : Fin l → Fin b → ℂ, ∃ z : Fin l → Fin w → ℂ,
      ∃ x' : Fin (r-l) → Fin a → ℂ, ∃ y' : Fin (r-l) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin w → ℂ,
        ∃ u : Fin l → Fin a → ℂ, ∃ v : Fin l → Fin b → ℂ,
        ∃ s : Fin l → Fin w → ℂ, ∃ s' : Fin (r-l) → Fin w → ℂ, ∀ i j k,
          T i j k=(∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*s t k))) +
            ∑ t,x' t i*(y' t j*s' t k)
  have need : ∀ q, localProblem (width q) (mark q) := by
    intro q
    by_cases hq : q.val<h
    · rw [show width q = 2 from if_pos hq, show mark q = m from if_pos hq]
      exact HigherPencil.local_pencil_fin hm hma hmb hmr hp
    · rw [show width q = 1 from if_neg hq, show mark q = s from if_neg hq]
      exact local_singleton hsa hsb hsr hs
  exact cover need

/-- One may use the mixed blocks on any of the three axes. -/
theorem mixed_screen {a b n r : ℕ}
    (screen :
      let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
        m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
        s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
      mixed a b n ∨ mixed b n a ∨ mixed a n b) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
    ∀ T : Fin a → Fin b → Fin n → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  rcases screen with ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩ |
    ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩ |
    ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩
  · exact mixed_third a b h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs
  · exact CriticalHigher.Blocks.tangent_cycle
      (mixed_third b n h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs)
  · exact CriticalHigher.Blocks.tangent_swap_last
      (mixed_third a n h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs)

/-- A family of odd endpoints supplied by one singleton and (5t) pencils. -/
theorem rank_odd_family (t : ℕ) (ht : 1 ≤ t) :
    IsGenericRank [4,6*t+2,10*t+1] (15*t+2) := by
  let b := 6*t+2
  let N := 10*t+1
  let r := 15*t+2
  have ha : 3 ≤ (4 : ℕ) := by decide
  have hab : 4 ≤ b := by dsimp [b]; omega
  have hbn : b ≤ N := by dsimp [b,N]; omega
  have hd : 0 < 4+b-2 := by omega
  have hr : 0 < r := by dsimp [r]; omega
  have hproper : r < 4*b := by dsimp [r,b]; omega
  have hden : 4*b-r = 9*t+6 := by dsimp [b,r]; omega
  have hprev : 4*b-(r-1) = 9*t+7 := by dsimp [b,r]; omega
  have hd' : 4+b-2 = 6*t+4 := by dsimp [b]; omega
  have up : N ≤ r*(4+b-2)/(4*b-r) := by
    rw [hden, hd', Nat.le_div_iff_mul_le (by omega : 0 < 9*t+6)]
    dsimp [N,r]
    nlinarith
  have lo : (r-1)*(4+b-2)/(4*b-(r-1)) < N := by
    rw [hprev, hd', Nat.div_lt_iff_lt_mul (by omega : 0 < 9*t+7)]
    have hr' : r-1 = 15*t+1 := rfl
    rw [hr']
    dsimp [N]
    nlinarith
  have count := (CriticalHigher.count_interval hd hr hproper).mpr ⟨lo,up⟩
  have hsum : (4+b-2)+N = 4+b+N-2 := by omega
  rw [hsum] at count
  have witness := mixed_third 4 b (5*t) 3 2 r
    (by dsimp [r]; omega) (by decide) (by decide) (by omega)
    (by dsimp [r]; omega) (by rw [hden,hd']; omega) (by decide) (by omega)
    (by dsimp [r]; omega) (by dsimp [b,r]; omega)
  have hn : 2*(5*t)+1 = N := by dsimp [N]; omega
  rw [hn] at witness
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness ha hab hbn count.symm witness

/-- The family lies in the registered endpoint range and is missed by every
uniform pencil test. -/
theorem odd_family_endpoints (t : ℕ) (ht : 1 ≤ t) :
    let a := 4
    let b := 6*t+2
    let N := 10*t+1
    let r := 15*t+2
    let pencil (u v w : ℕ) := ∃ h m : ℕ, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    r+1 < (a-1)*(b-1) ∧ b+2 ≤ N ∧
      (r-1)*(a+b-2)/(a*b-(r-1)) < N ∧ r*(a+b-2)/(a*b-r) = N ∧
      ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) := by
  intro a b N r pencil
  have hd : a+b-2 = 6*t+4 := by dsimp [a,b]; omega
  have hden : a*b-r = 9*t+6 := by dsimp [a,b,r]; omega
  have hprev : a*b-(r-1) = 9*t+7 := by dsimp [a,b,r]; omega
  have hr' : r-1 = 15*t+1 := rfl
  refine ⟨by dsimp [a,b,r]; omega, by dsimp [b,N]; omega, ?_, ?_, ?_⟩
  · rw [hprev, hd, hr', Nat.div_lt_iff_lt_mul (by omega : 0 < 9*t+7)]
    dsimp [N]
    nlinarith
  · rw [hd, hden]
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 9*t+6)]
      dsimp [r,N]
      nlinarith
    · rw [Nat.le_div_iff_mul_le (by omega : 0 < 9*t+6)]
      dsimp [r,N]
      nlinarith
  · rintro (⟨h,m,hw,_,_,_,_,_,_⟩ | ⟨h,m,_,_,_,hm,_,_,hP⟩ | ⟨h,m,_,_,_,hm,_,_,hP⟩)
    · dsimp [N] at hw
      omega
    · have he : b+N-2 = 16*t+1 := by dsimp [b,N]; omega
      have hrb : r ≤ b*N := by dsimp [r,b,N]; nlinarith
      have sub := Nat.sub_add_cancel hrb
      have hprod := Nat.mul_le_mul_right (16*t+1) hm
      rw [he] at hP
      have sq : t ≤ t*t := by simpa using Nat.mul_le_mul_left t ht
      dsimp [r,b,N] at sub hprod hP
      nlinarith only [sub,hprod,hP,sq,ht]
    · have hright : a+N-2 = 10*t+3 := by dsimp [a,N]; omega
      have hleft : a*N-r = 25*t+2 := by dsimp [a,N,r]; omega
      rw [hright, hleft] at hP
      have hprod := Nat.mul_le_mul_right (10*t+3) hm
      dsimp [a] at hprod
      omega

/-- The first endpoint of the family. -/
theorem rank_4_8_11 : IsGenericRank [4,8,11] 17 := rank_odd_family 1 (by decide)

theorem criterion_equiv : (H1 ∧ H2) ↔
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2.H4 := by
  constructor
  · rintro ⟨small,large⟩ a b r ha hab hr level A d N start present pencil unscreened D
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    by_cases h : mixed a b N ∨ mixed b N a ∨ mixed a N b
    · exact CriticalReduction.bounded_of_witness (mixed_screen h)
    · have rank : IsGenericRank [a,b,N] r := by
        by_cases asmall : a ≤ 5
        · exact small a b r ha asmall hab hr level start present unscreened h
        · exact large a b r (by omega) hab hr level start present unscreened h
      exact CriticalReduction.bounded_of_witness (CriticalHigher.GenericTangent.of_generic rank)
  · intro h
    have rank (a b r : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) (hr : 0<r)
        (level : r+1 < (a-1)*(b-1)) :
        let d := a+b-2
        let N := r*d/(a*b-r)
        b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
        let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
          m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
        ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) → IsGenericRank [a,b,N] r := by
      intro d N hstart present pencil hno
      have hproper := (CriticalHigher.available_normals (by omega : 3 ≤ a) hab level).1
      have hcount := (CriticalHigher.count_interval (by dsimp [d]; omega : 0<d) hr hproper).mpr
        ⟨present, show N ≤ r*d/(a*b-r) from le_rfl⟩
      have count : r = a*b*N ⌈/⌉ (a+b+N-2) := by
        have hd : d+N = a+b+N-2 := by dsimp [d]; omega
        rw [hd] at hcount
        exact hcount.symm
      obtain ⟨x,y,z,witness⟩ := h a b r ha hab hr level hstart present hno
      exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) hab (by omega) count
        ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, witness⟩
    constructor
    · intro a b r ha _ hab hr level d N hstart present pencil mixed hp _
      exact rank a b r ha hab hr level hstart present hp
    · intro a b r ha hab hr level d N hstart present pencil mixed hp _
      exact rank a b r (by omega) hab hr level hstart present hp

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2.H4 :=
  fun h1 h2 => criterion_equiv.mp ⟨h1,h2⟩

end Proof

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1
